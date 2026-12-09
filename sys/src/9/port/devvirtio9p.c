/*
 * virtio 9p transport (#h): virtfs/tag, one file per mount tag.
 * Each write is one T-message, reads return the R-messages.
 * Legacy (virtio 0.9) PCI transport.
 * The host speaks 9P2000.u; see aux/9pu.
 */
#include "u.h"
#include "../port/lib.h"
#include "mem.h"
#include "dat.h"
#include "fns.h"
#include "io.h"
#include "../port/error.h"

typedef struct Vring Vring;
typedef struct Vdesc Vdesc;
typedef struct Vused Vused;
typedef struct Vqueue Vqueue;
typedef struct Vdev Vdev;
typedef struct Vreq Vreq;

enum {
	/* legacy (virtio 0.9) registers, in I/O space */
	Qdevfeat	= 0,
	Qdrvfeat	= 4,
	Qaddr	= 8,
	Qsize	= 12,
	Qselect	= 14,
	Qnotify	= 16,
	Qstatus	= 18,
	Qisr	= 19,
	Qconfig	= 20,

	Did9p	= 0x1009,
	Ftag	= 1<<0,		/* VIRTIO_9P_MOUNT_TAG */

	Acknowledge = 1,
	Driver = 2,
	DriverOk = 4,

	Next = 1,
	Write = 2,

	VringSize = 4,

	Maxdev	= 8,
	Maxtag	= 32,
	Minmsize	= 8192+IOHDRSZ,
	Maxmsize	= 65536+IOHDRSZ,
};

struct Vring
{
	u16int	flags;
	u16int	idx;
};

struct Vdesc
{
	uvlong	addr;
	u32int	len;
	u16int	flags;
	u16int	next;
};

struct Vused
{
	u32int	id;
	u32int	len;
};

struct Vreq
{
	uchar	*t;
	uchar	*r;
	int	rlen;
	int	done;
	Vreq	*next;
};

struct Vqueue
{
	Lock;

	Vdev	*dev;
	int	idx;
	int	size;

	int	free;
	int	nfree;

	Vdesc	*desc;

	Vring	*avail;
	u16int	*availent;
	u16int	*availevent;

	Vring	*used;
	Vused	*usedent;
	u16int	*usedevent;
	u16int	lastused;

	Vreq	*rock[];
};

struct Vdev
{
	Pcidev	*pci;
	int	port;
	ulong	feat;
	Vqueue	*q;

	char	tag[Maxtag];
	Ref	opened;
	Queue	*rq;		/* replies */
	Rendez	freer;		/* writers waiting for descriptors */
	int	msize;
	Vreq	*done;		/* completed requests to free */
	Lock	donelk;
};

enum {
	Qtop,
	Qvirtfs,
	Qtag,		/* Qtag+i: device i */
};

static Vdev *vdevs[Maxdev];
static int nvdev;

static Vqueue*
mkvqueue(int size)
{
	Vqueue *q;
	uchar *p;
	int i;

	q = malloc(sizeof(*q) + sizeof(void*)*size);
	p = mallocalign(
		PGROUND(sizeof(Vdesc)*size + VringSize + sizeof(u16int)*size + sizeof(u16int)) +
		PGROUND(VringSize + sizeof(Vused)*size + sizeof(u16int)),
		BY2PG, 0, 0);
	if(p == nil || q == nil){
		print("virtio9p: no memory for Vqueue\n");
		free(p);
		free(q);
		return nil;
	}
	q->desc = (void*)p;
	p += sizeof(Vdesc)*size;
	q->avail = (void*)p;
	p += VringSize;
	q->availent = (void*)p;
	p += sizeof(u16int)*size;
	q->availevent = (void*)p;
	p += sizeof(u16int);
	p = (uchar*)PGROUND((uintptr)p);
	q->used = (void*)p;
	p += VringSize;
	q->usedent = (void*)p;
	p += sizeof(Vused)*size;
	q->usedevent = (void*)p;

	q->free = -1;
	q->nfree = q->size = size;
	for(i=0; i<size; i++){
		q->desc[i].next = q->free;
		q->free = i;
	}
	return q;
}

static Vdev*
vioprobe(Pcidev *p)
{
	Vdev *vd;
	Vqueue *q;
	int port, i, n;

	if((p->mem[0].bar & 1) == 0)
		return nil;
	port = p->mem[0].bar & ~3;
	if(ioalloc(port, p->mem[0].size, 0, "virtio9p") < 0)
		return nil;
	if((vd = malloc(sizeof(*vd))) == nil){
		iofree(port);
		return nil;
	}
	vd->pci = p;
	vd->port = port;

	/* reset */
	outb(port+Qstatus, 0);
	outb(port+Qstatus, Acknowledge|Driver);
	vd->feat = inl(port+Qdevfeat);
	outl(port+Qdrvfeat, vd->feat & Ftag);

	/* mount tag: length, then the bytes */
	n = ins(port+Qconfig);
	if(n <= 0 || n >= Maxtag){
Bad:
		iofree(port);
		free(vd);
		return nil;
	}
	for(i = 0; i < n; i++)
		vd->tag[i] = inb(port+Qconfig+2+i);
	vd->tag[n] = 0;

	outs(port+Qselect, 0);
	n = ins(port+Qsize);
	if(n == 0 || (n & (n-1)) != 0 || (q = mkvqueue(n)) == nil)
		goto Bad;
	q->dev = vd;
	q->idx = 0;
	vd->q = q;
	coherence();
	outl(port+Qaddr, PADDR(q->desc)/BY2PG);
	return vd;
}

static int
havefree(void *arg)
{
	Vqueue *q = arg;

	return q->nfree >= 2;
}

static void
vqinterrupt(Vqueue *q)
{
	int id, free, m;
	Vreq *r;
	Vdev *vd;

	vd = q->dev;
	m = q->size-1;
	ilock(q);
	while((q->lastused ^ q->used->idx) & m){
		id = q->usedent[q->lastused & m].id;
		if(r = q->rock[id]){
			q->rock[id] = nil;
			r->rlen = q->usedent[q->lastused & m].len;
			qiwrite(vd->rq, r->r, r->rlen);
			ilock(&vd->donelk);
			r->next = vd->done;
			vd->done = r;
			iunlock(&vd->donelk);
		}
		q->lastused++;
		do {
			free = id;
			id = q->desc[free].next;
			q->desc[free].next = q->free;
			q->free = free;
			q->nfree++;
		} while(q->desc[free].flags & Next);
	}
	iunlock(q);
	wakeup(&vd->freer);
}

static void
viointerrupt(Ureg *, void *arg)
{
	Vdev *vd = arg;

	if(inb(vd->port+Qisr) & 1)
		vqinterrupt(vd->q);
}

/* free buffers of answered requests; not safe at interrupt time */
static void
reap(Vdev *vd)
{
	Vreq *r, *n;

	ilock(&vd->donelk);
	r = vd->done;
	vd->done = nil;
	iunlock(&vd->donelk);
	for(; r != nil; r = n){
		n = r->next;
		free(r->t);
		free(r->r);
		free(r);
	}
}

static void
vioenable(Vdev *vd, char *name)
{
	pcisetbme(vd->pci);
	intrenable(vd->pci->intl, viointerrupt, vd, vd->pci->tbdf, name);
	coherence();
	outb(vd->port+Qstatus, inb(vd->port+Qstatus) | DriverOk);
}

static void
v9preset(void)
{
	Pcidev *p;
	Vdev *vd;
	char name[32];

	for(p = nil; nvdev < Maxdev && (p = pcimatch(p, 0x1AF4, Did9p)) != nil;){
		if((vd = vioprobe(p)) == nil)
			continue;
		/* room for every reply that can be in flight */
		vd->rq = qopen((vd->q->size/2+1)*Maxmsize, 0, nil, nil);
		vd->msize = Minmsize;
		snprint(name, sizeof(name), "virtio9p%d", nvdev);
		vioenable(vd, name);
		vdevs[nvdev++] = vd;
		print("#h/virtfs/%s: virtio 9p\n", vd->tag);
	}
}

static int
v9pgen(Chan *c, char*, Dirtab*, int, int s, Dir *dp)
{
	Qid q;

	if(s == DEVDOTDOT){
		mkqid(&q, Qtop, 0, QTDIR);
		devdir(c, q, "#h", 0, eve, 0555, dp);
		return 1;
	}
	if(c->qid.path == Qtop){
		if(s > 0)
			return -1;
		mkqid(&q, Qvirtfs, 0, QTDIR);
		devdir(c, q, "virtfs", 0, eve, 0555, dp);
		return 1;
	}
	if(s >= nvdev)
		return -1;
	mkqid(&q, Qtag+s, 0, QTFILE);
	devdir(c, q, vdevs[s]->tag, 0, eve, 0660, dp);
	return 1;
}

static Chan*
v9pattach(char *spec)
{
	return devattach('h', spec);
}

static Walkqid*
v9pwalk(Chan *c, Chan *nc, char **name, int nname)
{
	return devwalk(c, nc, name, nname, nil, 0, v9pgen);
}

static int
v9pstat(Chan *c, uchar *db, int n)
{
	return devstat(c, db, n, nil, 0, v9pgen);
}

static Vdev*
chandev(Chan *c)
{
	int i;

	i = c->qid.path - Qtag;
	if(i < 0 || i >= nvdev)
		error(Egreg);
	return vdevs[i];
}

static Chan*
v9popen(Chan *c, int omode)
{
	Vdev *vd;

	if(c->qid.type & QTDIR)
		return devopen(c, omode, nil, 0, v9pgen);
	vd = chandev(c);
	if(incref(&vd->opened) != 1){
		decref(&vd->opened);
		error(Einuse);
	}
	qreopen(vd->rq);
	c->mode = openmode(omode);
	c->flag |= COPEN;
	c->offset = 0;
	c->iounit = Maxmsize;
	return c;
}

static void
v9pclose(Chan *c)
{
	Vdev *vd;

	if((c->qid.type & QTDIR) || (c->flag & COPEN) == 0)
		return;
	vd = chandev(c);
	qhangup(vd->rq, nil);
	decref(&vd->opened);
}

static long
v9pread(Chan *c, void *a, long n, vlong)
{
	if(c->qid.type & QTDIR)
		return devdirread(c, a, n, nil, 0, v9pgen);
	return qread(chandev(c)->rq, a, n);
}

static long
v9pwrite(Chan *c, void *a, long n, vlong)
{
	Vdev *vd;
	Vqueue *q;
	Vreq *r;
	Vdesc *d;
	uchar *t;
	int head, free, ms;

	if(c->qid.type & QTDIR)
		error(Eperm);
	vd = chandev(c);
	t = a;
	if(n < BIT32SZ+BIT8SZ+BIT16SZ || GBIT32(t) != n)
		error("not one 9P message");
	reap(vd);

	r = smalloc(sizeof(*r));
	r->t = smalloc(n);
	memmove(r->t, a, n);
	t = r->t;
	if(t[BIT32SZ] == Tversion && n >= BIT32SZ+BIT8SZ+BIT16SZ+BIT32SZ){
		ms = GBIT32(t+BIT32SZ+BIT8SZ+BIT16SZ);
		if(ms > Maxmsize)
			ms = Maxmsize;
		if(ms < Minmsize)
			ms = Minmsize;
		PBIT32(t+BIT32SZ+BIT8SZ+BIT16SZ, ms);
		vd->msize = ms;
	}
	r->r = smalloc(vd->msize);

	q = vd->q;
	ilock(q);
	while(q->nfree < 2){
		iunlock(q);
		sleep(&vd->freer, havefree, q);
		ilock(q);
	}
	head = free = q->free;
	d = &q->desc[free]; free = d->next;
	d->addr = PADDR(r->t);
	d->len = n;
	d->flags = Next;
	d = &q->desc[free]; free = d->next;
	d->addr = PADDR(r->r);
	d->len = vd->msize;
	d->flags = Write;
	q->free = free;
	q->nfree -= 2;
	q->rock[head] = r;
	q->availent[q->avail->idx & (q->size-1)] = head;
	coherence();
	q->avail->idx++;
	iunlock(q);
	if((q->used->flags & 1) == 0)
		outs(vd->port+Qnotify, q->idx);
	return n;
}

Dev virtio9pdevtab = {
	'h',
	"virtio9p",

	v9preset,
	devinit,
	devshutdown,
	v9pattach,
	v9pwalk,
	v9pstat,
	v9popen,
	devcreate,
	v9pclose,
	v9pread,
	devbread,
	v9pwrite,
	devbwrite,
	devremove,
	devwstat,
};
