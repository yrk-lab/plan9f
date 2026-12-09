/*
 * 9pu: serve plain 9P2000 on /srv from a 9P2000.u
 * transport, /dev/virtfs/tag (virtio 9p, #h).
 */
#include <u.h>
#include <libc.h>
#include <fcall.h>

typedef struct Tag Tag;
typedef struct Fid Fid;

enum {
	Maxmsg	= 65536+IOHDRSZ+64,
	Nhash	= 1024,
	Nouid	= ~0,

	/* 9P2000.u mode bits Plan 9 does not know */
	DMUX	= 0x02000000|0x00800000|0x00200000|0x00100000|0x00080000|0x00040000,
	STATFIX	= BIT16SZ+BIT16SZ+BIT32SZ+QIDSZ+3*BIT32SZ+BIT64SZ,
};

struct Tag
{
	int	type;
	u32int	fid;
	u32int	newfid;
	int	nwname;
};

struct Fid
{
	u32int	fid;
	int	isdir;
	Fid	*next;
};

Tag	tags[65536];
Fid	*fids[Nhash];
Lock	fidlk;
char	*uname;
int	debug;

static Fid*
lookfid(u32int fid, int mk)
{
	Fid *f;

	for(f = fids[fid%Nhash]; f != nil; f = f->next)
		if(f->fid == fid)
			return f;
	if(!mk)
		return nil;
	f = mallocz(sizeof *f, 1);
	if(f == nil)
		sysfatal("out of memory");
	f->fid = fid;
	f->next = fids[fid%Nhash];
	fids[fid%Nhash] = f;
	return f;
}

static int
isdir(u32int fid)
{
	Fid *f;
	int d;

	lock(&fidlk);
	f = lookfid(fid, 0);
	d = f != nil && f->isdir;
	unlock(&fidlk);
	return d;
}

static void
setdir(u32int fid, int d)
{
	lock(&fidlk);
	lookfid(fid, 1)->isdir = d;
	unlock(&fidlk);
}

static void
delfid(u32int fid)
{
	Fid **l, *f;

	lock(&fidlk);
	for(l = &fids[fid%Nhash]; (f = *l) != nil; l = &f->next)
		if(f->fid == fid){
			*l = f->next;
			free(f);
			break;
		}
	unlock(&fidlk);
}

static uchar*
pstr(uchar *p, char *s)
{
	int n;

	n = strlen(s);
	PBIT16(p, n);
	memmove(p+BIT16SZ, s, n);
	return p+BIT16SZ+n;
}

/* copy a string, or put def if it is empty */
static uchar*
cstr(uchar *o, uchar **ip, char *def)
{
	int n;
	uchar *i;

	i = *ip;
	n = GBIT16(i);
	*ip = i+BIT16SZ+n;
	if(n == 0 && def != nil)
		return pstr(o, def);
	memmove(o, i, BIT16SZ+n);
	return o+BIT16SZ+n;
}

/* one 9P2000.u stat at i to a 9P2000 stat at o; returns bytes written */
static int
ustat(uchar *o, uchar *i)
{
	uchar *p;
	ulong mode;

	memmove(o, i, STATFIX);
	mode = GBIT32(o+BIT16SZ+BIT16SZ+BIT32SZ+QIDSZ);
	PBIT32(o+BIT16SZ+BIT16SZ+BIT32SZ+QIDSZ, mode & ~DMUX);
	p = o+STATFIX;
	i += STATFIX;
	p = cstr(p, &i, nil);	/* name */
	p = cstr(p, &i, uname);	/* uid */
	p = cstr(p, &i, uname);	/* gid */
	p = cstr(p, &i, "");	/* muid */
	PBIT16(o, p-o-BIT16SZ);
	return p-o;
}

/* is the .u stat at i for . or ..? Plan 9 directories list neither */
static int
dotdot(uchar *i)
{
	int n;

	i += STATFIX;
	n = GBIT16(i);
	return i[BIT16SZ] == '.' && (n == 1 || n == 2 && i[BIT16SZ+1] == '.');
}

/* T-message: plain to .u; returns the new size */
static int
tconv(uchar *o, uchar *i, int n)
{
	int type, tag, k;
	uchar *p, *s;
	Tag *t;

	type = i[BIT32SZ];
	tag = GBIT16(i+BIT32SZ+BIT8SZ);
	t = &tags[tag];
	t->type = type;
	t->fid = GBIT32(i+7);
	memmove(o, i, n);
	switch(type){
	case Tversion:
		p = pstr(o+11, "9P2000.u");
		n = p-o;
		break;
	case Tattach:
		if(uname == nil){
			s = i+15;
			k = GBIT16(s);
			uname = malloc(k+1);
			memmove(uname, s+BIT16SZ, k);
			uname[k] = 0;
		}
		/* fall through */
	case Tauth:
		PBIT32(o+n, Nouid);
		n += BIT32SZ;
		break;
	case Twalk:
		t->newfid = GBIT32(i+11);
		t->nwname = GBIT16(i+15);
		break;
	case Tcreate:
		PBIT16(o+n, 0);
		n += BIT16SZ;
		break;
	case Twstat:
		/* fid[4] n[2] stat[n]: add extension, n_uid, n_gid, n_muid */
		p = o+n;
		p = pstr(p, "");
		PBIT32(p, Nouid); p += BIT32SZ;
		PBIT32(p, Nouid); p += BIT32SZ;
		PBIT32(p, Nouid); p += BIT32SZ;
		k = p-(o+n);
		PBIT16(o+11, GBIT16(o+11)+k);
		PBIT16(o+13, GBIT16(o+13)+k);
		n += k;
		break;
	}
	PBIT32(o, n);
	return n;
}

/* R-message: .u to plain; returns the new size */
static int
rconv(uchar *o, uchar *i, int n)
{
	int type, tag, k, cnt, nw;
	uchar *p, *e;
	Tag *t;

	type = i[BIT32SZ];
	tag = GBIT16(i+BIT32SZ+BIT8SZ);
	t = &tags[tag];
	memmove(o, i, n);
	switch(type){
	case Rversion:
		k = GBIT16(i+11);
		if(k == 8 && memcmp(i+13, "9P2000.u", 8) == 0)
			n = pstr(o+11, "9P2000")-o;
		break;
	case Rerror:
		n = 7+BIT16SZ+GBIT16(i+7);	/* drop errno[4] */
		break;
	case Rattach:
		setdir(t->fid, i[7] & QTDIR);
		break;
	case Rwalk:
		nw = GBIT16(i+7);
		if(t->nwname == 0)
			setdir(t->newfid, isdir(t->fid));
		else if(nw == t->nwname)
			setdir(t->newfid, i[9+QIDSZ*(nw-1)] & QTDIR);
		break;
	case Ropen:
	case Rcreate:
		setdir(t->fid, i[7] & QTDIR);
		break;
	case Rread:
		if(t->type != Tread || !isdir(t->fid))
			break;
		cnt = GBIT32(i+7);
		p = i+11;
		e = p+cnt;
		k = 0;
		while(p+BIT16SZ <= e && p+BIT16SZ+GBIT16(p) <= e){
			if(!dotdot(p))
				k += ustat(o+11+k, p);
			p += BIT16SZ+GBIT16(p);
		}
		PBIT32(o+7, k);
		n = 11+k;
		break;
	case Rstat:
		k = ustat(o+9, i+9);
		PBIT16(o+7, k);
		n = 9+k;
		break;
	case Rclunk:
	case Rremove:
		delfid(t->fid);
		break;
	}
	if(type == Rerror && (t->type == Tclunk || t->type == Tremove))
		delfid(t->fid);
	PBIT32(o, n);
	return n;
}

static void
pump(int from, int to, int (*conv)(uchar*, uchar*, int), char *what)
{
	uchar *ib, *ob;
	int n;

	ib = malloc(Maxmsg);
	ob = malloc(Maxmsg);
	if(ib == nil || ob == nil)
		sysfatal("out of memory");
	while((n = read9pmsg(from, ib, Maxmsg)) > 0){
		if(debug)
			fprint(2, "%s %d %d\n", what, ib[BIT32SZ], n);
		n = conv(ob, ib, n);
		if(write(to, ob, n) != n)
			break;
	}
	if(debug)
		fprint(2, "%s: done: %r\n", what);
}

static void
usage(void)
{
	fprint(2, "usage: %s [-D] [-u user] [-s srvname] tag\n", argv0);
	exits("usage");
}

void
main(int argc, char **argv)
{
	char *srv, path[128];
	int fd, sfd, p[2];

	srv = nil;
	ARGBEGIN{
	case 'D':
		debug++;
		break;
	case 'u':
		uname = EARGF(usage());
		break;
	case 's':
		srv = EARGF(usage());
		break;
	default:
		usage();
	}ARGEND
	if(argc != 1)
		usage();
	if(srv == nil)
		srv = argv[0];

	snprint(path, sizeof path, "/dev/virtfs/%s", argv[0]);
	if((fd = open(path, ORDWR)) < 0)
		sysfatal("open %s: %r", path);
	if(pipe(p) < 0)
		sysfatal("pipe: %r");
	snprint(path, sizeof path, "/srv/%s", srv);
	if((sfd = create(path, OWRITE|ORCLOSE, 0600)) < 0)
		sysfatal("create %s: %r", path);
	if(fprint(sfd, "%d", p[0]) < 0)
		sysfatal("post %s: %r", path);
	close(p[0]);

	switch(rfork(RFPROC|RFNOWAIT|RFNOTEG|RFFDG|RFMEM)){
	case -1:
		sysfatal("rfork: %r");
	case 0:
		break;
	default:
		exits(nil);
	}
	switch(rfork(RFPROC|RFMEM|RFNOWAIT)){
	case -1:
		sysfatal("rfork: %r");
	case 0:
		pump(fd, p[1], rconv, "r");
		postnote(PNGROUP, getpid(), "kill");
		exits(nil);
	default:
		pump(p[1], fd, tconv, "t");
		postnote(PNGROUP, getpid(), "kill");
		exits(nil);
	}
}
