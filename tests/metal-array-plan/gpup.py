# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""Independent test-only GPUPlan writer and decoder for mutating trusted fixtures."""
from functools import lru_cache
from pathlib import Path
import io, os, struct, subprocess

@lru_cache(128)
def hash(data):
    return bytes.fromhex(subprocess.check_output(
        [os.environ['GPUP_HASH']], input=data, timeout=10).decode().strip())

def codec(p, raw=None):
    reading = raw is not None
    b = io.BytesIO(raw or b'')
    def take(n):
        data = b.read(n)
        if len(data) != n:
            raise ValueError('short GPUP')
        return data
    def scalar(fmt, x=None):
        if reading:
            return struct.unpack('<'+fmt, take(struct.calcsize('<'+fmt)))[0]
        b.write(struct.pack('<'+fmt, x))
        return x
    def fields(d, fmt):
        for spec in fmt.split():
            f,k = spec[0],spec[1:]
            if f=='T':
                if reading:
                    d[k] = take(scalar('I')).decode()
                else:
                    v = d[k].encode()
                    scalar('I',len(v))
                    b.write(v)
            else:
                d[k] = scalar(f, d.get(k))
    def items(d,k,fmt):
        if reading:
            d[k] = [{} for _ in range(scalar('I'))]
        else:
            scalar('I',len(d[k]))
        for v in d[k]:
            fields(v,fmt)
            yield v
    if reading:
        if take(8)!=b'GPUP\2\0\0\0' or scalar('Q')!=len(raw):
            raise ValueError('bad GPUP header')
        sizes = [scalar('Q') for _ in range(5)]
        fields(p,'Bfamily Bprofile Blanguage Bflags Iwire Qfeatures Qcredits')
        p['requests'],p['build'] = take(32),take(32)
        if take(32)!=hash(raw[:144]+raw[176:]):
            raise ValueError('bad GPUP body digest')
    else:
        b.write(bytes(176))
    boundaries = [176]
    fields(p,'Tname')
    for a in items(p,'allocs','Tid Brole Qsize Qalign Bback'):
        if a['back']==6:
            fields(a,'Tfile Qfile_bytes')
            if reading: a['file_key']=take(32)
            else: b.write(a['file_key'])
            fields(a,'Ttensor')
        if a['back']==4: fields(a,'Iparent Qoffset')
    boundaries.append(b.tell())
    list(items(p,'views','Tid Ialloc Bdtype Btrans Baccess Irank Qoffset Qrows Qcols qrs qcs'))
    boundaries.append(b.tell())
    for k in items(p,'kernels','Tentry'):
        if reading:
            digest = take(32)
            k['code'] = take(scalar('Q'))
            if hash(k['code'])!=digest: raise ValueError('bad kernel digest')
        else:
            b.write(hash(k['code']))
            scalar('Q',len(k['code']))
            b.write(k['code'])
        fields(k,'Bfp Qfeatures Tschedule Iwidth Qstatic Qdynamic Iregs')
        list(items(k,'params','Bkind Bdtype Baccess Qalign'))
    boundaries.append(b.tell())
    list(items(p,'extents','Tname Qmin Qmax Qmultiple'))
    for d in items(p,'dispatches','Tid Ikernel Babi'):
        if reading:
            d['deps'] = [scalar('I') for _ in range(scalar('I'))]
        else:
            scalar('I',len(d['deps']))
            for v in d['deps']: scalar('I',v)
        if reading: d['grid'] = [{},{},{}]
        for g in d['grid']:
            fields(g,'Btag')
            fields(g,'Qvalue' if g['tag']==1 else 'Iextent Qdivisor')
        fields(d,'Ix Iy Iz')
        ps = p['kernels'][d['kernel']]['params']
        if reading: d['args'] = [None]*len(ps)
        for i,a in enumerate(ps):
            d['args'][i] = scalar('Q' if a['kind']==2 else 'I',d['args'][i])
        fields(d,'Bsync')
    boundaries.append(b.tell())
    list(items(p,'exports','Iview Bpolicy'))
    list(items(p,'checks','Btag Iview Qlimit'))
    boundaries.append(b.tell())
    actual = [y-x for x,y in zip(boundaries,boundaries[1:])]
    if reading:
        if sizes!=actual or b.tell()!=len(raw): raise ValueError('GPUP framing')
        return p
    b.seek(0)
    b.write(struct.pack('<4sHH6Q',b'GPUP',2,0,boundaries[-1],*actual))
    fields(p,'Bfamily Bprofile Blanguage Bflags Iwire Qfeatures Qcredits')
    b.write(p['requests']+p['build'])
    assert b.tell()==144
    b.write(hash(b.getvalue()[:144]+b.getvalue()[176:]))
    return b.getvalue()

def read(path):
    return codec({}, Path(path).read_bytes())

def encode(plan):
    return codec(plan)

def write(path, plan):
    data = encode(plan)
    Path(path).write_bytes(data)
    return data[144:176].hex()
