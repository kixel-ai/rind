import sys
from mulsym import *
from mulplan import *
import mulsym, random
B,_=fixpoint()
B0=B[0]
def tail_run():
    s=St()
    for k in range(1,9):
        s.v[f'xmm{k}']=[L(f"Y .xmm{k} {i}",B0[('v',f'xmm{k}',i)]) for i in range(4)]
    s.v['xmm14']=[('leaf','0',0)]*4
    s.v['xmm15']=['mask']*4
    s.v['xmm0']=[L("g9",B0[('g','r9')])]+[L(f"qword256 v {i}",B0[('f',8*i)]) for i in (1,2,3)]
    out={}
    for a,ins in lines(428,538):
        m=re.fullmatch(r'\.vg \(\.vmovdquStore \.l256 \(m \.rdi \(?(-?\d+)\)?\) \.(\w+)\)',ins)
        if m:
            d=int(m.group(1)); x=s.rv(m.group(2))
            for i in range(4): out[(d+128)//8+i]=x[i]
            continue
        step(s,ins)
    return s,out
if __name__=='__main__':
    s,out=tail_run()
    print(len(out), sorted(out)[:3], sorted(out)[-3:])
    print('max ub', max(ub(e) for e in out.values()), 2**29+63, all(fits(e) for e in out.values()))
    # identity check: sum out*2^(29k) + dropped*2^1044 == V_in
    allc=[]
    for e in out.values(): find=None
    for t in range(20):
        env={}
        for k in range(1,9):
            for i in range(4): env[f"Y .xmm{k} {i}"]=random.randint(0,B0[('v',f'xmm{k}',i)])
        env['g9']=random.randint(0,B0[('g','r9')])
        for i in (1,2,3): env[f"qword256 v {i}"]=random.randint(0,B0[('f',8*i)])
        vin=env['g9']+sum(env[f"qword256 v {i}"]<<(29*i) for i in (1,2,3))+sum(env[f"Y .xmm{k} {i}"]<<(29*(4*k+i)) for k in range(1,9) for i in range(4))
        vout=sum(ev(out[k],env)<<(29*k) for k in range(36))
        d=vin-vout
        assert d>=0 and d%2**1044==0
        if vin<2**1044: assert d==0
    print('identity ok; dropped carries are vin-vout >> 1044')
