import sys, random
from mulsym import *
SUBS=[(110,183),(185,268),(270,347),(349,424)]
# accumulator weights at each boundary j (0..3, 4 = next round's 0)
def acc_weights(j):
    w={}
    if j in (0,4):
        w[('g','r9')]=0; w[('f',8)]=1; w[('f',16)]=2; w[('f',24)]=3
        for k in range(1,9):
            for l in range(4): w[('v',f'xmm{k}',l)]=4*k+l
    elif j==1:
        w[('g','r10')]=0; w[('g','r11')]=1; w[('g','r12')]=2
        for k in range(1,9):
            for l in range(4): w[('v',f'xmm{k}',l)]=4*k+l-1
        w[('v','xmm9',0)]=15
    elif j==2:
        w[('g','r11')]=0; w[('g','r12')]=1
        for k in range(1,10):
            for l in range(4): w[('v',f'xmm{k}',l)]=4*k+l-2
    elif j==3:
        w[('g','r11')]=0; w[('g','r12')]=0
        for k in range(1,10):
            for l in range(4): w[('v',f'xmm{k}',l)]=4*k+l-3
    return w
def leafname(key):
    if key[0]=='g': return f"s.vg.gpr .{key[1]}"
    if key[0]=='f': return f"fw {key[1]}"
    return f"Y .{key[1]} {key[2]}"
def temps(j):
    """input temps at boundary j: key -> E (memory leaves relative to this round's r13 base)"""
    t={('v','xmm14',l):L("0",0) for l in range(4)}
    t.update({('v','xmm15',l):('mask15',) for l in range(4)})
    b=8*j
    t.update({('v','xmm10',l):L(f"bw {b}",BA) for l in range(4)}); t[('g','rbx')]=L(f"bw {b}",BA)
    if j==3:
        for l in range(4): t[('v','xmm0',l)]=L(f"aw {8+8*l}",BA); t[('v','xmm12',l)]=L(f"aw {40+8*l}",BA)
    return t
def mkstate(j,B):
    s=St(); w=acc_weights(j); t=temps(j)
    for k in range(16):
        s.v[f'xmm{k}']=[L(f"Y .xmm{k} {i}",2**64-1) for i in range(4)]
    for key,e in t.items():
        if key[0]=='v': s.v[key[1]][key[2]]=e
        else: s.g[key[1]]=e
    for key in w:
        e=L(leafname(key),B[j].get(key,0))
        if key[0]=='v': s.v[key[1]][key[2]]=e
        elif key[0]=='g': s.g[key[1]]=e
        else: s.f[key[1]]=e
    return s
def run(j,B):
    s=mkstate(j,B)
    for a,ins in lines(*SUBS[j]): step(s,ins)
    return s
def outputs(j,s):
    """accumulators at boundary j+1 as E (renamed for j==3)"""
    w=acc_weights(j+1); out={}
    for key in w:
        if key[0]=='v': out[key]=s.v[key[1]][key[2]]
        elif key[0]=='g': out[key]=s.g[key[1]]
        else: out[key]=s.f[key[1]]
    return out
def regmax(Bj):
    out={}
    for key in Bj:
        out[key]=max(vv for kk,vv in Bj.items() if kk[:2]==key[:2])
    return out
def fixpoint():
    B={j:{} for j in range(5)}
    for it in range(60):
        changed=False
        for j in range(4):
            s=run(j,B); out=outputs(j,s)
            tgt=B[(j+1)%4]
            for key,e in out.items():
                assert fits(e),(j,key)
                u=ub(e)
                if u>tgt.get(key,0): tgt[key]=u; changed=True
            B[(j+1)%4]=regmax(tgt)
        if not changed: return B,it
    raise Exception('no fixpoint')
if __name__=='__main__':
    B,it=fixpoint(); print('fixpoint after',it)
    for j in range(4):
        print(j,{(k[1] if k[0]!='v' else k[1]+'.'+str(k[2])):round(v/2**58,2) for k,v in sorted(B[j].items(),key=str)})

def check_identity(trials=50):
    B,_=fixpoint()
    for j in range(4):
        for t in range(trials):
            s=run(j,B)
            env={}
            # random a,n,b with a[36..39]=n[36..39]=0
            for i in range(40):
                env[f"aw {8*i}"]=random.randint(0,BA) if i<36 else 0
                env[f"nw {8*i}"]=random.randint(0,BN) if i<36 else 0
            for i in range(4): env[f"bw {8*i}"]=random.randint(0,BA)
            n0=env["nw 0"]|1; env["nw 0"]=n0
            env['s.vg.gpr .r8']=(-pow(n0,-1,2**29))%2**29 + random.randint(0,2**35)*2**29
            env["0"]=0
            w=acc_weights(j)
            for key in w: env[leafname(key)]=random.randint(0,B[j].get(key,0))
            Vin=sum(env[leafname(k)]*2**(29*wt) for k,wt in w.items())
            out=outputs(j,s); w1=acc_weights(j+1)
            Vout=sum(ev(e,env)*2**(29*w1[k]) for k,e in out.items())
            # q: find the q leaf used: the broadcast in xmm11
            qe=s.v['xmm11'][0]; q=ev(qe,env)
            A=sum(env[f"aw {8*i}"]*2**(29*i) for i in range(40)); N=sum(env[f"nw {8*i}"]*2**(29*i) for i in range(40))
            b=env[f"bw {8*j}"]
            if Vout*2**29!=Vin+A*b+N*q:
                print('mismatch',j,t,(Vout*2**29-(Vin+A*b+N*q))); return False
    print('identity ok'); return True
