"""Evidence from .tmp/dev/loc with the real classifier; writes loc/sum/lean-proofs.json, stated.json."""
import sys,json,tomllib,time,collections,concurrent.futures as cf
from pathlib import Path
sys.path.insert(0,'admin')
import lean_dependencies as L
D=Path('.tmp/dev/loc/all'); M=L.reviewed_modules(); AX=L.audited_axioms()
roots=L.theorem_roots(tomllib.load(open('benchmarks/verified.toml','rb'))['verified']); W={tuple(r.split('.')):r for r in roots}
def one(p):
    with open(p) as f: g=L.Graph(map(json.loads,f),M,AX)
    here=sorted(W.keys()&g.declarations.keys()); b,s=g.classify(here)
    dec={(o,n) for n,a in g.declarations.items() for o,k,_,_ in a if k=='definition'}
    return b,s,g.statements,{(o,n) for o,n in dec if L.untargeted(n) or 1} if False else dec
if __name__=='__main__':
    t=time.time(); bl={};st={};sm=set();dec=set()
    fs=sorted(D.glob('*.jsonl'),key=lambda p:-p.stat().st_size)
    with cf.ProcessPoolExecutor(8) as ex:
        for b,s,g,d in ex.map(one,fs):
            for k,v in b.items(): bl.setdefault(W[k],set()).update(v)
            sm|=s; dec|=d
            for k,v in g.items():
                if k in W: st[W[k]]=v
    print('missing',roots-bl.keys(),roots-st.keys())
    OUT=L.unconditional(st)
    ev={r:{"blockers":sorted(bl.get(r,["MISSING"])),"assumes":L.assumptions(r,st,OUT) if r in st else []} for r in sorted(roots)}
    o=Path('.tmp/dev/loc/sum'); o.mkdir(exist_ok=True)
    (o/'lean-proofs.json').write_text(json.dumps({"inputs":"0"*64,"theorems":ev,"checksum":L.checksum(["0"*64,ev])}))
    Path('.tmp/dev/stated.json').write_text(json.dumps(sorted(map(list,sm))))
    print(len(ev),sum(not e['blockers'] for e in ev.values()),'without blockers',sum(not e['blockers'] and not e['assumes'] for e in ev.values()),'wholly clean',round(time.time()-t),'s')
    print('stale reviewed',len(M-sm)); print('unused names',L.untargeted_unused(dec))
    spec={m if n is None else f"{m}:{x}" for m,(_,n) in L.SPECS_AWAITING_GROUNDING.items() for x in (n or [None])}
    print('stale specs',spec-{L.ungrounded_spec(m,n) for m,n in dec})
