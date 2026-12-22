import json,tomllib,sys,collections
sys.path.insert(0,'admin'); import lean_dependencies as L
ev=json.load(open(sys.argv[1] if len(sys.argv)>1 else '.tmp/dev/loc/sum/lean-proofs.json')); ev=ev.get('theorems',ev)
v=tomllib.load(open('benchmarks/verified.toml','rb'))['verified']; c=collections.Counter(); n=only=0
for i,e in enumerate(v,1):
    if not e.get('theorems'): continue
    o=L.open_assumptions(e['theorems'],ev); names={x.rsplit('.',1)[-1] if not x.startswith('a claim') else x for r in o.values() for x in r}
    n+=bool(names); c.update(names)
    if names and not any(ev[t]['blockers'] for t in e['theorems']): only+=1; print('ONLY',i,names)
print(n,'of',sum('theorems' in e for e in v),'only',only); print(c.most_common(50))
