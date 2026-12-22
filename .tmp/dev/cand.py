import importlib.machinery,importlib.util,sys,pathlib,collections
sys.dont_write_bytecode=True; sys.path.insert(0,'admin')
l=importlib.machinery.SourceFileLoader("br","admin/bench-report"); m=importlib.util.module_from_spec(importlib.util.spec_from_loader("br",l)); l.exec_module(m)
bad=[]; m.fail=bad.append
t=m.load_verified(summary=pathlib.Path('.tmp/dev/loc/sum/lean-proofs.json'))
print(len(bad),bad[:3])
for i,e in enumerate(t,1):
    if e['library']!='rind': continue
    s=m.status_of(e); b=e.get('blockers')
    if s=='assumed' and not b or s=='full' or (b and len(b)<=2): print(i,s,e.get('arch'),e['operations'][:3],b,'|',(e.get('note') or '')[:250],'| needs',e.get('needs'))
