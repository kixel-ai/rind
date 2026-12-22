import shutil,subprocess,sys,os,concurrent.futures as cf
from pathlib import Path
root=Path('.').resolve(); out=root/'.tmp/dev/mut'
M=[
 ("axioms only through statements","lean_dependencies.py",'            for dep in bodies:\n                yield dep, stated and kind == "definition"','            for dep in bodies:\n                if kind == "theorem": continue\n                yield dep, stated and kind == "definition"'),
 ("trusted axiom's statement unchecked","lean_dependencies.py",'statement = stated or kind in ("axiom", "bv_decide")','statement = stated'),
 ("proof-only definitions block","lean_dependencies.py",'if kind == "theorem" or (kind == "definition" and not stated):','if kind == "theorem":'),
 ("ungrounded specs ignored","lean_dependencies.py",'            if spec or not trusted_declaration','            if not trusted_declaration'),
 ("definition bodies unwalked","lean_dependencies.py",'yield dep, stated and kind == "definition"','yield dep, False'),
 ("proofs in stated definitions unwalked","kernel-replay.lean",'| _ => ci.getUsedConstantsAsSet\n    let bodies','| .thmInfo _ => ci.type.getUsedConstantsAsSet\n      | _ => ci.getUsedConstantsAsSet\n    let bodies'),
 ("mutual siblings dropped","kernel-replay.lean",'| .inductInfo i => i.all.foldl NameSet.insert ci.getUsedConstantsAsSet\n','| .inductInfo i => .ofList (i.all.filter (· == n))\n'),
 ("EllipticCurve reviewed","lean_dependencies.py",'        "EllipticCurve": "elliptic-curve/",\n',''),
 ("hypotheses unread","lean_dependencies.py",'for a in statements[owner]["assumes"] for r in','for a in [] for r in'),
 ("circular proofs accepted","lean_dependencies.py",'not closed.isdisjoint(r["by"])','not set(theorems).isdisjoint(r["by"])'),
 ("conditional proof discharges","lean_dependencies.py",'if not any(map(conditional, s["assumes"]))}','}'),
 ("bv_decide statements exempt","lean_dependencies.py",'stated or kind in ("axiom", "bv_decide")','stated or kind == "axiom"'),
 ("conditional conclusion establishes","lean_dependencies.py",'(name in outright or c not in s["concludes"])','True'),
 ("a contract of one holds of all","lean_dependencies.py",'not node["closed"] and (node["value"] or not code):','not node["closed"]:'),
 ("no value is rind's own","lean_dependencies.py",'(node["value"] or not code)','not code'),
 ("an enum is a value","kernel-replay.lean",'c.numFields > 0','true'),
 ("one own value is enough","kernel-replay.lean",'(i ≥ below && !taken.contains (ctx.length - 1 - i))','true'),
 ("a hidden input is a ghost","kernel-replay.lean",'    let bound := dependsOn env scope\n','    let bound : List Nat := []\n'),
 ("a result comes from nothing","kernel-replay.lean",'return ← inner ran then_','return ← inner (.sort 0) then_'),
 ("a result comes from everything","kernel-replay.lean",'return ← inner ran then_','return ← inner e then_'),
 ("ties unread","kernel-replay.lean",'taken.all','taken.vars'),
 ("hypotheses' code counts","kernel-replay.lean",'      takenBy find own ([level] :: env) true b\n','      takenBy find own env false d\n      takenBy find own ([level] :: env) true b\n'),
 ("a number alone is an invariant","kernel-replay.lean","  args.any (fun a => if let .bvar i := skipMData a then isOwn i else false) &&\n","  !args.isEmpty &&\n"),
 ("any condition within is met","lean_dependencies.py",'used.isdisjoint((p, t) for p in r.get("within", []))','not r.get("within")'),
 ("an unnamed condition is met","lean_dependencies.py",'used.isdisjoint((p, t) for p in r.get("within", []))]','used.isdisjoint((p, t) for p in r.get("within", [])) and not any(x == t for _, x in used)]'),
 ("a use proves by another","lean_dependencies.py",'(p, t) for p in r.get("within", [])','(p, u) for p in r.get("within", []) for u in theorems'),
 ("conditions within never met","lean_dependencies.py",'return [r for r in evidence[t]["assumes"] if used','return [r for r in evidence[t]["assumes"] if True or used'),
 ("a listed code claim passes","lean_dependencies.py",'if predicate and not code and not node["closed"] and untargeted','if predicate and not node["closed"] and untargeted'),
 ("a listed universal claim passes","lean_dependencies.py",'if predicate and not code and not node["closed"] and untargeted','if predicate and not code and untargeted'),
 ("any input restriction passes","lean_dependencies.py",'and untargeted(predicate) in INPUT_PRECONDITIONS','and True'),
 ("a denial decomposed","kernel-replay.lean",'if head.isConstOf ``Not then pure #[] else args','args'),
 ("a denial of the environment","lean_dependencies.py",' and not denies',''),
 ("conclusion not unfolded","kernel-replay.lean",'if isProposition find ctx e != some false && !path.contains n then','if false && !path.contains n then'),
 ("structure fields not read","kernel-replay.lean",'              statementOf find taken (if claimed then n :: inside else inside) (n :: path) (before ++ ctx) false claimed d','              if false then statementOf find taken (if claimed then n :: inside else inside) (n :: path) (before ++ ctx) false claimed d'),
 ("data carrying proofs ignored","kernel-replay.lean",'unless carriers.isEmpty do','if false && !carriers.isEmpty then'),
 ("bundled claim hidden by entry check","lean_dependencies.py",'return any(met) and all(','return any(met) or all('),
 ("negated predicate establishes","kernel-replay.lean",'if head.isConstOf ``Not || head.isConstOf ``Iff || head.isConstOf ``Or then','if false then'),
 ("a disjunct establishes","kernel-replay.lean"," || head.isConstOf ``Or",""),
 ("everything is within","kernel-replay.lean",'if outright then fields else ("within"','if false then fields else ("within"'),
 ("nothing is within","kernel-replay.lean",'if outright then fields else ("within"','if true then fields else ("within"'),
 ("library types carry nothing","kernel-replay.lean",'let mut found := claimsWithin find ctx type','let mut found := if true then #[] else claimsWithin find ctx type'),
 ("no claims passes","lean_dependencies.py",'return bool(node["claims"]) and not denies','return not denies'),
 ("a claim captures a variable","lean_dependencies.py",'return not escapes(a) and','return'),
 ("a preserving step starts itself","lean_dependencies.py",'return not closed.isdisjoint(r["by"])','return not closed.isdisjoint(r["by"]) or len(r["by"]) > 1'),
]
def one(i):
    n,f,a,b=M[i]; d=out/str(i); shutil.rmtree(d,ignore_errors=True); (d/'proofs').mkdir(parents=True)
    shutil.copytree(root/'admin',d/'admin'); shutil.copy(root/'proofs/lean-toolchain',d/'proofs'); shutil.copy(root/'proofs/allowed-axioms.jsonl',d/'proofs')
    for x in ('Rind',): os.symlink(root/'proofs'/x,d/'proofs'/x)
    os.symlink(root/'benchmarks',d/'benchmarks'); os.symlink(root/'thirdparty',d/'thirdparty'); os.symlink(root/'rind',d/'rind')
    p=d/'admin'/f; s=p.read_text(); assert s.count(a)>=1,(n,s.count(a)); s=s.replace(a,b)
    if 'theorems_' in b: s=s.replace('    closed = set()\n\n    def met','    closed = set()\n    theorems_ = set(theorems)\n\n    def met')
    p.write_text(s)
    r=subprocess.run([sys.executable,'admin/test-lean-dependencies'],cwd=d,capture_output=True,text=True)
    return n,r.returncode,(r.stdout+r.stderr).strip().splitlines()[-1:] 
if __name__=='__main__':
    os.environ['PATH']=os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.36.0/bin:')+os.environ['PATH']
    with cf.ThreadPoolExecutor(8) as ex:
        for r in ex.map(one,range(int(sys.argv[1]) if len(sys.argv)>1 else 0,len(M))): print('SURVIVED' if r[1]==0 else 'caught  ',r[0],'|',str(r[2])[:170])
    shutil.rmtree(out)
