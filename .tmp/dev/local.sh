#!/usr/bin/env bash
# Audit this checkout's own oleans, in 4 shards: graph and statements to .tmp/dev/loc
set -euo pipefail
cd "$(dirname "$0")/../.."; here=$PWD; o=.tmp/dev/loc; rm -rf $o; mkdir -p $o
python3 - <<'P'
from pathlib import Path
import re,tomllib
s=Path("admin/kernel-replay.lean").read_text()
a="    let env ← importModules imports"; assert s.count(a)==1
s=s.replace(a,'    if let some want ← IO.getEnv "ONLY" then\n      unless (want.splitOn ",").contains (toString n) do continue\n'+a)
Path(".tmp/dev/all-only.lean").write_text(s)
import os
P=Path("proofs"); pk=[(P,tomllib.loads((P/"lakefile.toml").read_text()))]
for r in pk[0][1].get("require",[]):
    if "path" in r: q=P/r["path"]; pk.append((q,tomllib.loads((q/"lakefile.toml").read_text())))
dirs={str(p/l.get("srcDir",".")) :p for p,k in pk for l in k["lean_lib"]}
def src(m):
    for d,p in dirs.items():
        f=Path(d)/(m.replace(".","/")+".lean")
        if f.is_file(): return f,p
imp={}
st=[".".join(f.relative_to(P).with_suffix("").parts) for f in (P/"Rind").rglob("*.lean")]
while st:
    m=st.pop()
    if m in imp or not (x:=src(m)): continue
    imp[m]=re.findall(r"(?m)^\s*(?:public )?(?:meta )?import (?:all )?(\S+)",x[0].read_text()); st+=imp[m]
bad={m for m in imp if not (src(m)[1]/".lake/build/lib/lean"/(m.replace(".","/")+".olean")).is_file()}
while (n:={m for m,i in imp.items() if m not in bad and bad&set(i)}): bad|=n
print(len(imp),"modules; unbuilt:",sorted(bad))
Path(".tmp/dev/loc.modules").write_text("\n".join(sorted(imp.keys()-bad))+"\n")
P
python3 admin/lean_dependencies.py --roots > .tmp/dev/roots
export LEAN_PATH=$(for d in $here/proofs/.lake/packages/*/.lake/build/lib/lean $here/proofs/.lake/packages/aeneas/backends/lean/.lake/build/lib/lean $here/proofs/.lake/build/lib/lean $here/proofs/verified-garbage/.lake/build/lib/lean $here/proofs/elliptic-curve/.lake/build/lib/lean $here/proofs/curve25519-dalek/.lake/build/lib/lean; do [ -d "$d" ] && printf '%s:' "$d"; done)
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH
cd proofs; M=../.tmp/dev/loc.modules; pids=()
for i in 0 1 2 3; do mkdir ../$o/$i; ONLY=$(seq -s, $i 4 60) ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean --run ../.tmp/dev/all-only.lean --workers=1 --skip-replay=$M --allowed-axioms=allowed-axioms.jsonl --dependencies=../$o/$i --roots=../.tmp/dev/roots @$M > ../$o/$i.log 2>&1 & pids+=($!); done
r=0; for p in ${pids[@]}; do wait $p || r=1; done; tail -n 3 ../$o/*.log; exit $r
