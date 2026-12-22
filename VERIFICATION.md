# Verification output (2026-12-22, WSL2, Lean v4.36.0, Mathlib v4.36.0)

Commands from README.md, run on this repository's tree; formal-conjectures checkout at
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a`.

```text
$ python3 scripts/check-lean-sources.py
$ wc -l (all .lean files)
    3 ./Erdos603Lean.lean
   29 ./Solution.lean
   36 ./Challenge.lean
  337 ./Erdos603Lean/Basic.lean
  405 total
$ formalization.yaml against the formalization.yaml v0.4 JSON schema
schema errors: 0
$ lake build
warning: Challenge.lean:28:8: declaration uses `sorry`
Build completed successfully (18260 jobs).
$ ./scripts/verify-comparator.sh
con-ron kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
exit 0
$ python3 scripts/check_upstream.py <formal-conjectures>
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: clean
PASS Erdos603Lean/Basic.lean: rc=0
  #print axioms Erdos603Proof.erdos_603': [propext, Classical.choice, Quot.sound]
  checked: example : type_of% @Erdos603.erdos_603 := @Erdos603Proof.erdos_603'
UPSTREAM CHECK PASS
```
