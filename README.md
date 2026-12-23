# Erdős Problem 603 in Lean


A Lean 4 proof of `Erdos603.erdos_603` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/ErdosProblems/603.lean)
(commit `f7c94ead`), the formal statement of
[Erdős Problem 603](https://www.erdosproblems.com/603): for every cardinal `C` there is a family
of countably infinite sets, no two meeting in exactly two points, such that every colouring of
the union with `C` colours has a monochromatic member. So the "smallest cardinal" asked for does
not exist.

**Source of the argument.** The proof formalizes Theorem 1 of
[*A note on Erdős Problem #603*](https://www.ulam.ai/research/erdos603.pdf) (ulam.ai,
21 April 2026). formal-conjectures credits that solution to GPT 5.4 Pro prompted by Przemek
Chojecki, and erdosproblems.com lists the problem as solved citing the note. The mathematics is
not ours; this repository contributes the Lean proof. The Erdős-Rado relation
`(2^ν)⁺ → (ω)²_ν` that the note quotes (Erdős and Rado, Bull. AMS 62 (1956)) is not in Mathlib
and is proved here (`Erdos603Proof.erdosRado`), by a closure set and Zorn's lemma. A separate
Lean proof of the full cardinal Erdős-Rado theorem exists in
[EgoFakeFantasy/InfinitaryCombinatorics](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/blob/fc2c313e9355eb4aeb876129e1c1f827664c6bab/InfinitaryCombinatorics/Partitions/ErdosRado.lean)
(`Arrow.erdosRado`); this repository does not use it.

What this repository adds is narrow: a proof of `erdos_603` exactly as stated in
formal-conjectures at the pinned commit `f7c94ead`, packaged for Palomar. Neither the result nor
its Lean proof is new.

## Earlier Lean work

Our proof was developed independently; we found afterwards that others had already formalized
this result in Lean. No code is shared.

- [plby/lean-proofs](https://github.com/plby/lean-proofs) (2026-08-17): `Erdos603.erdos_603`,
  with a Comparator challenge (`src/latest/ErdosProblems/Erdos603.lean`).
- [CreizyLabs/bounty_solves](https://github.com/CreizyLabs/bounty_solves) (2026-11-19): the same
  result in its own Mathlib-only wording
  (`bountysolves/JSP_000490_Erdos603_ForbiddenIntersectionTwo.lean`), not the formal-conjectures
  declaration.
- [Frostbyrne/erdos-lean](https://github.com/Frostbyrne/erdos-lean) (2026-12-07):
  `Erdos603.erdos_603`, checked against formal-conjectures with `type_of%`
  (`ErdosLean/Erdos603.lean`, `ErdosLean/Check603.lean`).

Dates are the first public commit of the relevant proof.

| formal-conjectures declaration | proof here |
|---|---|
| `Erdos603.erdos_603` | `Erdos603Proof.erdos_603'` (`Erdos603Lean/Basic.lean`) |

## Layout

- `Challenge.lean`: the statement copied verbatim from formal-conjectures (with `sorry`).
- `Solution.lean`: the same statement, proved.
- `Erdos603Lean/Basic.lean`: the proof.
- `comparator.json`, `formalization.yaml`, `upstream-check.json`.

## Build and check

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean v4.36.0, Mathlib v4.36.0), Python 3, and `bwrap` for Comparator.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py     # module headers, <= 10,000 lines per file
./scripts/verify-comparator.sh            # Solution proves exactly the Challenge statements
ruby scripts/validate-formalization.rb    # formalization.yaml (needs Ruby)
```

Check against formal-conjectures (statement match and axioms):

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout f7c94ead8e854bbbda427bf4d1238d3a6074a66a
(cd fc && lake exe cache get && lake build FormalConjectures.ErdosProblems.«603»)
python3 scripts/check_upstream.py fc
```

`check_upstream.py` compiles each proof module inside the formal-conjectures checkout with this
repository's statement copies replaced by the upstream file, and checks
`example : type_of% @<upstream declaration> := @<our proof>` and `#print axioms`.

## Verification output

See `VERIFICATION.md`.

## AI use

All Lean code in this repository was written by Claude Opus 5.5 agents in Claude Code. A
deterministic gate (compile, forbidden-token scan, `#print axioms`, statement match against
formal-conjectures) accepted each file; no model judged its own output. Agreement of
the statements with formal-conjectures was checked mechanically; Jingze Liu reviewed the proof
repository and the verification results but did not audit the statements line by line by hand,
and is responsible for this repository. Details are in `formalization.yaml`.

## Licence

Apache-2.0. The copied statement is from formal-conjectures (Apache-2.0, The Formal
Conjectures Authors).

To submit to Palomar, use the [submission form](https://submit.palomar-registry.org/).
