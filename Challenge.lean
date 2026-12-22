/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Erdős Problem 603: statement

Verbatim copy of `erdos_603` in formal-conjectures `FormalConjectures/ErdosProblems/603.lean` at
commit `f7c94ead8e854bbbda427bf4d1238d3a6074a66a`. Reference: <https://www.erdosproblems.com/603>.
-/

@[expose] public section

namespace Erdos603

open Cardinal Filter Asymptotics

/--
Let $(A_i)$ be a family of countably infinite sets such that $\lvert A_i\cap A_j\rvert \neq 2$ for
all $i\neq j$. There is no cardinal $C$ such that $\cup A_i$ can always be coloured with at most
$C$ colours so that no $A_i$ is monochromatic: for every cardinal $C$ some such family has a
monochromatic member under every $C$-colouring.
-/
theorem erdos_603 :
    ∀ C : Cardinal.{0}, ∃ (V : Type) (F : Set (Set V)),
    (∀ A ∈ F, Cardinal.mk A = ℵ₀) ∧
    F.Pairwise (fun (A B : Set V) ↦ Cardinal.mk ↥(A ∩ B) ≠ 2) ∧
    ⋃₀ F = Set.univ ∧
    ∀ c : V → C.out, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, c x = c y := by
  sorry

end Erdos603
