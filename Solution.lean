/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos603Lean

/-!
# Erdős Problem 603: proof

Comparator checks that the theorem has the same statement as in `Challenge.lean`.
-/

@[expose] public section

namespace Erdos603

open Cardinal Filter Asymptotics

theorem erdos_603 :
    ∀ C : Cardinal.{0}, ∃ (V : Type) (F : Set (Set V)),
    (∀ A ∈ F, Cardinal.mk A = ℵ₀) ∧
    F.Pairwise (fun (A B : Set V) ↦ Cardinal.mk ↥(A ∩ B) ≠ 2) ∧
    ⋃₀ F = Set.univ ∧
    ∀ c : V → C.out, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, c x = c y :=
  Erdos603Proof.erdos_603'

end Erdos603
