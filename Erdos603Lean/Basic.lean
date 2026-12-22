/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Erdős Problem 603: a proof

For every cardinal `C` there is a family of countably infinite sets, pairwise intersections never
of size two, such that every colouring of the union with `C` colours has a monochromatic member.

Construction (as in "A note on Erdős Problem #603", 2026): the ground set is the set `[S]²` of
pairs `x < y` of a large well-ordered `S`, and the family is `{[X]² : X ⊆ S countably infinite}`.
Two members meet in `[X ∩ Y]²`, of size `0, 1, 3, 6, …` or infinite, never `2`. A monochromatic
member is an infinite homogeneous set for a `C`-colouring of pairs, given by the Erdős–Rado
theorem `(2^ν)⁺ → (ω)²_ν` (`ν = |C| + ℵ₀`), proved below with a closure set and Zorn's lemma.
-/

@[expose] public section

open Cardinal Set

namespace Erdos603Proof

/-- In a regular cardinal (as a well-order), a set of smaller size is strictly bounded. -/
theorem exists_gt_of_mk_lt {κ : Cardinal.{0}} (hκ : κ.IsRegular) (s : Set κ.ord.ToType)
    (hs : #s < κ) : ∃ x, ∀ y ∈ s, y < x := by
  by_contra h
  have hc : IsCofinal s := by
    by_contra h'
    exact h (not_isCofinal_iff.1 h')
  have := Order.cof_le hc
  rw [Ordinal.cof_toType, hκ.cof_ord] at this
  exact absurd this (not_le.2 hs)

section ER

variable {S : Type} [LinearOrder S] [Nonempty S] {C : Type} (c : S → S → C) (ν : Cardinal.{0})

/-- One closure step: add, for every `B ⊆ X` of size `≤ ν` and every colour pattern on `B`, a
point above `B` realising that pattern (if any point does). -/
noncomputable def step (X : Set S) : Set S :=
  X ∪ Set.range (fun p : Σ B : {B : Set X // #B ≤ ν}, (B.1 → C) =>
    Classical.epsilon (fun x : S => (∀ b ∈ p.1.1, (b : S) < x) ∧ ∀ b : p.1.1, c b.1.1 x = p.2 b))

lemma subset_step (X : Set S) : X ⊆ step c ν X := Set.subset_union_left

lemma step_spec (X B : Set S) (hBX : B ⊆ X) (hB : #B ≤ ν) (x : S) (hx : ∀ b ∈ B, b < x) :
    ∃ a ∈ step c ν X, (∀ b ∈ B, b < a) ∧ ∀ b ∈ B, c b a = c b x := by
  let B' : Set X := Subtype.val ⁻¹' B
  have hB' : #B' ≤ ν := (mk_preimage_of_injective _ _ Subtype.val_injective).trans hB
  let p : Σ B : {B : Set X // #B ≤ ν}, (B.1 → C) := ⟨⟨B', hB'⟩, fun b => c b.1.1 x⟩
  have hex : ∃ y : S, (∀ b ∈ p.1.1, (b : S) < y) ∧ ∀ b : p.1.1, c b.1.1 y = p.2 b :=
    ⟨x, fun b hb => hx b hb, fun _ => rfl⟩
  have hs := Classical.epsilon_spec hex
  exact ⟨_, Or.inr ⟨p, rfl⟩, fun b hb => hs.1 ⟨b, hBX hb⟩ hb,
    fun b hb => hs.2 ⟨⟨b, hBX hb⟩, hb⟩⟩

lemma mk_step_le (hν : ℵ₀ ≤ ν) (hC : #C ≤ ν) (X : Set S) (hX : #X ≤ 2 ^ ν) :
    #(step c ν X) ≤ 2 ^ ν := by
  have hμ : ℵ₀ ≤ (2 : Cardinal) ^ ν := hν.trans (cantor ν).le
  have hμν : ((2 : Cardinal) ^ ν) ^ ν = 2 ^ ν := by rw [← power_mul, mul_eq_self hν]
  have hν0 : ν ≠ 0 := (aleph0_pos.trans_le hν).ne'
  refine (mk_union_le _ _).trans (add_le_of_le hμ hX ?_)
  refine mk_range_le.trans ?_
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => (2 : Cardinal) ^ ν) ?_).trans ?_
  · intro B
    rw [← power_def]
    calc #C ^ #B.1 ≤ ν ^ #B.1 := power_le_power_right hC
      _ ≤ ν ^ ν := power_le_power_left hν0 B.2
      _ ≤ (2 ^ ν) ^ ν := power_le_power_right (cantor ν).le
      _ = 2 ^ ν := hμν
  · rw [sum_const']
    have hb : #{B : Set X // #B ≤ ν} ≤ 2 ^ ν := by
      refine (mk_bounded_set_le X ν).trans ?_
      calc max #X ℵ₀ ^ ν ≤ (2 ^ ν) ^ ν := power_le_power_right (max_le hX hμ)
        _ = 2 ^ ν := hμν
    calc #{B : Set X // #B ≤ ν} * 2 ^ ν ≤ 2 ^ ν * 2 ^ ν := by gcongr
      _ = 2 ^ ν := mul_eq_self hμ

variable {T : Type} [LinearOrder T] [WellFoundedLT T]

/-- The closure chain, `chain i = ⋃_{j < i} step (chain j)`. -/
noncomputable def chain : T → Set S :=
  WellFounded.fix (wellFounded_lt (α := T))
    (fun i rec => ⋃ j : Set.Iio i, step c ν (rec j.1 j.2))

lemma chain_eq (i : T) : chain c ν i = ⋃ j : Set.Iio i, step c ν (chain c ν j.1) :=
  WellFounded.fix_eq _ _ _

lemma step_chain_subset {i j : T} (h : j < i) : step c ν (chain c ν j) ⊆ chain c ν i := by
  rw [chain_eq c ν i]
  exact Set.subset_iUnion (fun j : Set.Iio i => step c ν (chain c ν j.1)) ⟨j, h⟩

lemma mk_chain_le (hν : ℵ₀ ≤ ν) (hC : #C ≤ ν) (hT : #T ≤ 2 ^ ν) (i : T) :
    #(chain c ν i) ≤ 2 ^ ν := by
  have hμ : ℵ₀ ≤ (2 : Cardinal) ^ ν := hν.trans (cantor ν).le
  induction i using WellFoundedLT.induction
  rename_i i ih
  rw [chain_eq]
  refine mk_iUnion_le_sum_mk.trans ?_
  refine (sum_le_sum _ (fun _ => (2 : Cardinal) ^ ν)
    (fun (j : Set.Iio i) => mk_step_le c ν hν hC _ (ih j.1 j.2))).trans ?_
  rw [sum_const']
  have h1 : #(Set.Iio i) ≤ 2 ^ ν := (mk_set_le _).trans hT
  calc #(Set.Iio i) * 2 ^ ν ≤ 2 ^ ν * 2 ^ ν := by gcongr
    _ = 2 ^ ν := mul_eq_self hμ

end ER

/-- Erdős–Rado, in the weak form needed here: for every colour type `C` there is an infinite
linear order `S` such that every colouring of its pairs with `C` has a countably infinite
homogeneous set. -/
theorem erdosRado (C : Type) : ∃ (S : Type) (_ : LinearOrder S), Infinite S ∧
    ∀ c : S → S → C, ∃ X : Set S, #X = ℵ₀ ∧ ∃ γ : C,
      ∀ x ∈ X, ∀ y ∈ X, x < y → c x y = γ := by
  set ν : Cardinal.{0} := max #C ℵ₀ with hνdef
  have hν : ℵ₀ ≤ ν := le_max_right _ _
  have hC : #C ≤ ν := le_max_left _ _
  have hνμ : ν < 2 ^ ν := cantor ν
  have hμ : ℵ₀ ≤ (2 : Cardinal) ^ ν := hν.trans hνμ.le
  have hlam : (Order.succ ((2 : Cardinal.{0}) ^ ν)).IsRegular := isRegular_succ hμ
  have hTreg : (Order.succ ν).IsRegular := isRegular_succ hν
  have hSinf : Infinite (Order.succ ((2 : Cardinal.{0}) ^ ν)).ord.ToType := by
    rw [Cardinal.infinite_iff, mk_ord_toType]; exact hμ.trans (Order.le_succ _)
  refine ⟨(Order.succ ((2 : Cardinal.{0}) ^ ν)).ord.ToType, inferInstance, hSinf, ?_⟩
  intro c
  have : Nonempty (Order.succ ((2 : Cardinal.{0}) ^ ν)).ord.ToType := inferInstance
  have hTcard : #(Order.succ ν).ord.ToType ≤ 2 ^ ν := by
    rw [mk_ord_toType]; exact Order.succ_le_of_lt hνμ
  set A : Set (Order.succ ((2 : Cardinal.{0}) ^ ν)).ord.ToType :=
    ⋃ i : (Order.succ ν).ord.ToType, chain c ν i with hA
  have hAcard : #A ≤ 2 ^ ν := by
    refine mk_iUnion_le_sum_mk.trans ?_
    refine (sum_le_sum _ (fun _ => (2 : Cardinal) ^ ν)
      (fun i => mk_chain_le c ν hν hC hTcard i)).trans ?_
    rw [sum_const']
    calc #(Order.succ ν).ord.ToType * 2 ^ ν ≤ 2 ^ ν * 2 ^ ν := by gcongr
      _ = 2 ^ ν := mul_eq_self hμ
  obtain ⟨β, hβ⟩ := exists_gt_of_mk_lt hlam A (hAcard.trans_lt (Order.lt_succ _))
  -- the closure property of `A`
  have closure : ∀ H ⊆ A, #H ≤ ν →
      ∃ a ∈ A, (∀ h ∈ H, h < a) ∧ ∀ h ∈ H, c h a = c h β := by
    intro H hHA hH
    have hidx : ∀ h : H, ∃ i : (Order.succ ν).ord.ToType, h.1 ∈ chain c ν i :=
      fun h => Set.mem_iUnion.1 (hHA h.2)
    choose idx hidx using hidx
    obtain ⟨k, hk⟩ := exists_gt_of_mk_lt hTreg (Set.range idx)
      (mk_range_le.trans_lt (hH.trans_lt (Order.lt_succ ν)))
    have hHk : H ⊆ chain c ν k := fun h hh =>
      step_chain_subset c ν (hk _ ⟨⟨h, hh⟩, rfl⟩) (subset_step c ν _ (hidx ⟨h, hh⟩))
    obtain ⟨k', hk'⟩ := exists_gt_of_mk_lt hTreg {k} (by
      rw [mk_singleton]
      exact (one_lt_aleph0.trans_le hν).trans (Order.lt_succ ν))
    obtain ⟨a, ha, h1, h2⟩ :=
      step_spec c ν (chain c ν k) H hHk hH β (fun h hh => hβ h (hHA hh))
    exact ⟨a, Set.mem_iUnion.2 ⟨k', step_chain_subset c ν (hk' k (Set.mem_singleton k)) ha⟩,
      h1, h2⟩
  -- a maximal set `H ⊆ A` on which `c x y = c x β` for `x < y`
  obtain ⟨H, hHmax⟩ := zorn_subset
    {H : Set (Order.succ ((2 : Cardinal.{0}) ^ ν)).ord.ToType |
      H ⊆ A ∧ ∀ x ∈ H, ∀ y ∈ H, x < y → c x y = c x β} (by
    intro ch hch hchain
    refine ⟨⋃₀ ch, ⟨Set.sUnion_subset fun s hs => (hch hs).1, ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩ hxy
    rcases hchain.total hs ht with hst | hts
    · exact (hch ht).2 x (hst hxs) y hyt hxy
    · exact (hch hs).2 x hxs y (hts hyt) hxy)
  have hHmem := hHmax.prop
  have hbig : ν < #H := by
    by_contra hle
    push Not at hle
    obtain ⟨a, haA, h1, h2⟩ := closure H hHmem.1 hle
    have hins : insert a H ∈ {H : Set (Order.succ ((2 : Cardinal.{0}) ^ ν)).ord.ToType |
        H ⊆ A ∧ ∀ x ∈ H, ∀ y ∈ H, x < y → c x y = c x β} := by
      refine ⟨Set.insert_subset haA hHmem.1, ?_⟩
      rintro x (rfl | hx) y (rfl | hy) hxy
      · exact absurd hxy (lt_irrefl _)
      · exact absurd (h1 y hy) (not_lt.2 hxy.le)
      · exact h2 x hx
      · exact hHmem.2 x hx y hy hxy
    have : a ∈ H := hHmax.2 hins (Set.subset_insert a H) (Set.mem_insert a H)
    exact lt_irrefl a (h1 a this)
  -- pigeonhole on the colour `c h β`
  have : Infinite H := Cardinal.infinite_iff.2 (hν.trans hbig.le)
  let g : H → C ⊕ ℕ := fun h => Sum.inl (c h β)
  have hg : #(C ⊕ ℕ) < #H := by
    rw [mk_sum, lift_id, lift_id, mk_nat]
    exact (add_le_of_le hν hC hν).trans_lt hbig
  obtain ⟨z, hz⟩ := exists_infinite_fiber g hg
  rcases z with γ | n
  · let X0 : Set (Order.succ ((2 : Cardinal.{0}) ^ ν)).ord.ToType :=
      Subtype.val '' (g ⁻¹' {Sum.inl γ})
    have hX0 : ℵ₀ ≤ #X0 := by
      rw [mk_image_eq Subtype.val_injective]
      exact Cardinal.infinite_iff.1 hz
    obtain ⟨X, hXX0, hX⟩ := le_mk_iff_exists_subset.1 hX0
    refine ⟨X, hX, γ, ?_⟩
    have key : ∀ x ∈ X, x ∈ H ∧ c x β = γ := by
      intro x hx
      obtain ⟨h, hh, rfl⟩ := hXX0 hx
      refine ⟨h.2, ?_⟩
      simpa [g] using hh
    intro x hx y hy hxy
    rw [hHmem.2 x (key x hx).1 y (key y hy).1 hxy, (key x hx).2]
  · exfalso
    have hempty : g ⁻¹' {Sum.inr n} = ∅ := by
      ext h
      simp [g]
    exact (Set.infinite_coe_iff.1 hz) (by rw [hempty]; exact Set.finite_empty)

section Family

variable {S : Type} [LinearOrder S]

/-- `[X]²`, as a set of pairs `x < y`. -/
def sq (X : Set S) : Set {p : S × S // p.1 < p.2} := {p | p.1.1 ∈ X ∧ p.1.2 ∈ X}

lemma sq_inter (X Y : Set S) : sq X ∩ sq Y = sq (X ∩ Y) := by
  ext p
  simp only [sq, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

lemma mk_sq_ne_two (Z : Set S) : #(sq Z) ≠ 2 := by
  intro h
  obtain ⟨x, y, hxy, hu⟩ := mk_eq_two_iff.1 h
  have m : ∀ p : sq Z, p = x ∨ p = y := fun p => by
    have : p ∈ (Set.univ : Set (sq Z)) := Set.mem_univ _
    rw [← hu] at this
    simpa using this
  by_cases h3 : ∃ a ∈ Z, ∃ b ∈ Z, ∃ d ∈ Z, a < b ∧ b < d
  · obtain ⟨a, ha, b, hb, d, hd, hab, hbd⟩ := h3
    let p1 : sq Z := ⟨⟨(a, b), hab⟩, ha, hb⟩
    let p2 : sq Z := ⟨⟨(a, d), hab.trans hbd⟩, ha, hd⟩
    let p3 : sq Z := ⟨⟨(b, d), hbd⟩, hb, hd⟩
    have n12 : p1 ≠ p2 := fun e => hbd.ne (congrArg (fun p : sq Z => p.1.1.2) e)
    have n13 : p1 ≠ p3 := fun e => hab.ne (congrArg (fun p : sq Z => p.1.1.1) e)
    have n23 : p2 ≠ p3 := fun e => hab.ne (congrArg (fun p : sq Z => p.1.1.1) e)
    rcases m p1 with h1 | h1 <;> rcases m p2 with h2 | h2 <;> rcases m p3 with h3 | h3 <;>
      first
        | exact n12 (h1.trans h2.symm)
        | exact n13 (h1.trans h3.symm)
        | exact n23 (h2.trans h3.symm)
  · apply hxy
    obtain ⟨⟨⟨a, b⟩, hab⟩, ha, hb⟩ := x
    obtain ⟨⟨⟨a', b'⟩, hab'⟩, ha', hb'⟩ := y
    have e1 : a = a' := by
      rcases lt_trichotomy a a' with h | h | h
      · exact absurd ⟨a, ha, a', ha', b', hb', h, hab'⟩ h3
      · exact h
      · exact absurd ⟨a', ha', a, ha, b, hb, h, hab⟩ h3
    subst e1
    have e2 : b = b' := by
      rcases lt_trichotomy b b' with h | h | h
      · exact absurd ⟨a, ha, b, hb, b', hb', hab, h⟩ h3
      · exact h
      · exact absurd ⟨a, ha, b', hb', b, hb, hab', h⟩ h3
    subst e2
    rfl

lemma mk_sq (X : Set S) (hX : #X = ℵ₀) : #(sq X) = ℵ₀ := by
  have hXc : X.Countable := by
    rw [← Set.countable_coe_iff, ← mk_le_aleph0_iff, hX]
  apply le_antisymm
  · rw [mk_le_aleph0_iff, Set.countable_coe_iff]
    have h2 : (X ×ˢ X).Countable := hXc.prod hXc
    have h3 : (Subtype.val ⁻¹' (X ×ˢ X) : Set {p : S × S // p.1 < p.2}).Countable :=
      h2.preimage Subtype.val_injective
    exact h3.mono (fun p hp => show p.1 ∈ X ×ˢ X from ⟨hp.1, hp.2⟩)
  · have hXinf : X.Infinite := by
      rw [← Set.infinite_coe_iff, Cardinal.infinite_iff, hX]
    obtain ⟨x0, hx0⟩ := hXinf.nonempty
    have hsub : X \ {x0} ⊆
        (fun p : {p : S × S // p.1 < p.2} => if p.1.1 = x0 then p.1.2 else p.1.1) '' sq X := by
      rintro y ⟨hy, hyx0⟩
      have hne : y ≠ x0 := hyx0
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨⟨(y, x0), h⟩, show y ∈ X ∧ x0 ∈ X from ⟨hy, hx0⟩, ?_⟩
        simp [hne]
      · refine ⟨⟨(x0, y), h⟩, show x0 ∈ X ∧ y ∈ X from ⟨hx0, hy⟩, ?_⟩
        simp
    have hinf : ℵ₀ ≤ #(X \ {x0} : Set S) := by
      rw [← Cardinal.infinite_iff, Set.infinite_coe_iff]
      exact hXinf.sdiff (Set.finite_singleton x0)
    exact hinf.trans ((mk_le_mk_of_subset hsub).trans mk_image_le)

end Family

theorem erdos_603' :
    ∀ C : Cardinal.{0}, ∃ (V : Type) (F : Set (Set V)),
    (∀ A ∈ F, Cardinal.mk A = ℵ₀) ∧
    F.Pairwise (fun (A B : Set V) ↦ Cardinal.mk ↥(A ∩ B) ≠ 2) ∧
    ⋃₀ F = Set.univ ∧
    ∀ c : V → C.out, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, c x = c y := by
  intro C
  obtain ⟨S, _, hSinf, hS⟩ := erdosRado C.out
  refine ⟨{p : S × S // p.1 < p.2}, {A | ∃ X : Set S, #X = ℵ₀ ∧ A = sq X}, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨X, hX, rfl⟩
    exact mk_sq X hX
  · rintro A ⟨X, -, rfl⟩ B ⟨Y, -, rfl⟩ -
    rw [sq_inter]
    exact mk_sq_ne_two _
  · ext p
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨X0, -, hX0⟩ := le_mk_iff_exists_subset.1
      (show ℵ₀ ≤ #(Set.univ : Set S) by rw [mk_univ]; exact Cardinal.infinite_iff.1 hSinf)
    let X : Set S := X0 ∪ {p.1.1, p.1.2}
    have hX : #X = ℵ₀ := by
      apply le_antisymm
      · rw [mk_le_aleph0_iff, Set.countable_coe_iff]
        have hX0c : X0.Countable := by
          rw [← Set.countable_coe_iff, ← mk_le_aleph0_iff, hX0]
        exact hX0c.union ((Set.finite_singleton _).insert _).countable
      · rw [← hX0]
        exact mk_le_mk_of_subset Set.subset_union_left
    exact ⟨sq X, ⟨X, hX, rfl⟩,
      show p.1.1 ∈ X ∧ p.1.2 ∈ X from ⟨Or.inr (Set.mem_insert _ _), Or.inr (by simp)⟩⟩
  · intro c
    obtain ⟨a, b, hab⟩ := exists_pair_ne S
    let v0 : {p : S × S // p.1 < p.2} :=
      if h : a < b then ⟨(a, b), h⟩ else ⟨(b, a), lt_of_le_of_ne (not_lt.1 h) hab.symm⟩
    let col : S → S → C.out := fun x y => if h : x < y then c ⟨(x, y), h⟩ else c v0
    obtain ⟨X, hX, γ, hγ⟩ := hS col
    refine ⟨sq X, ⟨X, hX, rfl⟩, ?_⟩
    have key : ∀ p ∈ sq X, c p = γ := by
      rintro ⟨⟨x, y⟩, hxy⟩ ⟨hx, hy⟩
      have := hγ x hx y hy hxy
      simpa [col, hxy] using this
    intro p hp q hq
    rw [key p hp, key q hq]

end Erdos603Proof
