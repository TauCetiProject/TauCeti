/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.SubDPIdeal

/-!
# Sub-dp-ideals

This file supplements `Mathlib.RingTheory.DividedPowers.SubDPIdeal` with stability of positive
ordinary powers of a divided power ideal and a span-induction criterion for divided powers in
multiplicative ideal families. It also shows how to factor divided power morphisms through
sub-dp-ideals, and when a set generates `I` as a divided power ideal.

## Main results

* `DividedPowers.IsDPMorphism.codRestrict`: a divided power morphism factors through any
  sub-dp-ideal of the target containing the image of the source ideal.
* `DividedPowers.isSubDPIdeal_pow`: every positive power `I ^ e` (`e ≠ 0`) of a divided power
  ideal `(I, hI)` is a sub-dp-ideal of `(I, hI)`.
* `DividedPowers.dpow_mem_of_mem_span_of_mul_le`: if `A : ℕ → Ideal R` satisfies `A 0 = ⊤` and
  `A i * A j ≤ A (i + j)`, and `hI.dpow k s ∈ A k` on a generating set `S ⊆ I`, then
  `hI.dpow k x ∈ A k` for all `x ∈ Ideal.span S`.
* `DividedPowers.SubDPIdeal.span_eq_top_iff`: a set `S ⊆ I` generates `I` as a divided power ideal
  if and only if the positive divided powers of its elements generate `I` as an ideal.
-/

public section

namespace DividedPowers

/-- A divided power morphism factors through the restriction of the target powers to
any sub-PD ideal containing the image of the source ideal. -/
theorem IsDPMorphism.codRestrict {A B : Type*} [CommSemiring A] [CommSemiring B]
    {I : Ideal A} {J K : Ideal B} {γ : DividedPowers I} {ε : DividedPowers K} {f : A →+* B}
    (hf : IsDPMorphism γ ε f) (hJ : ε.IsSubDPIdeal J) [∀ x, Decidable (x ∈ J)]
    (hle : I.map f ≤ J) : IsDPMorphism γ (hJ.dividedPowers ε) f := by
  refine ⟨hle, fun a ha ↦ ?_⟩
  rw [IsSubDPIdeal.dpow_eq_of_mem ε hJ (hle (Ideal.mem_map_of_mem f ha)), hf.dpow_comp a ha]

/-- Every positive power `I ^ e` (`e ≠ 0`) of a divided power ideal `(I, hI)` is a sub-dp-ideal
of `(I, hI)`. -/
theorem isSubDPIdeal_pow {A : Type*} [CommSemiring A] {I : Ideal A} (hI : DividedPowers I)
    {e : ℕ} (he : e ≠ 0) : hI.IsSubDPIdeal (I ^ e) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  simpa [SubDPIdeal.prod, smul_eq_mul, ← pow_succ'] using
    (SubDPIdeal.prod (hI := hI) (I ^ k)).toIsSubDPIdeal

/-- Every positive ordinary power of a sub-divided-power ideal is again a
sub-divided-power ideal of the original structure. -/
theorem IsSubDPIdeal.pow {A : Type*} [CommSemiring A] {I J : Ideal A}
    {hI : DividedPowers I} (hJ : hI.IsSubDPIdeal J) {e : ℕ} (he : e ≠ 0) :
    hI.IsSubDPIdeal (J ^ e) := by
  classical
  have h := (hJ.dividedPowers hI).isSubDPIdeal_pow he
  refine ⟨(Ideal.pow_le_self he).trans hJ.isSubideal, fun n hn x hx ↦ ?_⟩
  have hxJ : x ∈ J := Ideal.pow_le_self he hx
  simpa only [IsSubDPIdeal.dpow_eq_of_mem hI hJ hxJ] using h.dpow_mem n hn hx

/-- Divided powers preserve congruences modulo every power of a sub-divided-power ideal,
including the zeroth power. -/
theorem IsSubDPIdeal.dpow_sub_mem_pow {A : Type*} [CommRing A] {I J : Ideal A}
    {hI : DividedPowers I} (hJ : hI.IsSubDPIdeal J) {x y : A} (hx : x ∈ I) (hy : y ∈ I)
    {e : ℕ} (hxy : x - y ∈ J ^ e) (n : ℕ) : hI.dpow n x - hI.dpow n y ∈ J ^ e := by
  by_cases he : e = 0
  · simp [he]
  · have h := hJ.pow he
    have h' : hI.IsSubDPIdeal (J ^ e ⊓ I) := by
      rwa [inf_of_le_left h.isSubideal]
    exact (isSubDPIdeal_inf_iff hI).mp h' hx hy hxy

/-- If `A : ℕ → Ideal R` satisfies `A 0 = ⊤` and `A i * A j ≤ A (i + j)`, and
`hI.dpow k s ∈ A k` for all `k` and all generators `s ∈ S ⊆ I`, then `hI.dpow k x ∈ A k`
for all `x ∈ Ideal.span S`. -/
theorem dpow_mem_of_mem_span_of_mul_le {R : Type*} [CommSemiring R] {I : Ideal R}
    (hI : DividedPowers I) {A : ℕ → Ideal R} (hA0 : A 0 = ⊤)
    (hAmul : ∀ i j, A i * A j ≤ A (i + j)) {S : Set R} (hSI : S ⊆ (I : Set R))
    (hgen : ∀ s ∈ S, ∀ k : ℕ, hI.dpow k s ∈ A k) {x : R} (hx : x ∈ Ideal.span S) (k : ℕ) :
    hI.dpow k x ∈ A k := by
  have hspanI : Ideal.span S ≤ I := Ideal.span_le.mpr hSI
  revert k
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · exact fun s hs k ↦ hgen s hs k
  · intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hI.dpow_zero I.zero_mem, hA0]
      exact Submodule.mem_top
    · rw [hI.dpow_eval_zero hk]
      exact Ideal.zero_mem _
  · intro a b ha hb iha ihb k
    rw [hI.dpow_add (hspanI ha) (hspanI hb)]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp]
    exact hAmul p.1 p.2 (Ideal.mul_mem_mul (iha p.1) (ihb p.2))
  · intro c a ha iha k
    rw [smul_eq_mul, hI.dpow_mul (hspanI ha)]
    exact (A k).mul_mem_left (c ^ k) (iha k)

namespace SubDPIdeal

variable {A : Type*} [CommSemiring A] {I : Ideal A} {hI : DividedPowers I} {S : Set A}

/-- A set `S ⊆ I` generates `I` as a divided power ideal if and only if the elements `hI.dpow n x`
with `n ≠ 0` and `x ∈ S` generate `I` as an ideal. -/
theorem span_eq_top_iff (hS : S ⊆ I) :
    SubDPIdeal.span hI S = ⊤ ↔
      I = Ideal.span {y | ∃ (n : ℕ) (_ : n ≠ 0) (x : A) (_ : x ∈ S), y = hI.dpow n x} := by
  rw [SubDPIdeal.ext_iff, span_carrier_eq_dpow_span hI hS]
  -- The carrier of `⊤` is `I` by definition; Mathlib has no lemma for this.
  exact eq_comm

/-- A set that generates `I` as an ideal also generates it as a divided power ideal. -/
theorem span_eq_top_of_eq_span (hS : I = Ideal.span S) : SubDPIdeal.span hI S = ⊤ := by
  have hSI : S ⊆ I := hS ▸ Ideal.subset_span
  refine (span_eq_top_iff hSI).2 (le_antisymm ?_ (hI.dpow_span_isSubideal hSI))
  conv_lhs => rw [hS]
  exact Ideal.span_mono fun s hs ↦ ⟨1, one_ne_zero, s, hs, (hI.dpow_one (hSI hs)).symm⟩

end SubDPIdeal

end DividedPowers
