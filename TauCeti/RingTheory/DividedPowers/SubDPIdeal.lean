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
ordinary powers of a divided power ideal, a span-induction criterion for divided powers in
multiplicative ideal families, and divided power morphisms into a sub-dp-ideal.

## Main results

* `DividedPowers.isSubDPIdeal_pow`: every positive power `I ^ e` (`e ≠ 0`) of a divided power
  ideal `(I, hI)` is a sub-dp-ideal of `(I, hI)`.
* `DividedPowers.dpow_mem_of_mem_span_of_mul_le`: if `A : ℕ → Ideal R` satisfies `A 0 = ⊤` and
  `A i * A j ≤ A (i + j)`, and `hI.dpow k s ∈ A k` on a generating set `S ⊆ I`, then
  `hI.dpow k x ∈ A k` for all `x ∈ Ideal.span S`.
* `DividedPowers.IsSubDPIdeal.isDPMorphism_dividedPowers_iff`: a ring map with image in a
  sub-dp-ideal `J` of `(I, hI)` is a divided power morphism into `J` exactly when it is one into
  `I`.
-/

public section

namespace DividedPowers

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

/-- Let `J` be a sub-dp-ideal of `(I, hI)`. A ring map `f` sending `K` into `J` is a divided power
morphism into `J`, with the divided powers restricted from `hI`, if and only if it is one into
`(I, hI)`. -/
theorem IsSubDPIdeal.isDPMorphism_dividedPowers_iff {A B : Type*} [CommSemiring A]
    [CommSemiring B] {I J : Ideal B} (hI : DividedPowers I) (hJ : hI.IsSubDPIdeal J)
    [∀ x, Decidable (x ∈ J)] {K : Ideal A} {hK : DividedPowers K} {f : A →+* B}
    (hKJ : K.map f ≤ J) :
    IsDPMorphism hK (hJ.dividedPowers hI) f ↔ IsDPMorphism hK hI f := by
  refine ⟨fun hf ↦ by simpa using (IsSubDPIdeal.isDPMorphism hI hJ).comp hI hf,
    fun hf ↦ ⟨hKJ, fun a ha ↦ ?_⟩⟩
  rw [IsSubDPIdeal.dpow_eq_of_mem hI hJ (hKJ (Ideal.mem_map_of_mem f ha)), hf.dpow_comp a ha]

end DividedPowers
