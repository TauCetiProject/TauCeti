/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.StableRange
public import TauCeti.RingTheory.TwoSidedIdeal.Double

/-!
# Stable range of the double of a ring along an ideal

Let `I` be a two-sided ideal of a ring `R`. The double `TwoSidedIdeal.double I` is the ring of pairs
of elements of `R` that agree modulo `I`. This file shows that it has the same Bass stable range as
`R`, with no condition on `R` or `I`. Through the double, statements about `R` in the stable range
give relative statements about the pair `(R, I)`, such as the relative commutator formula
`TauCeti.commutator_top_congruenceSubgroupGL`.

A row over the double is unimodular exactly when its two coordinate rows are unimodular over `R`. To
shorten such a row, first shorten the first coordinates and use the same coefficients for both
coordinates. The error that this leaves in the second coordinate is a multiple of an element `e` of
the double whose first coordinate is zero, so it can be absorbed by a second shortening that does
not change the first coordinates.

## Main results

* `TauCeti.isUnimodular_double_iff`: a vector over the double is unimodular exactly when both of its
  coordinate vectors are.
* `TauCeti.hasStableRangeLE_double_iff`: the double has stable range at most `s` exactly when `R`
  has.

## References

* H. Bass, *K-theory and stable algebra*, Publ. Math. IHÉS 22 (1964), 5–60, for the relative stable
  range conditions.
-/

public section

namespace TauCeti

/-- A vector over the double of `R` along `I` is unimodular exactly when the two vectors of its
coordinates are unimodular over `R`. -/
theorem isUnimodular_double_iff {R ι : Type*} [Ring R] [Finite ι] {I : TwoSidedIdeal R}
    {a : ι → I.double} :
    Module.IsUnimodular I.double a ↔ Module.IsUnimodular R (fun i ↦ I.doubleFst (a i)) ∧
      Module.IsUnimodular R (fun i ↦ I.doubleSnd (a i)) := by
  have := Fintype.ofFinite ι
  refine ⟨fun h ↦ ⟨h.ringHom_comp I.doubleFst, h.ringHom_comp I.doubleSnd⟩, fun ⟨hp, hq⟩ ↦ ?_⟩
  obtain ⟨p, hp⟩ := TauCeti.Module.isUnimodular_pi_iff.1 hp
  obtain ⟨q, hq⟩ := TauCeti.Module.isUnimodular_pi_iff.1 hq
  have h₁ : I.doubleFst (∑ i, a i * I.doubleDiag (p i)) = 1 := by simpa using hp
  have h₂ : I.doubleSnd (∑ i, a i * I.doubleDiag (q i)) = 1 := by simpa using hq
  -- correct the lift of the inverse `p` of the first row by a multiple of the inverse `q`
  refine TauCeti.Module.isUnimodular_pi_iff.2 ⟨fun i ↦ I.doubleDiag (p i) +
    I.doubleDiag (q i) * (1 - ∑ j, a j * I.doubleDiag (p j)), ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  refine I.doubleFst_prod_doubleSnd_injective ?_
  rw [map_one, RingHom.prod_apply, Prod.mk_eq_one]
  constructor
  · simp only [map_add, map_mul, map_sub, map_one, h₁, sub_self, mul_zero, add_zero]
  · simp only [map_add, map_mul, map_sub, map_one, h₂, one_mul, add_sub_cancel]

/-- **Stable range of the double.** The double of `R` along a two-sided ideal `I`, the ring of pairs
of elements of `R` that agree modulo `I`, has stable range at most `s` exactly when `R` has. -/
@[simp]
theorem hasStableRangeLE_double_iff {R : Type*} [Ring R] {I : TwoSidedIdeal R} {s : ℕ} :
    HasStableRangeLE I.double s ↔ HasStableRangeLE R s := by
  refine ⟨fun h ↦ h.of_surjective I.doubleFst_surjective,
    fun hR ↦ (hasStableRangeLE_def _ _).2 fun a ha ↦ ?_⟩
  obtain ⟨b, hb⟩ := TauCeti.Module.isUnimodular_pi_iff.1 ha
  rw [Fin.sum_univ_castSucc] at hb
  -- shorten the first coordinates with coefficients `c`, and lift the shortened row to `x`
  obtain ⟨c, hc⟩ := (hasStableRangeLE_def _ _).1 hR _ (isUnimodular_double_iff.1 ha).1
  obtain ⟨p, hp⟩ := TauCeti.Module.isUnimodular_pi_iff.1 hc
  let x i := a (Fin.castSucc i) + a (Fin.last s) * I.doubleDiag (c i)
  let e := 1 - ∑ i, x i * I.doubleDiag (p i)
  have hf (r : R) : I.doubleFst (I.doubleDiag r) = r := by simp
  have he : I.doubleFst e = 0 := by
    simp only [e, x, map_sub, map_one, map_sum, map_mul, map_add, hf, hp, sub_self]
  let y := b (Fin.last s) - ∑ i, I.doubleDiag (c i) * b (Fin.castSucc i)
  have hy : ∑ i, x i * b (Fin.castSucc i) + a (Fin.last s) * y = 1 := by
    rw [← hb]
    simp only [x, y, add_mul, mul_assoc, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
    abel
  -- the row `(x, aₛ y e)` is unimodular, and its last entry is zero in the first coordinate
  have hx : ∑ i, x i * (b (Fin.castSucc i) * e + I.doubleDiag (p i)) +
      a (Fin.last s) * y * e = 1 := by
    have h := congrArg (· * e + ∑ i, x i * I.doubleDiag (p i)) hy
    simp only [add_mul, one_mul, Finset.sum_mul, sub_add_cancel, e] at h
    rw [← h]
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, e]
    abel
  -- so shortening its second coordinates does not change the first ones
  obtain ⟨d, hd⟩ := (hasStableRangeLE_def _ _).1 hR
    (Fin.snoc (α := fun _ ↦ R) (fun i ↦ I.doubleSnd (x i)) (I.doubleSnd (a (Fin.last s) * y * e)))
    (TauCeti.Module.isUnimodular_pi_iff.2 ⟨Fin.snoc (α := fun _ ↦ R)
      (fun i ↦ I.doubleSnd (b (Fin.castSucc i) * e + I.doubleDiag (p i))) 1,
      by simpa [-TwoSidedIdeal.doubleSnd_apply, Fin.sum_univ_castSucc] using
        congrArg I.doubleSnd hx⟩)
  refine ⟨fun i ↦ I.doubleDiag (c i) + y * e * I.doubleDiag (d i),
    isUnimodular_double_iff.2 ⟨?_, ?_⟩⟩
  · simpa only [map_add, map_mul, hf, he, mul_zero, zero_mul, add_zero] using hc
  · simpa [x, mul_add, mul_assoc, add_assoc] using hd

end TauCeti
