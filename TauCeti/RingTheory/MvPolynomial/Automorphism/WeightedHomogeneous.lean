/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Automorphism.Basic
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.MvPolynomial.Dominant
import TauCeti.RingTheory.MvPolynomial.Triangular

/-!
# Weighted homogeneous changes of polynomial generators

For a square family of weighted homogeneous polynomials, a nonzero Jacobian determinant
at the origin matches the degrees of the polynomials with the weights of the variables
up to permutation. This compares the degrees of two systems of homogeneous generators
when one is expressed in terms of the other.

For positive natural weights, substitution is an automorphism exactly when the Jacobian
matrix at the origin is invertible. The weights of the outputs need not be prescribed
in the same order as those of the inputs. Taking the appropriate weight component after
undoing the linear part gives a triangular family in the generated algebra, to which
`MvPolynomial.isTriangular_of_isWeightedHomogeneous_sub_mem_sq` applies.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ ι : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- If the linear part of a weighted homogeneous polynomial family has nonzero determinant,
its output degrees match the variable weights up to permutation. -/
theorem exists_perm_degree_eq_of_det_jacobiMatrixAt_zero_ne_zero
    {M : Type*} [AddCommMonoid M] {w d : σ → M} {p : σ → MvPolynomial σ R}
    (hp : ∀ i, (p i).IsWeightedHomogeneous w (d i))
    (h : (jacobiMatrixAt p 0).det ≠ 0) :
    ∃ e : Equiv.Perm σ, ∀ j, d (e j) = w j := by
  rw [jacobiMatrixAt_zero] at h
  obtain ⟨e, he⟩ := Matrix.exists_perm_forall_ne_zero_of_det_ne_zero h
  refine ⟨e, fun j ↦ ?_⟩
  have hj : (p (e j)).coeff (Finsupp.single j 1) ≠ 0 := he j
  simpa [Finsupp.weight_single] using (hp (e j) hj).symm

omit [Fintype σ] in
/-- Weighted homogeneous polynomials in variables of positive weight generate the polynomial
algebra if their linear coefficient matrix has a left inverse. -/
theorem surjective_aeval_of_isWeightedHomogeneous_of_mul_jacobiMatrixAt_zero_eq_one
    [Fintype ι] {w : σ → ℕ} {d : ι → ℕ} {p : ι → MvPolynomial σ R}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, (p i).IsWeightedHomogeneous w (d i))
    {B : Matrix σ ι R} (hB : B * jacobiMatrixAt p 0 = 1) :
    Function.Surjective (aeval (R := R) p) := by
  let q (i : σ) := weightedHomogeneousComponent w (w i) (∑ j, B i j • p j)
  -- Each row of B gives linear part X i. Projecting to its weight removes any constant
  -- term and keeps this linear part, so the remaining variables have smaller weight.
  have hq : IsTriangular (fun j i ↦ w j < w i) q := by
    apply isTriangular_of_isWeightedHomogeneous_sub_mem_sq hw
    intro i
    refine ⟨1, ?_⟩
    simp only [Units.val_one, map_one, one_mul]
    refine ⟨(weightedHomogeneousComponent_isWeightedHomogeneous _ _).sub
      (isWeightedHomogeneous_X R w i), ?_⟩
    rw [mem_pow_idealOfVars_iff']
    intro a ha
    unfold q
    rw [AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero, coeff_weightedHomogeneousComponent]
    rcases (by omega : a.degree = 0 ∨ a.degree = 1) with h | h
    · rw [(Finsupp.degree_eq_zero_iff a).mp h]
      simp [(hw i).ne]
    · have ha' : a ∈ Set.range (fun k : σ ↦ Finsupp.single k 1) := Finsupp.range_single_one ▸ h
      obtain ⟨k, rfl⟩ := ha'
      have hik := congr($hB i k)
      rw [jacobiMatrixAt_zero] at hik
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at hik
      simp only [Finsupp.weight_single, coeff_sum, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul, hik, coeff_X, Finsupp.single_left_inj one_ne_zero]
      by_cases hi : i = k
      · simp [hi]
      · simp [hi, Ne.symm hi]
  rw [← AlgHom.range_eq_top, eq_top_iff, ← hq.adjoin_range_eq_top (measure w).wf]
  refine Algebra.adjoin_le fun x hx ↦ ?_
  obtain ⟨i, rfl⟩ := hx
  -- Taking weight components commutes with this substitution.
  rw [SetLike.mem_coe, AlgHom.mem_range]
  refine ⟨weightedHomogeneousComponent d (w i) (∑ j, B i j • X j), ?_⟩
  rw [← weightedHomogeneousComponent_aeval hp]
  simp [q]

/-- **Weighted homogeneous inverse function theorem.** Over any commutative ring, a square
weighted homogeneous substitution with positive variable weights is bijective exactly when
its linear part is invertible. -/
theorem bijective_aeval_iff_isUnit_jacobiMatrixAt_zero_of_isWeightedHomogeneous
    {w d : σ → ℕ} {p : σ → MvPolynomial σ R}
    (hw : ∀ i, 0 < w i) (hp : ∀ i, (p i).IsWeightedHomogeneous w (d i)) :
    Function.Bijective (aeval (R := R) p) ↔ IsUnit (jacobiMatrixAt p 0) := by
  constructor
  · intro h
    simpa [AlgEquiv.ofBijective_apply] using
      (AlgEquiv.ofBijective (aeval p) h).isUnit_jacobiMatrixAt 0
  · intro h
    refine ⟨algebraicIndependent_iff_injective_aeval.mp
      (algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt
        (Matrix.mulVec_surjective_iff_isUnit.mpr h)), ?_⟩
    exact surjective_aeval_of_isWeightedHomogeneous_of_mul_jacobiMatrixAt_zero_eq_one hw hp
      (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h))

end TauCeti
