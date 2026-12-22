/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.BlockGauge
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Formal horizontal matrices between integral-slope blocks

The equation for a horizontal map is `blockDiffOp q m n A B X = 0`. At distinct slopes,
invertibility of the block of larger slope forces the solution to vanish. At equal slopes,
if the dilation has infinite order and either block is invertible, a solution has finite
Laurent support. Indeed, for invertible `B`, every occupied degree `k` makes `q ^ k` an
eigenvalue of the endomorphism `Y ↦ A Y B⁻¹` on rectangular matrices. Transposition and
inverse dilation give the other case.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§2.2.2–2.3.
-/

public section

open Matrix
open scoped LaurentSeries

namespace TauCeti.LaurentSeries
variable {K α β : Type*} [Field K] [Fintype α] [Fintype β]

variable {K : Type*} [CommRing K] in
/-- Transposing the rescaled unknown exchanges the blocks and inverts the dilation.
The operator value changes by negative transpose. -/
theorem blockDiffOp_transpose_rescale (q : Kˣ) (m n : ℤ)
    (A : Matrix α α K) (B : Matrix β β K) (X : Matrix α β K⸨X⸩) :
    blockDiffOp q⁻¹ n m Bᵀ Aᵀ (X.map (rescale q))ᵀ = -(blockDiffOp q m n A B X)ᵀ := by
  have he : (X.map (rescale q)).map (rescale q⁻¹) = X := by
    ext i j : 1
    rw [Matrix.map_apply, Matrix.map_apply, map_inv]
    exact (rescale q).symm_apply_apply _
  rw [blockDiffOp_apply, blockDiffOp_apply, transpose_map, he,
    transpose_sub, transpose_mul, transpose_mul, transpose_smul, transpose_smul,
    transpose_map, transpose_map, neg_sub]

/-- For `n < m`, invertibility of the target block suffices for formal bijectivity. -/
theorem blockDiffOp_bijective_of_gt [DecidableEq α] (q : Kˣ) {m n : ℤ} (hmn : n < m)
    (A : Matrix α α K) (B : Matrix β β K) (hA : IsUnit A) :
    Function.Bijective (blockDiffOp q m n A B) := by
  have ht := blockDiffOp_bijective q⁻¹ hmn Bᵀ ((isUnit_transpose A).mpr hA).unit
  have hd : Function.Bijective (fun X : Matrix α β K⸨X⸩ ↦ (X.map (rescale q))ᵀ) :=
    ((Matrix.transposeAddEquiv α β K⸨X⸩).bijective).comp ((rescale q).toEquiv.mapMatrix.bijective)
  have he : Function.Bijective (fun X : Matrix α β K⸨X⸩ ↦ -Xᵀ) :=
    (Equiv.neg _).bijective.comp (Matrix.transposeAddEquiv α β K⸨X⸩).bijective
  rw [← Function.Bijective.of_comp_iff' he]
  convert ht.comp hd using 1
  funext X
  exact (blockDiffOp_transpose_rescale q m n A B X).symm

variable {K : Type*} [CommRing K] in
/-- At equal slopes horizontality is equivalent to an intertwining relation in each degree. -/
theorem blockDiffOp_self_eq_zero_iff (q : Kˣ) (m : ℤ) (A : Matrix α α K)
    (B : Matrix β β K) (X : Matrix α β K⸨X⸩) :
    blockDiffOp q m m A B X = 0 ↔
      ∀ k : ℤ, (↑(q ^ k) : K) • ((X.map fun f ↦ f.coeff k) * B) =
        A * (X.map fun f ↦ f.coeff k) := by
  constructor
  · intro h k
    ext i j
    have hh := coeff_blockDiffOp_apply q m m A B X i j (k - m)
    rw [h, Matrix.zero_apply, HahnSeries.coeff_zero, sub_add_cancel] at hh
    exact sub_eq_zero.mp hh.symm
  · intro h
    ext i j k
    rw [coeff_blockDiffOp_apply, Matrix.zero_apply, HahnSeries.coeff_zero]
    exact sub_eq_zero.mpr (congrArg (fun M ↦ M i j) (h (k + m)))

variable {K : Type*} [CommRing K] [IsDomain K] in
/-- Over a domain, an invertible source block and an infinite-order dilation force finite
Laurent support for an equal-slope horizontal map. -/
theorem finite_support_of_blockDiffOp_self_eq_zero [DecidableEq β] {q : Kˣ}
    (hq : ¬ IsOfFinOrder q) {m : ℤ} {A : Matrix α α K} {B : Matrix β β K} (hB : IsUnit B)
    {X : Matrix α β K⸨X⸩} (h : blockDiffOp q m m A B X = 0) :
    (Function.support (fun k : ℤ ↦ X.map fun f ↦ f.coeff k)).Finite := by
  let T : Module.End K (Matrix α β K) := (mulRightLinearMap α K (↑hB.unit⁻¹ : Matrix β β K)).comp
    (mulLeftLinearMap β K A)
  have hinj : Function.Injective (fun k : ℤ ↦ (↑(q ^ k) : K)) :=
    Units.val_injective.comp (injective_zpow_iff_not_isOfFinOrder.mpr hq)
  refine (T.finite_hasEigenvalue.preimage hinj.injOn).subset ?_
  intro k hk
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, show (X.map fun f ↦ f.coeff k) ≠ 0 from hk⟩
  change A * (X.map fun f ↦ f.coeff k) * (↑hB.unit⁻¹ : Matrix β β K) = _
  rw [← (blockDiffOp_self_eq_zero_iff q m A B X).mp h k, Matrix.smul_mul, Matrix.mul_assoc,
    show B * (↑hB.unit⁻¹ : Matrix β β K) = 1 from hB.unit.val_inv, Matrix.mul_one]

/-- A formal horizontal matrix has finite Laurent support when the larger-slope block is
invertible, or at equal slopes when either block is invertible and the dilation has infinite
order. -/
theorem finite_support_of_blockDiffOp_eq_zero [DecidableEq α] [DecidableEq β] {q : Kˣ}
    {m n : ℤ} {A : Matrix α α K} {B : Matrix β β K}
    (hA : n < m → IsUnit A) (hB : m < n → IsUnit B)
    (he : m = n → ¬ IsOfFinOrder q ∧ (IsUnit A ∨ IsUnit B))
    {X : Matrix α β K⸨X⸩} (h : blockDiffOp q m n A B X = 0) :
    (Function.support (fun k : ℤ ↦ X.map fun f ↦ f.coeff k)).Finite := by
  by_cases hx : X = 0
  · subst X
    simp [Function.support]
  rcases lt_trichotomy m n with hl|rfl|hl
  · exact (hx ((blockDiffOp_bijective q hl A (hB hl).unit).injective
      (h.trans (map_zero _).symm))).elim
  · obtain ⟨hq, ha|hb⟩ := he rfl
    · have h' := blockDiffOp_transpose_rescale q m m A B X
      rw [h, transpose_zero, neg_zero] at h'
      refine (finite_support_of_blockDiffOp_self_eq_zero (mt isOfFinOrder_inv_iff.mp hq)
        ((isUnit_transpose _).mpr ha) h').subset ?_
      intro k hk hk'
      apply hk
      ext i j
      have hh := congrArg (fun M ↦ M j i) hk'
      simp only [Matrix.map_apply, transpose_apply, coeff_rescale, Matrix.zero_apply] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Units.ne_zero _)
    · exact finite_support_of_blockDiffOp_self_eq_zero hq hb h
  · exact (hx ((blockDiffOp_bijective_of_gt q hl A B (hA hl)).injective
      (h.trans (map_zero _).symm))).elim

end TauCeti.LaurentSeries
