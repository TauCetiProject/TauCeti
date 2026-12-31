/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CommonDeterminant
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Splittings of the coefficients as isomorphisms of topological groups

Let `A` be a topological `K`-algebra with a continuous splitting `e : A ≃A[K] (ι → K)` as a product
of copies of `K`, such as `F ⊗_ℚ ℝ ≃ ℝ^d` for a totally real number field `F` of degree `d`. Then
`GL n A ≃ₜ* (ι → GL n K)` (`Matrix.GeneralLinearGroup.piContinuousMulEquiv`, in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic`), and, when `ι` is nonempty and `K` is a
topological ring, the pullback of `det : GL n A → Aˣ` along the scalar units `Kˣ → Aˣ`, that is the
pairs `(g, t)` with `det g = t`, is isomorphic as a topological group to the subgroup of tuples in
`ι → GL n K` with a common determinant
(`Matrix.GeneralLinearGroup.detScalarContinuousMulEquivCommonDeterminant`).

This is `Matrix.GeneralLinearGroup.detScalarMulEquivCommonDeterminant` as an isomorphism of
topological groups. For a totally real number field `F` and `A = F ⊗_ℚ ℝ`, the groups `GL₂(A)` and
its determinant pullback are the real points of the Hilbert groups `Res_{F/ℚ} GL₂` and
`Res_{F/ℚ} GL₂ ×_{Res_{F/ℚ} 𝔾ₘ} 𝔾ₘ`; so these identify them, as topological groups, with
`∏_i GL₂(ℝ)` and with its subgroup of tuples with a common determinant.

## References

* J. S. Milne, *Introduction to Shimura varieties*, Example 5.24.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {K A ι n : Type*} [CommRing K] [TopologicalSpace K] [CommRing A] [TopologicalSpace A]
  [Algebra K A] [Fintype n] [DecidableEq n]

variable [IsTopologicalRing K] [Nonempty ι]

/-- **The common-determinant comparison as an isomorphism of topological groups.** Given a
continuous splitting `e : A ≃A[K] (ι → K)` with `ι` nonempty, the pairs `(g, t) ∈ GL n A × Kˣ` with
`det g = t` form a topological group isomorphic to the subgroup of tuples in `ι → GL n K` with a
common determinant; the isomorphism is `detScalarMulEquivCommonDeterminant`. -/
noncomputable def detScalarContinuousMulEquivCommonDeterminant (e : A ≃A[K] (ι → K)) :
    (det.comp (MonoidHom.fst (GL n A) Kˣ)).eqLocus
      ((Units.map (algebraMap K A)).comp (MonoidHom.snd (GL n A) Kˣ)) ≃ₜ*
      commonDeterminantSubgroup ι (R := K) (n := n) where
  toMulEquiv := detScalarMulEquivCommonDeterminant (e : A ≃ₐ[K] (ι → K))
  continuous_toFun := by
    refine continuous_induced_rng.2 (continuous_pi fun i ↦ ?_)
    simp only [Function.comp_def, MulEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
      MulEquiv.coe_toEquiv, detScalarMulEquivCommonDeterminant_apply]
    exact (Continuous.generalLinearGroup_map ((_root_.continuous_apply i).comp e.continuous)).comp
      (continuous_fst.comp continuous_subtypeVal)
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_prodMk.2 ⟨?_, ?_⟩)
    · simp only [MulEquiv.toEquiv_eq_coe, Equiv.invFun_as_coe,
        MulEquiv.coe_toEquiv_symm, detScalarMulEquivCommonDeterminant_symm_apply_coe_fst]
      exact (Continuous.generalLinearGroup_map e.symm.continuous).comp
        ((continuous_piEquiv_symm _).comp continuous_subtypeVal)
    · simp only [MulEquiv.toEquiv_eq_coe, Equiv.invFun_as_coe,
        MulEquiv.coe_toEquiv_symm, detScalarMulEquivCommonDeterminant_symm_apply_coe_snd]
      exact Matrix.GeneralLinearGroup.continuous_det.comp
        ((_root_.continuous_apply _).comp continuous_subtypeVal)

/-- As a group isomorphism, `detScalarContinuousMulEquivCommonDeterminant` is
`detScalarMulEquivCommonDeterminant`. -/
@[simp]
theorem toMulEquiv_detScalarContinuousMulEquivCommonDeterminant (e : A ≃A[K] (ι → K)) :
    (detScalarContinuousMulEquivCommonDeterminant (n := n) e :
      (det.comp (MonoidHom.fst (GL n A) Kˣ)).eqLocus
        ((Units.map (algebraMap K A)).comp (MonoidHom.snd (GL n A) Kˣ)) ≃*
        commonDeterminantSubgroup ι (R := K) (n := n)) =
      detScalarMulEquivCommonDeterminant (e : A ≃ₐ[K] (ι → K)) :=
  (rfl)

/-- The inverse of `detScalarContinuousMulEquivCommonDeterminant` is that of
`detScalarMulEquivCommonDeterminant`. -/
@[simp]
theorem detScalarContinuousMulEquivCommonDeterminant_symm_apply (e : A ≃A[K] (ι → K))
    (y : commonDeterminantSubgroup ι (R := K) (n := n)) :
    (detScalarContinuousMulEquivCommonDeterminant e).symm y =
      (detScalarMulEquivCommonDeterminant (e : A ≃ₐ[K] (ι → K))).symm y :=
  (rfl)

/-- `detScalarContinuousMulEquivCommonDeterminant` evaluates the matrix coordinate in each factor
of the splitting. -/
@[simp]
theorem detScalarContinuousMulEquivCommonDeterminant_apply (e : A ≃A[K] (ι → K))
    (x : (det.comp (MonoidHom.fst (GL n A) Kˣ)).eqLocus
      ((Units.map (algebraMap K A)).comp (MonoidHom.snd (GL n A) Kˣ))) (i : ι) :
    (detScalarContinuousMulEquivCommonDeterminant e x).val i =
      piContinuousMulEquiv e x.val.1 i := by
  rw [piContinuousMulEquiv_apply]
  exact detScalarMulEquivCommonDeterminant_apply (e : A ≃ₐ[K] (ι → K)) x i

/-- The determinant of every coordinate of `detScalarContinuousMulEquivCommonDeterminant e x` is
the scalar coordinate of `x`. -/
@[simp↓]
theorem det_detScalarContinuousMulEquivCommonDeterminant_apply (e : A ≃A[K] (ι → K))
    (x : (det.comp (MonoidHom.fst (GL n A) Kˣ)).eqLocus
      ((Units.map (algebraMap K A)).comp (MonoidHom.snd (GL n A) Kˣ))) (i : ι) :
    det ((detScalarContinuousMulEquivCommonDeterminant e x).val i) = x.val.2 :=
  det_detScalarMulEquivCommonDeterminant_apply (e : A ≃ₐ[K] (ι → K)) x i

end Matrix.GeneralLinearGroup
