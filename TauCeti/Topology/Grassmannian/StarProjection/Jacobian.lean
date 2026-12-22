/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.StarProjection.NormDet

import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# The Jacobian of a linear map along a plane

For a linear map `L : E → F` of finite-dimensional real inner product spaces and a point `P` of the
Grassmannian `G(E, k)`, `Euclidean.grassmannian.jacobian L P` is the factor `J_S L` by which `L`
multiplies `k`-dimensional volume on the plane `S = range P`: the norm determinant of the
restriction of `L` to `S`. It vanishes exactly when `L` is not injective on `S`, and otherwise
`L S` is again a `k`-plane, so that the chain rule `J_S (M ∘ L) = J_{L S} M · J_S L` holds
(`Euclidean.grassmannian.jacobian_comp`).

## Main declarations

* `Euclidean.grassmannian.jacobian`: the Jacobian `J_S L`.
* `Euclidean.grassmannian.jacobian_ne_zero_iff`: `J_S L ≠ 0` exactly when `L` is injective on `S`.
* `Euclidean.grassmannian.jacobian_comp`: the chain rule.
* `Euclidean.grassmannian.jacobian_le_norm_pow`: `J_S L ≤ ‖L‖ ^ k`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

open Module Set

namespace Euclidean.grassmannian

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {k : ℕ}

/-- The **Jacobian of a linear map along a plane**: the factor by which `L` multiplies
`k`-dimensional volume on the plane `range P` of a point `P` of `G(E, k)`. -/
noncomputable def jacobian (L : E →L[ℝ] F) (P : grassmannian ℝ E k) : ℝ :=
  (L.toLinearMap.domRestrict (P : E →L[ℝ] E).range).normDet

omit [FiniteDimensional ℝ F] in
/-- The defining formula of the Jacobian along a plane. -/
theorem jacobian_def (L : E →L[ℝ] F) (P : grassmannian ℝ E k) :
    jacobian L P = (L.toLinearMap.domRestrict (P : E →L[ℝ] E).range).normDet := (rfl)

omit [FiniteDimensional ℝ F] in
/-- The Jacobian along a plane is nonnegative. -/
theorem jacobian_nonneg (L : E →L[ℝ] F) (P : grassmannian ℝ E k) : 0 ≤ jacobian L P :=
  LinearMap.normDet_nonneg _

/-- The Jacobian depends continuously on the linear map and the plane. -/
theorem continuous_jacobian :
    Continuous fun z : (E →L[ℝ] F) × grassmannian ℝ E k ↦ jacobian z.1 z.2 := by
  simpa only [jacobian_def] using grassmannian.continuous_normDet_domRestrict

omit [FiniteDimensional ℝ F] in
/-- The Jacobian along a plane is nonzero exactly when the map is injective on the plane. -/
theorem jacobian_ne_zero_iff {L : E →L[ℝ] F} {P : grassmannian ℝ E k} :
    jacobian L P ≠ 0 ↔ InjOn L ((P : E →L[ℝ] E).range : Set E) := by
  have h : (L.toLinearMap.domRestrict (P : E →L[ℝ] E).range).normDet ≠ 0 ↔
      Function.Injective (L.toLinearMap.domRestrict (P : E →L[ℝ] E).range) :=
    (LinearMap.normDet_ne_zero_tfae _).out 1 5
  rw [jacobian_def, h, LinearMap.coe_domRestrict, ← injOn_iff_injective,
    ContinuousLinearMap.coe_coe]

omit [FiniteDimensional ℝ F] in
/-- An injective linear map has positive Jacobian along every plane. -/
theorem jacobian_pos {L : E →L[ℝ] F} (hL : Function.Injective L) (P : grassmannian ℝ E k) :
    0 < jacobian L P :=
  (jacobian_nonneg L P).lt_of_ne' (jacobian_ne_zero_iff.2 hL.injOn)

omit [FiniteDimensional ℝ F] in
/-- A linear isometry has Jacobian one along every plane. -/
theorem jacobian_eq_one_of_isometry {L : E →L[ℝ] F} (hL : Isometry L) (P : grassmannian ℝ E k) :
    jacobian L P = 1 := by
  let U : (P : E →L[ℝ] E).range →ₗᵢ[ℝ] F :=
    ⟨L.toLinearMap.domRestrict (P : E →L[ℝ] E).range,
      fun x ↦ (AddMonoidHomClass.isometry_iff_norm L).1 hL x⟩
  have hU : L.toLinearMap.domRestrict (P : E →L[ℝ] E).range = U.toLinearMap := by ext; rfl
  rw [jacobian_def, hU, U.normDet_eq_one]

/-- The identity has Jacobian one along every plane. -/
@[simp]
theorem jacobian_id (P : grassmannian ℝ E k) : jacobian (ContinuousLinearMap.id ℝ E) P = 1 :=
  jacobian_eq_one_of_isometry isometry_id P

omit [FiniteDimensional ℝ F] in
/-- Scaling a linear map by `c` multiplies its Jacobian along a `k`-plane by `|c| ^ k`. -/
@[simp]
theorem jacobian_smul (c : ℝ) (L : E →L[ℝ] F) (P : grassmannian ℝ E k) :
    jacobian (c • L) P = |c| ^ k * jacobian L P := by
  have hc : (c • L).toLinearMap.domRestrict (P : E →L[ℝ] E).range =
      c • L.toLinearMap.domRestrict (P : E →L[ℝ] E).range := by ext; simp
  rw [jacobian_def, jacobian_def, hc, LinearMap.normDet_smul, finrank_range P.property,
    Real.norm_eq_abs]

omit [FiniteDimensional ℝ F] in
/-- The Jacobian along a `k`-plane is at most `‖L‖ ^ k`. -/
theorem jacobian_le_norm_pow (L : E →L[ℝ] F) (P : grassmannian ℝ E k) :
    jacobian L P ≤ ‖L‖ ^ k := by
  let A : (P : E →L[ℝ] E).range →L[ℝ] F := L ∘L (P : E →L[ℝ] E).range.subtypeL
  have hA : ‖A‖ ≤ ‖L‖ := (L.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le _))
  have hLA : L.toLinearMap.domRestrict (P : E →L[ℝ] E).range = A.toLinearMap := by ext; simp [A]
  calc jacobian L P = A.normDet := by rw [jacobian_def, hLA]
    _ ≤ ‖A‖ ^ k := by simpa only [finrank_range P.property] using A.normDet_le_norm_pow
    _ ≤ ‖L‖ ^ k := pow_le_pow_left₀ (norm_nonneg A) hA k

omit [FiniteDimensional ℝ G] in
/-- **Chain rule**: `J_S (M ∘ L) = J_{L S} M · J_S L`, where `Q` is the point of `G(F, k)` with
plane `L S`. -/
theorem jacobian_comp (M : F →L[ℝ] G) (L : E →L[ℝ] F) {P : grassmannian ℝ E k}
    {Q : grassmannian ℝ F k} (hQ : (Q : F →L[ℝ] F).range = (L ∘L (P : E →L[ℝ] E)).range) :
    jacobian (M ∘L L) P = jacobian M Q * jacobian L P := by
  have hrange : (L.toLinearMap.domRestrict (P : E →L[ℝ] E).range).range =
      (Q : F →L[ℝ] F).range := by
    rw [hQ, LinearMap.range_domRestrict, ← LinearMap.range_comp,
      ContinuousLinearMap.toLinearMap_comp]
  have hcomp : (M ∘L L).toLinearMap.domRestrict (P : E →L[ℝ] E).range =
      M.toLinearMap ∘ₗ L.toLinearMap.domRestrict (P : E →L[ℝ] E).range := by ext; simp
  rw [jacobian_def, jacobian_def, jacobian_def, hcomp, LinearMap.normDet_comp,
    LinearMap.normDet_domRestrict_congr M.toLinearMap hrange]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- If the Jacobian of `L` along a plane vanishes, so does that of `M ∘ L`. -/
theorem jacobian_comp_eq_zero (M : F →L[ℝ] G) {L : E →L[ℝ] F} {P : grassmannian ℝ E k}
    (h : jacobian L P = 0) : jacobian (M ∘L L) P = 0 := by
  by_contra hne
  exact jacobian_ne_zero_iff.2 (fun x hx y hy hxy ↦
    jacobian_ne_zero_iff.1 hne hx hy (congrArg M hxy)) h

end Euclidean.grassmannian
