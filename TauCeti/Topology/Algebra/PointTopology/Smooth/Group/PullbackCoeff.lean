/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.TopForm
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import TauCeti.Topology.Algebra.PointTopology.LeftLogDeriv
public import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Manifold
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# The pullback of an invariant top form along a family of points

Let `G = Spec H` be an affine group over a field `k`, with a cotangent space at the identity of
finite dimension `d`, and `K` a nontrivially normed field that is a `k`-algebra. A left-invariant
top form on `G` is an element `η` of the line `TauCeti.Bialgebra.TopFormLine k H = ⋀ᵈ (𝔪 ⧸ 𝔪 ^ 2)`.
Let `ψ` be a map from `K^d` to `G(K) = WithConv (H →ₐ[k] K)` with differentiable evaluations. The
pullback of `η` along `ψ` is `f dx₁ ∧ ⋯ ∧ dx_d`, where `f x` is the value of `η` on the `d` tangent
vectors `(ψ⁻¹ ∂ψ/∂xⱼ)(x)` at the identity (`TauCeti.PointTopology.pullbackCoeff`). Since these
vectors do not change when `ψ` is translated on the left by a point, neither does `f`
(`TauCeti.PointTopology.pullbackCoeff_const_mul`). Under a change of parameters it is multiplied by
the Jacobian determinant (`TauCeti.PointTopology.pullbackCoeff_comp`). If `K` is complete and `G` is
of finite type, it is analytic where the evaluations of `ψ` are
(`TauCeti.PointTopology.analyticAt_pullbackCoeff`).

Functions `t₁, …, t_d ∈ H` are coordinates on `G` near the identity if their classes `dtᵢ` are a
basis of the cotangent space. In these coordinates the derivative at `x` of `z ↦ (ψ x)⁻¹ * ψ z` is
the linear map `TauCeti.PointTopology.coordDeriv t ψ x`, and for `η = c • dt₁ ∧ ⋯ ∧ dt_d` the
coefficient is `c` times its determinant
(`TauCeti.PointTopology.pullbackCoeff_eq_mul_det_coordDeriv`).

For a smooth group over a complete field `K` and the inverse of a chart in the analytic atlas of
`G(K)`, the coefficient of a nonzero form does not vanish
(`TauCeti.PointTopology.pullbackCoeff_symm_ne_zero`).

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, pp. 192-196.
-/

public section

open Topology WithConv
open TauCeti.Bialgebra (CotangentSpace TopFormLine cotangentMap)
open scoped TauCeti.PointTopology

namespace TauCeti.PointTopology

variable {k H K : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [NontriviallyNormedField K]
  [Algebra k K] {ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)} {x : ModelSpace k H K}
  {t : Fin (Module.finrank k (CotangentSpace k H)) → H}

section Coefficient

variable [Module.Finite k (CotangentSpace k H)]

/-- The coefficient `f` of the pullback `ψ^* η = f dx₁ ∧ ⋯ ∧ dx_d` of a left-invariant top form `η`
on `G = Spec H` along a map `ψ` from `K^d` to `G(K)`. At `x` it is the value of `η` on the tangent
vectors `(ψ⁻¹ ∂ψ/∂xⱼ)(x)` at the identity, the values of the left logarithmic derivative of `ψ` on
the standard basis. -/
noncomputable def pullbackCoeff (η : TopFormLine k H)
    (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)) (x : ModelSpace k H K) : K :=
  exteriorPower.evalDet (fun j ↦ leftLogDeriv ψ x (Pi.single j 1)) η

/-- The coefficient of the pullback as a value of `η`. -/
theorem pullbackCoeff_apply (η : TopFormLine k H) (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K))
    (x : ModelSpace k H K) :
    pullbackCoeff η ψ x =
      exteriorPower.evalDet (fun j ↦ leftLogDeriv ψ x (Pi.single j 1)) η :=
  (rfl)

/-- The pullback of the zero form is zero. -/
@[simp]
theorem pullbackCoeff_zero (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)) :
    pullbackCoeff (0 : TopFormLine k H) ψ = 0 :=
  funext fun _ ↦ map_zero _

/-- The pullback of forms is additive. -/
@[simp]
theorem pullbackCoeff_add (η η' : TopFormLine k H)
    (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)) :
    pullbackCoeff (η + η') ψ = pullbackCoeff η ψ + pullbackCoeff η' ψ :=
  funext fun _ ↦ map_add _ _ _

/-- The pullback of forms is linear over `k`. -/
@[simp]
theorem pullbackCoeff_smul (c : k) (η : TopFormLine k H)
    (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)) :
    pullbackCoeff (c • η) ψ = c • pullbackCoeff η ψ :=
  funext fun _ ↦ map_smul _ _ _

/-- The coefficient of the pullback of a left-invariant form does not change when `ψ` is translated
on the left by a point. -/
@[simp]
theorem pullbackCoeff_const_mul (η : TopFormLine k H) (g : WithConv (H →ₐ[k] K))
    (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)) :
    pullbackCoeff η (fun z ↦ g * ψ z) = pullbackCoeff η ψ := by
  ext x
  simp only [pullbackCoeff_apply, leftLogDeriv_const_mul]

/-- The coefficient of the pullback at `x` depends only on the germ of `ψ` at `x`. -/
theorem pullbackCoeff_congr (η : TopFormLine k H) {ψ' : ModelSpace k H K → WithConv (H →ₐ[k] K)}
    (h : ψ =ᶠ[𝓝 x] ψ') : pullbackCoeff η ψ x = pullbackCoeff η ψ' x := by
  rw [pullbackCoeff_apply, pullbackCoeff_apply, leftLogDeriv_congr h]

end Coefficient

/-- The derivative at `x` of `z ↦ (ψ x)⁻¹ * ψ z` in the coordinates `t i` of the group, given by the
left logarithmic derivative of `ψ`. -/
noncomputable def coordDeriv (t : Fin (Module.finrank k (CotangentSpace k H)) → H)
    (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)) (x : ModelSpace k H K) :
    ModelSpace k H K →ₗ[K] ModelSpace k H K where
  toFun v i := leftLogDeriv ψ x v (cotangentMap k H (t i))
  map_add' u v := by ext; simp
  map_smul' a v := by ext; simp

/-- The coordinates of `coordDeriv t ψ x v` are the values of the left logarithmic derivative on the
classes of the `t i`. -/
@[simp]
theorem coordDeriv_apply (v : ModelSpace k H K)
    (i : Fin (Module.finrank k (CotangentSpace k H))) :
    coordDeriv t ψ x v i = leftLogDeriv ψ x v (cotangentMap k H (t i)) :=
  (rfl)

/-- **The coefficient as a Jacobian determinant.** If `η = c • dt₁ ∧ ⋯ ∧ dt_d`, the coefficient of
`ψ^* η` is `c` times the Jacobian determinant in the coordinates `t i`. -/
theorem pullbackCoeff_eq_mul_det_coordDeriv [Module.Finite k (CotangentSpace k H)]
    {η : TopFormLine k H} {c : k}
    (hη : η = c • exteriorPower.ιMulti k _ (cotangentMap k H ∘ t)) :
    pullbackCoeff η ψ x = algebraMap k K c * LinearMap.det (coordDeriv t ψ x) := by
  rw [pullbackCoeff_apply, hη, map_smul, exteriorPower.evalDet_ιMulti, Algebra.smul_def,
    ← LinearMap.det_toMatrix']
  refine congrArg (_ * Matrix.det ·) (Matrix.ext fun i j ↦ ?_)
  rw [Matrix.of_apply, LinearMap.toMatrix'_apply, coordDeriv_apply, Function.comp_apply]

/-- **Change of parameters.** The coefficient of the pullback of `η` along `ψ ∘ φ` is the
coefficient along `ψ`, at the image point, times the Jacobian determinant of `φ`. -/
theorem pullbackCoeff_comp [Module.Finite k (CotangentSpace k H)] (η : TopFormLine k H)
    {φ : ModelSpace k H K → ModelSpace k H K} {φ' : ModelSpace k H K →L[K] ModelSpace k H K}
    (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) (φ x)) (hφ : HasFDerivAt φ φ' x) :
    pullbackCoeff η (fun z ↦ ψ (φ z)) x =
      pullbackCoeff η ψ (φ x) * LinearMap.det (φ' : ModelSpace k H K →ₗ[K] ModelSpace k H K) := by
  obtain ⟨t, c, -, -, hη⟩ := Bialgebra.exists_eq_smul_ιMulti_cotangentMap η
  have h : coordDeriv t (fun z ↦ ψ (φ z)) x =
      coordDeriv t ψ (φ x) ∘ₗ (φ' : ModelSpace k H K →ₗ[K] ModelSpace k H K) := by
    ext1 v
    ext i
    simp [leftLogDeriv_comp hψ hφ]
  rw [pullbackCoeff_eq_mul_det_coordDeriv hη, pullbackCoeff_eq_mul_det_coordDeriv hη, h,
    LinearMap.det_comp, mul_assoc]

/-- **The coefficient of the pullback is analytic** where the evaluations of `ψ` are, for a complete
field `K` and a group of finite type. -/
theorem analyticAt_pullbackCoeff [CompleteSpace K] [Algebra.FiniteType k H] (η : TopFormLine k H)
    (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) x) : AnalyticAt K (pullbackCoeff η ψ) x := by
  obtain ⟨t, c, -, -, hη⟩ := Bialgebra.exists_eq_smul_ιMulti_cotangentMap η
  have h : pullbackCoeff η ψ =
      fun z ↦ algebraMap k K c * (LinearMap.toMatrix' (coordDeriv t ψ z)).det := by
    ext z
    rw [pullbackCoeff_eq_mul_det_coordDeriv hη, LinearMap.det_toMatrix']
  rw [h]
  refine analyticAt_const.mul (AnalyticAt.matrix_det fun i j ↦ ?_)
  simpa only [LinearMap.toMatrix'_apply, coordDeriv_apply] using
    analyticAt_leftLogDeriv_apply hψ (Pi.single j 1) (cotangentMap k H (t i))

/-- Let `K` be complete and the evaluations of `ψ` analytic at `x`. Then `coordDeriv t ψ x` is the
strict derivative at `x` of `z ↦ (ψ x)⁻¹ * ψ z` in the coordinates `t i`. -/
theorem hasStrictFDerivAt_coordDeriv [CompleteSpace K]
    (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) x) :
    HasStrictFDerivAt (fun z i ↦ ((ψ x)⁻¹ * ψ z).ofConv (t i))
      (LinearMap.toContinuousLinearMap (coordDeriv t ψ x)) x := by
  have h := (AnalyticAt.pi fun i ↦ analyticAt_mul_ofConv_apply hψ (ψ x)⁻¹ (t i)).hasStrictFDerivAt
  refine h.congr_fderiv ?_
  ext v i
  rw [fderiv_pi fun i ↦ (analyticAt_mul_ofConv_apply hψ (ψ x)⁻¹ (t i)).differentiableAt,
    ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap', coordDeriv_apply,
    leftLogDeriv_cotangentMap fun h ↦ (hψ h).differentiableAt]

/-- If the classes of the `t i` are a basis and the left logarithmic derivative is injective, the
coordinates have invertible derivative. -/
theorem det_coordDeriv_ne_zero [Module.Finite k (CotangentSpace k H)]
    (ht : LinearIndependent k (cotangentMap k H ∘ t))
    (hψ : Function.Injective (leftLogDeriv ψ x)) : LinearMap.det (coordDeriv t ψ x) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  intro v hv
  refine hψ ((LinearMap.ext_on_range (ht.span_eq_top_of_card_eq_finrank' (by simp))
    fun i ↦ ?_).trans (map_zero _).symm)
  simpa using congrFun hv i

section Chart

variable [CompleteSpace K] [Algebra.Smooth k H]
  {e : OpenPartialHomeomorph (WithConv (H →ₐ[k] K)) (ModelSpace k H K)}

/-- The coordinates `t i` have invertible derivative in every chart, if the classes of the `t i` are
a basis of the cotangent space. -/
theorem det_coordDeriv_symm_ne_zero (ht : LinearIndependent k (cotangentMap k H ∘ t))
    (he : e ∈ atlas _ (WithConv (H →ₐ[k] K))) (hx : x ∈ e.target) :
    LinearMap.det (coordDeriv t e.symm x) ≠ 0 :=
  det_coordDeriv_ne_zero ht ((mem_atlas_withConv_iff.1 he).leftLogDeriv_symm_injective hx)

/-- **The coefficient of a gauge form in an analytic chart does not vanish.** -/
theorem pullbackCoeff_symm_ne_zero {η : TopFormLine k H} (hη : η ≠ 0)
    (he : e ∈ atlas _ (WithConv (H →ₐ[k] K))) (hx : x ∈ e.target) :
    pullbackCoeff η e.symm x ≠ 0 := by
  obtain ⟨t, c, ht, -, rfl⟩ := Bialgebra.exists_eq_smul_ιMulti_cotangentMap η
  rw [pullbackCoeff_eq_mul_det_coordDeriv rfl]
  refine mul_ne_zero ((map_ne_zero _).2 ?_) (det_coordDeriv_symm_ne_zero ht he hx)
  rintro rfl
  exact hη (zero_smul _ _)

/-- The coefficient of an invariant form in an analytic chart is continuous. -/
theorem continuousOn_pullbackCoeff_symm (η : TopFormLine k H)
    (he : e ∈ atlas _ (WithConv (H →ₐ[k] K))) : ContinuousOn (pullbackCoeff η e.symm) e.target :=
  fun _ hx ↦ (analyticAt_pullbackCoeff η
    (analyticAt_symm_ofConv_apply he hx)).continuousAt.continuousWithinAt

end Chart

end TauCeti.PointTopology
