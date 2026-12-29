/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Tangent.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Tangent.Space
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme

/-!
# The analytic and the algebraic tangent space of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ`. There are two tangent spaces of `A` at zero: that of the
complex manifold `A(ℂ)`, and that of algebraic geometry, `T₀A` (`AbelianVariety.TangentSpace`). They
are identified by differentiating regular functions: a tangent vector `w` of the manifold
corresponds to the functional `[s] ↦ ds(w)` on the cotangent space of `A` at zero. The
identification takes the exponential map of the Lie group `A(ℂ)` to
`TauCeti.AlgebraicGeometry.AbelianScheme.tangentExp`.

## Main definitions

The names are in the namespace `TauCeti.AlgebraicGeometry.AbelianScheme`.

* `manifoldTangentSpaceEquiv`: the isomorphism of the tangent space of the manifold with `T₀A`.

## Main results

* `tangentSpaceEquivDual_manifoldTangentSpaceEquiv_germ`: the isomorphism on regular functions.
* `tangentExp_manifoldTangentSpaceEquiv`: the two exponential maps agree.
* `manifoldTangentSpaceEquiv_tangentEquiv`: every uniformisation induces the isomorphism.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorem 1.8 and § 1.2,
  pp. 2–4, <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry

open scoped ContDiff Manifold TauCeti.PointTopology

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

attribute [local instance] lieGroup_real_points LieGroup.minSmoothness_of_isRCLikeNormedField

variable (A : AbelianScheme (Spec (.of ℂ)))

/-- **The tangent space of the complex manifold `A(ℂ)` at zero is the tangent space of the scheme
`A`.** The functional of a tangent vector `w` sends the class of a regular function `s` vanishing at
zero to the derivative of `s` along `w` (`tangentSpaceEquivDual_manifoldTangentSpaceEquiv_germ`). -/
noncomputable def manifoldTangentSpaceEquiv :
    TangentSpace 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        (1 : Points (R := ℂ) A.toOver.hom) ≃ₗ[ℂ] A.toAbelianVariety.TangentSpace :=
  A.tangentEquiv.symm.toLinearEquiv ≪≫ₗ
    toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization

variable {A}

/-- **The exponential map of `A` is that of the complex Lie group `A(ℂ)`**, under the identification
of the two tangent spaces at zero. -/
@[simp]
theorem tangentExp_manifoldTangentSpaceEquiv
    (w : TangentSpace 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
      (1 : Points (R := ℂ) A.toOver.hom)) :
    A.tangentExp (A.manifoldTangentSpaceEquiv w) =
      .ofMul (mulInvariantExp
        (I := 𝓘(ℝ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)) w) := by
  obtain ⟨v, rfl⟩ := A.tangentEquiv.surjective w
  rw [← uniformization_eq_mulInvariantExp, ofMul_toMul, manifoldTangentSpaceEquiv,
    LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.symm_apply_apply, tangentExp_toAbelianVarietyTangentSpaceEquiv]

/-- **Every uniformisation induces the same identification of the two tangent spaces**: the two
tangent vectors at zero of a vector of the uniformising space correspond. -/
@[simp]
theorem manifoldTangentSpaceEquiv_tangentEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)} (h : IsUniformization e) (v : V) :
    A.manifoldTangentSpaceEquiv (h.tangentEquiv _ v) = toAbelianVarietyTangentSpaceEquiv h v := by
  refine LinearMap.congr_fun (linearMap_ext_tangentExp
    (F := A.manifoldTangentSpaceEquiv.toLinearMap ∘ₗ (h.tangentEquiv _).toLinearEquiv.toLinearMap)
    (G := (toAbelianVarietyTangentSpaceEquiv h).toLinearMap) fun v ↦ ?_) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, tangentExp_manifoldTangentSpaceEquiv,
    tangentExp_toAbelianVarietyTangentSpaceEquiv, ← h.toMul_eq_mulInvariantExp, ofMul_toMul]

/-- **The identification of the two tangent spaces on regular functions.** If `s` is a regular
function on a neighbourhood of the zero point of `A` that vanishes there, the functional of the
algebraic tangent vector corresponding to `w` takes the class of the germ of `s` to the derivative
of the function `s` on the manifold `A(ℂ)` along `w`. -/
theorem tangentSpaceEquivDual_manifoldTangentSpaceEquiv_germ
    (w : TangentSpace 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
      (1 : Points (R := ℂ) A.toOver.hom))
    {U : A.toAbelianVariety.toScheme.Opens} (hU : A.toAbelianVariety.zeroPoint ∈ U)
    (s : Γ(A.toAbelianVariety.toScheme, U))
    (hs : A.toAbelianVariety.toScheme.presheaf.germ U A.toAbelianVariety.zeroPoint hU s ∈
      IsLocalRing.maximalIdeal _) :
    A.toAbelianVariety.tangentSpaceEquivDual (A.manifoldTangentSpaceEquiv w)
        (Ideal.toCotangent _
          ⟨A.toAbelianVariety.toScheme.presheaf.germ U A.toAbelianVariety.zeroPoint hU s, hs⟩) =
      mvfderiv 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        (fun x : Points (R := ℂ) A.toOver.hom ↦ x.val.sectionValue s) 1 w := by
  have h := A.isUniformization_uniformization
  obtain ⟨v, rfl⟩ := A.tangentEquiv.surjective w
  rw [tangentEquiv_def, manifoldTangentSpaceEquiv_tangentEquiv,
    tangentSpaceEquivDual_toAbelianVarietyTangentSpaceEquiv_germ, h.tangentEquiv_apply]
  -- `s` is a function on `A.toAbelianVariety.toScheme`, which is `A.toOver.left` once the adapter
  -- `toAbelianVariety` is unfolded; here it is regarded as a function on the latter.
  have hsd : MDifferentiableAt 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) 𝓘(ℂ)
      (fun x : Points (R := ℂ) A.toOver.hom ↦ x.val.sectionValue s) 1 :=
    (contMDiffAt_sectionValue (f := A.toOver.hom) (X := A.toOver.left) (U := U) s
      (A.one_val_closedPoint ▸ hU)).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply_of_eq 0 hsd ((h.contMDiff 0).mdifferentiableAt (by simp))
    (by rw [map_zero, toMul_zero]) v
  -- The composite in `hc` is the function `z ↦ s (e z)` of the goal by unfolding `Function.comp`,
  -- and the tangent spaces of `A(ℂ)` at `(e 0).toMul` and at `1` are both the model space `ℂᵍ`.
  exact (mvfderiv_eq_fderiv_apply _ 0 v).symm.trans hc

end TauCeti.AlgebraicGeometry.AbelianScheme
