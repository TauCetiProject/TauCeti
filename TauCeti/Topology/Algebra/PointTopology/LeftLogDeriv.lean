/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.WithConv
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.TangentSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Algebra.Coalgebra.Convolution.Points

/-!
# The left logarithmic derivative of a family of points of an affine group

Let `G = Spec H` be an affine group over a commutative ring `k`, and `K` a nontrivially normed field
that is a `k`-algebra, for instance a completion of a number field `k`. Let `ψ` be a family of
points of `G(K) = WithConv (H →ₐ[k] K)` parametrized by a normed space `F` over `K`, with
differentiable evaluations `z ↦ ψ z h` at `w`. Its left logarithmic derivative at `w` is the
differential at `w` of the family `z ↦ (ψ w)⁻¹ * ψ z` through the identity. It sends a direction
`v ∈ F` to the tangent vector

`[h] ↦ D (z ↦ ((ψ w)⁻¹ * ψ z) h) (w) v`

of `G` at the identity, a `k`-linear map from the cotangent space `𝔪 ⧸ 𝔪 ^ 2` at the identity to `K`
(`TauCeti.PointTopology.leftLogDeriv`). In other words it is the pullback `ψ⁻¹ dψ` along `ψ` of the
Maurer-Cartan form of `G`, and it is unchanged when `ψ` is translated on the left by a point.
Left-invariant differential forms on `G` are pulled back along `ψ` by evaluating them on it.

For the inverse of an analytic chart of `G(K)` it is injective
(`TauCeti.PointTopology.IsAnalyticChart.leftLogDeriv_symm_injective`).

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open Coalgebra Filter Topology WithConv
open TauCeti.Bialgebra (CotangentSpace cotangentMap)
open scoped TauCeti.PointTopology

namespace TauCeti.PointTopology

variable {k H K F : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [NontriviallyNormedField K] [Algebra k K] [NormedAddCommGroup F] [NormedSpace K F]
  {ψ : F → WithConv (H →ₐ[k] K)} {w : F}

section Translation

/-- The evaluations of a left translate of a family of points are combinations, with constant
coefficients, of the evaluations of the family. -/
private theorem mul_ofConv_eq_sum (g : WithConv (H →ₐ[k] K)) (h : H) (x : WithConv (H →ₐ[k] K)) :
    (g * x).ofConv h =
      ∑ i ∈ (ℛ k h).index, g.ofConv ((ℛ k h).left i) * x.ofConv ((ℛ k h).right i) :=
  AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)

/-- A left translate of a family of points with analytic evaluations has analytic evaluations. -/
theorem analyticAt_mul_ofConv_apply (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) w)
    (g : WithConv (H →ₐ[k] K)) (h : H) : AnalyticAt K (fun z ↦ (g * ψ z).ofConv h) w := by
  simp_rw [mul_ofConv_eq_sum]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (hψ _)

/-- A left translate of a family of points with differentiable evaluations has differentiable
evaluations. -/
theorem differentiableAt_mul_ofConv_apply
    (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w) (g : WithConv (H →ₐ[k] K)) (h : H) :
    DifferentiableAt K (fun z ↦ (g * ψ z).ofConv h) w := by
  simp_rw [mul_ofConv_eq_sum]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hψ _).const_mul _

/-- If the derivatives of all evaluations of a family of points vanish in the direction `v`, so do
those of its left translates. -/
private theorem fderiv_mul_ofConv_apply_eq_zero
    (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w) {v : F}
    (hv : ∀ h, fderiv K (fun z ↦ (ψ z).ofConv h) w v = 0) (g : WithConv (H →ₐ[k] K)) (h : H) :
    fderiv K (fun z ↦ (g * ψ z).ofConv h) w v = 0 := by
  simp_rw [mul_ofConv_eq_sum]
  rw [fderiv_fun_sum fun i _ ↦ (hψ _).const_mul _]
  simp [fderiv_const_mul (hψ _), hv]

end Translation

open Classical in
variable (ψ w) in
/-- The **left logarithmic derivative** `ψ⁻¹ dψ` at `w` of a family `ψ` of points of the affine
group `Spec H`. It sends a direction `v` to the functional on the cotangent space at the identity
that takes the class of `h` to the derivative of `z ↦ ((ψ w)⁻¹ * ψ z) h` at `w` in the direction
`v`. By convention it is zero if some evaluation of `ψ` is not differentiable at `w`. -/
noncomputable def leftLogDeriv : F →ₗ[K] (CotangentSpace k H →ₗ[k] K) :=
  if hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w then
    have hd := differentiableAt_mul_ofConv_apply hψ (ψ w)⁻¹
    { toFun v := Ideal.Cotangent.lift
        ({ toFun a := fderiv K (fun z ↦ ((ψ w)⁻¹ * ψ z).ofConv a) w v
           map_add' a b := by simp [fderiv_fun_add (hd a) (hd b)]
           map_smul' c a := by
            simp [Algebra.smul_def, fderiv_const_mul (hd a)] } :
          TauCeti.Bialgebra.AugmentationIdeal k H →ₗ[k] K) fun a b ↦ by
            have h0 (a : TauCeti.Bialgebra.AugmentationIdeal k H) :
                ((ψ w)⁻¹ * ψ w).ofConv a = 0 := by
              have ha : counit (R := k) (a : H) = 0 := a.property
              simp [ha]
            have ha := h0 a
            have hb := h0 b
            simp only [inv_mul_cancel] at ha hb
            simp [fderiv_fun_mul (hd a) (hd b), -AlgHom.convOne_apply, ha, hb]
      map_add' u v := by
        ext c
        obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
        simp
      map_smul' r v := by
        ext c
        obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ c
        simp }
  else 0

/-- The left logarithmic derivative evaluated on the cotangent class of `h`. -/
theorem leftLogDeriv_cotangentMap (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w)
    (v : F) (h : H) :
    leftLogDeriv ψ w v (cotangentMap k H h) =
      fderiv K (fun z ↦ ((ψ w)⁻¹ * ψ z).ofConv h) w v := by
  rw [Bialgebra.cotangentMap_apply, leftLogDeriv, dite_eq_left hψ]
  simp [fderiv_sub_const]

/-- The left logarithmic derivative is invariant under left translation by a point. -/
@[simp]
theorem leftLogDeriv_const_mul (g : WithConv (H →ₐ[k] K)) :
    leftLogDeriv (fun z ↦ g * ψ z) w = leftLogDeriv ψ w := by
  by_cases hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w
  · ext v c
    obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective k H c
    rw [leftLogDeriv_cotangentMap (differentiableAt_mul_ofConv_apply hψ g),
      leftLogDeriv_cotangentMap hψ]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · have hg : ¬ ∀ h, DifferentiableAt K (fun z ↦ (g * ψ z).ofConv h) w := fun hg ↦ hψ <| by
      simpa only [inv_mul_cancel_left] using differentiableAt_mul_ofConv_apply hg g⁻¹
    rw [leftLogDeriv, leftLogDeriv, dite_eq_right hψ, dite_eq_right hg]

/-- **Directions in the kernel of the left logarithmic derivative** are those in which the
derivatives of all evaluations vanish. -/
theorem leftLogDeriv_eq_zero_iff (hψ : ∀ h, DifferentiableAt K (fun z ↦ (ψ z).ofConv h) w) {v : F} :
    leftLogDeriv ψ w v = 0 ↔ ∀ h, fderiv K (fun z ↦ (ψ z).ofConv h) w v = 0 := by
  refine ⟨fun hv h ↦ ?_, fun hv ↦ ?_⟩
  · have hv' (h : H) : fderiv K (fun z ↦ ((ψ w)⁻¹ * ψ z).ofConv h) w v = 0 := by
      rw [← leftLogDeriv_cotangentMap hψ, hv, LinearMap.zero_apply]
    simpa using fderiv_mul_ofConv_apply_eq_zero (differentiableAt_mul_ofConv_apply hψ _) hv' (ψ w) h
  · ext c
    obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective k H c
    rw [leftLogDeriv_cotangentMap hψ, fderiv_mul_ofConv_apply_eq_zero hψ hv, LinearMap.zero_apply]

/-- **The left logarithmic derivative of the inverse of an analytic chart is injective.** -/
theorem IsAnalyticChart.leftLogDeriv_symm_injective
    {e : OpenPartialHomeomorph (WithConv (H →ₐ[k] K)) F}
    (he : IsAnalyticChart ((WithConv.homeomorph _).symm.toOpenPartialHomeomorph.trans e))
    (hw : w ∈ e.target) : Function.Injective (leftLogDeriv e.symm w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hw' : w ∈ ((WithConv.homeomorph _).symm.toOpenPartialHomeomorph.trans e).target := by
    simpa using hw
  have h := (leftLogDeriv_eq_zero_iff fun h ↦ by
    simpa using (he.analyticAt_symm_apply hw' h).differentiableAt).1 hv
  exact he.eq_zero_of_forall_fderiv_symm_apply_eq_zero hw' fun a ↦ by simpa using h a

end TauCeti.PointTopology
