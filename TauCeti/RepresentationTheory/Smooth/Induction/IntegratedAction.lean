/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
public import TauCeti.RepresentationTheory.Smooth.Induction
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant

/-!
# The action of a test function on a smoothly induced representation

Let `σ` be a smooth real or complex representation of a subgroup `H` of a topological group `G`, and
let `μ` be a left invariant measure on `G` which is finite on compact sets. A test function `f` on
`G` acts on a vector `w` of the smooth induction `Ind_H^G σ`, a function on `G` with values in the
space of `σ`, by

`(f · w)(x) = ∫_G f(g) w(x g) dμ(g) = ∫_G f(x⁻¹ g) w(g) dμ(g)`.

The space of `σ` has no topology, so this is stated after applying a linear map `L` from it to a
Banach space.

## Main results

* `TauCeti.SmoothRep.integrable_smul_indFunctor_obj_apply`: the last integrand is integrable.
* `TauCeti.SmoothRep.map_integratedAction_indFunctor_obj_apply`: the formula for `L ((f · w)(x))`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
-/

public section

open LocallyConstant MeasureTheory Representation TauCeti.HaarMeasureWithValues

namespace TauCeti.SmoothRep

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} {X : SmoothRep.{max v w} 𝕜 H} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : Measure G) [μ.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts μ] (L : X.obj →ₗ[𝕜] E) (f : compactlySupported 𝕜 G 𝕜)
  (φ : ((indFunctor 𝕜 H).obj X).obj) (x : G)

omit [MeasurableSpace G] [BorelSpace G] in
/-- The linear map `φ ↦ L (φ x)` on the translate of `φ` by `g`. -/
private theorem comp_indEval_ρ_apply (g : G) :
    (L ∘ₗ indEval H X x) (((indFunctor 𝕜 H).obj X).obj.ρ g φ) = L (φ.val.val (x * g)) := by
  rw [LinearMap.comp_apply, indEval_apply, indFunctor_obj_ρ_apply_val_val]

/-- For a test function `f`, a vector `φ` of `Ind_H^G σ` and a linear map `L` from the space of `σ`
to a normed space, the function `g ↦ f(x⁻¹ g) L(φ(g))` is integrable. -/
theorem integrable_smul_indFunctor_obj_apply :
    Integrable (fun g ↦ (f : LocallyConstant G 𝕜) (x⁻¹ * g) • L (φ.val.val g)) μ := by
  refine ((compactlySupported.integrable μ (compactlySupported.map (L ∘ₗ indEval H X x)
    (((indFunctor 𝕜 H).obj X).obj.ρ.orbitIntegrand f φ))).comp_mul_left x⁻¹).congr
      (.of_forall fun g ↦ ?_)
  beta_reduce
  rw [compactlySupported.map_apply, orbitIntegrand_apply, map_smul, comp_indEval_ρ_apply,
    mul_inv_cancel_left]

/-- **The action of a test function on an induced representation**: for a vector `φ` of `Ind_H^G σ`
and a linear map `L` from the space of `σ` to a Banach space,
`L ((f · φ)(x)) = ∫ f(x⁻¹ g) L(φ(g)) dμ(g)`. -/
theorem map_integratedAction_indFunctor_obj_apply [T2Space G] [NormedSpace ℝ E] [CompleteSpace E] :
    L ((integratedAction (ofMeasureRCLike 𝕜 μ) ((indFunctor 𝕜 H).obj X).obj.ρ f φ).val.val x) =
      ∫ g, (f : LocallyConstant G 𝕜) (x⁻¹ * g) • L (φ.val.val g) ∂μ := by
  rw [← indEval_apply, ← LinearMap.comp_apply, map_integratedAction_ofMeasureRCLike,
    ← integral_mul_left_eq_self (fun g ↦ (f : LocallyConstant G 𝕜) (x⁻¹ * g) • L (φ.val.val g)) x]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  beta_reduce
  rw [comp_indEval_ρ_apply, inv_mul_cancel_left]

end TauCeti.SmoothRep
