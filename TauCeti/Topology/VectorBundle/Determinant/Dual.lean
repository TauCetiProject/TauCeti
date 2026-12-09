/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Topology.Algebra.Module.Alternating.ExteriorPowerDual
public import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Topology.VectorBundle.Determinant
public import TauCeti.Topology.VectorBundle.Dual

/-!
# The determinant line of a dual bundle

The determinant line of the dual bundle `V^* = (x ↦ V x →L[𝕜] 𝕜)` of a vector bundle `V` with
model fibre `F` of dimension `r` is the bundle of top-degree forms on `V`, Mathlib's bundle
`x ↦ V x [⋀^Fin r]→L[𝕜] 𝕜` of continuous alternating maps into the trivial line. On each fibre
the identification `TauCeti.DetBundle.dualAlternatingEquiv` sends `φ₁ ∧ ⋯ ∧ φᵣ` to the form
`v ↦ det (φⱼ (vᵢ))` (`TauCeti.DetBundle.dualAlternatingEquiv_ιMulti_apply`); it is
`exteriorPower.continuousPairingDualEquiv`, the exterior power pairing
`⋀ʳ (V_x^*) ≃ (⋀ʳ V_x)^*` (`TauCeti.DetBundle.dualAlternatingEquiv_apply`). In the
trivializations of the two bundles induced by one trivialization of `V`, it is multiplication by a
fixed top-degree form on the model fibre
(`TauCeti.DetBundle.trivializationAt_dualAlternatingEquiv`).

## Main declarations

* `TauCeti.DetBundle.dualAlternatingEquiv`: `det (V_x^*)` is the line of top-degree forms on `V_x`.
* `TauCeti.DetBundle.trivializationAt_dualAlternatingEquiv`: in induced charts it is
  multiplication by a fixed top-degree form.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3.
* N. Bourbaki, *Algebra I*, Chapter III, §11 (duality in the exterior algebra).
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti.DetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle 𝕜 F V]

variable (𝕜 F V) in
/-- **The determinant line of the dual is the line of top-degree forms.** Over `x`, the
determinant line `⋀ʳ (V_x^*)` of the dual of a vector bundle `V` of rank `r` is identified with
the continuous alternating `r`-forms on `V_x` by the exterior power pairing
`exteriorPower.continuousPairingDualEquiv`, which sends `φ₁ ∧ ⋯ ∧ φᵣ` to `v ↦ det (φⱼ (vᵢ))`
(`TauCeti.DetBundle.dualAlternatingEquiv_ιMulti_apply`). -/
def dualAlternatingEquiv (x : B) :
    DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x ≃L[𝕜]
      V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜 :=
  haveI := VectorBundle.isTopologicalAddGroup 𝕜 F V x
  haveI := VectorBundle.continuousSMul 𝕜 F V x
  haveI := FiberBundle.t2Space F V x
  haveI := VectorBundle.finiteDimensional 𝕜 F V x
  let e := linearEquiv 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x ≪≫ₗ
    exteriorPower.continuousPairingDualEquiv 𝕜 (V x) (finCongr ContinuousLinearMap.dual_finrank_eq)
  haveI : FiniteDimensional 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x) :=
    Module.finite_of_finrank_eq_succ (finrank_eq_one 𝕜 _ _ x)
  haveI : FiniteDimensional 𝕜 (V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜) := e.finiteDimensional
  haveI := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
  e.toContinuousLinearEquivOfIsModuleTopology

/-- `TauCeti.DetBundle.dualAlternatingEquiv` is the exterior power pairing
`exteriorPower.continuousPairingDualEquiv` on the fibre. The topological and finiteness
hypotheses on `V x`, which hold for every fibre of `V`, are those of the pairing. -/
theorem dualAlternatingEquiv_apply (x : B) [IsTopologicalAddGroup (V x)]
    [ContinuousSMul 𝕜 (V x)] [T2Space (V x)] [FiniteDimensional 𝕜 (V x)]
    (ξ : DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x) :
    dualAlternatingEquiv 𝕜 F V x ξ =
      exteriorPower.continuousPairingDualEquiv 𝕜 (V x)
        (finCongr ContinuousLinearMap.dual_finrank_eq)
        (linearEquiv 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x ξ) := by
  unfold dualAlternatingEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology, LinearEquiv.trans_apply]

/-- `TauCeti.DetBundle.dualAlternatingEquiv` sends `φ₁ ∧ ⋯ ∧ φᵣ` to the form
`v ↦ det (φⱼ (vᵢ))`. -/
@[simp]
theorem dualAlternatingEquiv_ιMulti_apply (x : B)
    (φ : Fin (finrank 𝕜 (F →L[𝕜] 𝕜)) → V x →L[𝕜] 𝕜) (v : Fin (finrank 𝕜 F) → V x) :
    dualAlternatingEquiv 𝕜 F V x (exteriorPower.ιMulti 𝕜 _ φ) v =
      (Matrix.of fun i j ↦ φ j (v (Fin.cast ContinuousLinearMap.dual_finrank_eq i))).det := by
  have := VectorBundle.isTopologicalAddGroup 𝕜 F V x
  have := VectorBundle.continuousSMul 𝕜 F V x
  have := FiberBundle.t2Space F V x
  have := VectorBundle.finiteDimensional 𝕜 F V x
  exact (DFunLike.congr_fun (dualAlternatingEquiv_apply x _) v).trans <|
    (congrArg (fun η ↦ exteriorPower.continuousPairingDualEquiv 𝕜 (V x) _ η v)
      (linearEquiv_apply (x := x) _)).trans <|
    exteriorPower.continuousPairingDualEquiv_ιMulti_apply _ φ v

/-- In the trivializations induced by the preferred trivialization of `V` at `a`,
`TauCeti.DetBundle.dualAlternatingEquiv` is multiplication by a fixed top-degree form on the model
fibre: the form corresponding to the generator `(TauCeti.DetBundle.modelCoord (F →L[𝕜] 𝕜)).symm 1`
of the determinant line of the dual model fibre. -/
theorem trivializationAt_dualAlternatingEquiv (a : B) {x : B}
    (hx : x ∈ (trivializationAt F V a).baseSet)
    (ξ : DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x) :
    (trivializationAt (F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
        (fun x ↦ V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜) a ⟨x, dualAlternatingEquiv 𝕜 F V x ξ⟩).2 =
      (trivializationAt 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜)) a ⟨x, ξ⟩).2 •
        exteriorPower.continuousPairingDualEquiv 𝕜 F
          (finCongr ContinuousLinearMap.dual_finrank_eq) ((modelCoord (F →L[𝕜] 𝕜)).symm 1) := by
  have := VectorBundle.isTopologicalAddGroup 𝕜 F V x
  have := VectorBundle.continuousSMul 𝕜 F V x
  have := FiberBundle.t2Space F V x
  have := VectorBundle.finiteDimensional 𝕜 F V x
  set e := trivializationAt F V a
  set e' := trivializationAt (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) a
  have hx' : x ∈ e'.baseSet := (mem_dual_trivializationAt_baseSet V a).2 hx
  -- The dual chart at `x` is precomposition with the inverse of the chart of `V`.
  have he' : (e'.linearEquivAt 𝕜 x hx').toLinearMap =
      (ContinuousLinearMap.precomp 𝕜 (e.symmL 𝕜 x)).toLinearMap := by
    ext ψ : 1
    simp [e', e, Trivialization.linearEquivAt_apply]
  rw [trivializationAt_eq, trivialization_apply_mk e' hx', chartCoord_apply,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  dsimp only
  have hη : (e'.linearEquivAt 𝕜 x hx').exteriorPower _ (linearEquiv 𝕜 _ _ x ξ) =
      exteriorPower.map _ (ContinuousLinearMap.precomp 𝕜 (e.symmL 𝕜 x)).toLinearMap
        (linearEquiv 𝕜 _ _ x ξ) := by
    rw [← he']
    exact LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap _ _) _
  rw [hη, ← map_smul, ← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply,
    exteriorPower.continuousPairingDualEquiv_map_precomp, dualAlternatingEquiv_apply]

end TauCeti.DetBundle
