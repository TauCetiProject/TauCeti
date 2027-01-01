/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# The star operation and weak convergence

In a topological module with a continuous conjugate-linear involution `star`, the star operation
preserves weak convergence (`TauCeti.tendsto_toWeakSpace_star`), because `x ↦ star (φ (star x))` is
a continuous linear functional whenever `φ` is. Since `star` is conjugate linear, this is not a
case of `ContinuousLinearMap.tendsto_toWeakSpace_comp`.
-/

public section

open Filter Topology

/-- If `u n → x` weakly, then `star (u n) → star x` weakly. -/
theorem TauCeti.tendsto_toWeakSpace_star {𝕜 E : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [ContinuousStar 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [StarAddMonoid E] [StarModule 𝕜 E]
    [ContinuousStar E] {α : Type*} {l : Filter α} {u : α → E} {x : E}
    (h : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (star (u n))) l (𝓝 (toWeakSpace 𝕜 E (star x))) := by
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ ?_
  let ψ : StrongDual 𝕜 E := (starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap.comp
    (φ.comp (starL 𝕜 : E ≃L⋆[𝕜] E).toContinuousLinearMap)
  simpa [ψ] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h ψ).star
