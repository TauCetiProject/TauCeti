/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Uniform convergence of loops on a period

Every point of `AddCircle p`, for `p > 0`, is the class of a point of `[a, a + p]`. So a family of
continuous maps on `AddCircle p` which, read on `𝕜`, converges uniformly on one period converges in
the space of loops `C(AddCircle p, V)` (`AddCircle.tendsto_of_tendstoUniformlyOn_Icc`).
-/

public section

open Filter Set Topology

namespace AddCircle

/-- **Uniform convergence on a period is convergence of loops.** A family of continuous maps on
`AddCircle p` which converges uniformly on one period `[a, a + p]` converges in
`C(AddCircle p, V)`. -/
theorem tendsto_of_tendstoUniformlyOn_Icc {𝕜 : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜]
    [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜] [TopologicalSpace 𝕜] {p : 𝕜} (hp : 0 < p) (a : 𝕜)
    {ι V : Type*} [UniformSpace V] {S : ι → C(AddCircle p, V)} {S' : C(AddCircle p, V)}
    {l : Filter ι} (h : TendstoUniformlyOn (fun i (t : 𝕜) ↦ S i t) (fun t : 𝕜 ↦ S' t) l
      (Icc a (a + p))) : Tendsto S l (𝓝 S') := by
  have : Fact (0 < p) := ⟨hp⟩
  refine ContinuousMap.tendsto_of_tendstoLocallyUniformly
    (TendstoUniformly.tendstoLocallyUniformly fun U hU ↦ (h U hU).mono fun i hi θ ↦ ?_)
  obtain ⟨t, ht, rfl⟩ := (coe_image_Icc_eq p a).ge (mem_univ θ)
  exact hi t ht

end AddCircle
