/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.ContinuousOn

/-!
# Continuity of invariant functions

Let a group act on a topological space by homeomorphisms. A function which is invariant under the
action is continuous as soon as its restriction to a set `D` is continuous, provided that every
orbit comes arbitrarily close to each of its points within `D`
(`TauCeti.continuous_of_forall_exists_smul_mem`). For example, a function on a space of connections
invariant under gauge transformations is continuous if it is continuous on the smooth connections
and every connection can be moved to a nearby smooth one by a gauge transformation.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **Continuity of invariant functions, tested on a set meeting every orbit densely.** A function
`f` which is invariant under a group acting by homeomorphisms is continuous if its restriction to a
set `D` is, provided that every orbit comes arbitrarily close to each of its points within `D`. -/
theorem continuous_of_forall_exists_smul_mem {Γ X Z : Type*} [Group Γ] [TopologicalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] [TopologicalSpace Z] {f : X → Z}
    (hf : ∀ (g : Γ) x, f (g • x) = f x) {D : Set X} (hD : ContinuousOn f D)
    (h : ∀ x, ∀ U ∈ 𝓝 x, ∃ g : Γ, g • x ∈ U ∩ D) : Continuous f := by
  have hcont {x : X} (hx : x ∈ D) : ContinuousAt f x := by
    refine tendsto_def.2 fun V hV ↦ ?_
    obtain ⟨O, hO, hxO, hOV⟩ := mem_nhdsWithin.1 (hD x hx hV)
    refine mem_of_superset (hO.mem_nhds hxO) fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := h y O (hO.mem_nhds hy)
    simpa only [mem_preimage, hf] using hOV hg
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨g, -, hg⟩ := h x univ univ_mem
  simpa only [Function.comp_def, hf] using
    ContinuousAt.comp (f := (g • ·)) (hcont hg) (continuous_const_smul g).continuousAt

end TauCeti
