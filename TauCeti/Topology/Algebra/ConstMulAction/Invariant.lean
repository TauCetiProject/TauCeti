/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.ContinuousOn
import TauCeti.Algebra.Group.Action.Pointwise.Set

/-!
# Invariant functions and invariant open sets

Let a type act on a topological space by continuous maps.

**Continuity of invariant functions.** A function which is invariant under the
action is continuous as soon as its restriction to a set `D` is continuous, provided that every
orbit comes arbitrarily close to each of its points within `D`
(`TauCeti.continuous_of_forall_exists_smul_mem`). For example, a function on a space of connections
invariant under gauge transformations is continuous if it is continuous on the smooth connections
and every connection can be moved to a nearby smooth one by a gauge transformation.

**Invariant open sets stable under equivariant maps.** Let a group `G` act by homeomorphisms on `X`,
and let `S t` be a family of equivariant maps of `X`, such as a homotopy commuting with the action.
If a small open set `W₀` is stable under every `S t`, so is its saturation `G • W₀`, which is
moreover open and invariant. So a point with arbitrarily small stable open neighbourhoods has an
invariant stable open neighbourhood, all of whose points can be translated into a given
neighbourhood (`TauCeti.exists_isOpen_invariant_mapsTo`). No uniformity along the orbit is needed,
and the orbit need not be compact. For an action of a compact monoid, invariant neighbourhoods of a
fixed point inside a given one are provided by `TauCeti.exists_isOpen_forall_smul_mem_subset`.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace TauCeti

/-- **Continuity of invariant functions, tested on a set meeting every orbit densely.** A function
`f` which is invariant under an action by continuous maps is continuous if its restriction to a
set `D` is, provided that every orbit comes arbitrarily close to each of its points within `D`. -/
theorem continuous_of_forall_exists_smul_mem {Γ X Z : Type*} [TopologicalSpace X] [SMul Γ X]
    [ContinuousConstSMul Γ X] [TopologicalSpace Z] {f : X → Z}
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

/-- **Invariant open sets stable under equivariant maps.** Let `S t`, `t ∈ T`, be equivariant maps
of `X`, and suppose that some open set `W₀ ⊆ U` contains `x₀` and is stable under them. Then there
is an open set `W` containing `x₀`, invariant and stable under them, each of whose points has a
translate in `U`. -/
theorem exists_isOpen_invariant_mapsTo {G X ι : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] {S : ι → X → X} {T : Set ι}
    (hSG : ∀ t ∈ T, ∀ (g : G) (x : X), S t (g • x) = g • S t x) {x₀ : X} {U : Set X}
    (hU : ∃ W₀, IsOpen W₀ ∧ x₀ ∈ W₀ ∧ W₀ ⊆ U ∧ ∀ x ∈ W₀, ∀ t ∈ T, S t x ∈ W₀) :
    ∃ W, IsOpen W ∧ x₀ ∈ W ∧ (∀ (g : G) (x : X), g • x ∈ W ↔ x ∈ W) ∧
      (∀ x ∈ W, ∀ t ∈ T, S t x ∈ W) ∧ ∀ x ∈ W, ∃ g : G, g • x ∈ U := by
  obtain ⟨W₀, hW₀, hx₀, hW₀U, hW₀S⟩ := hU
  refine ⟨(univ : Set G) • W₀, hW₀.smul_left, mem_univ_smul_iff.2 ⟨1, by rwa [one_smul]⟩,
    fun g x ↦ smul_mem_univ_smul_iff g, fun x hx t ht ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hx
    exact mem_univ_smul_iff.2 ⟨g, by rw [← hSG t ht]; exact hW₀S _ hg t ht⟩
  · obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hx
    exact ⟨g, hW₀U hg⟩

end TauCeti
