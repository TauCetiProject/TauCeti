/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Open embeddings of orbit spaces as maps on the space

Let a group `H` act on a space `X` by homeomorphisms. An open embedding `φ : X / H → Y` of the orbit
space, for instance a local model of a quotient by a slice, is often used through the map
`x ↦ φ [x]` on `X` itself. This map is continuous and open.

## Main results

* `Topology.IsOpenEmbedding.continuous_and_isOpenMap_comp_quotientMk`, and the additive
  `Topology.IsOpenEmbedding.continuous_and_isOpenMap_comp_addQuotientMk`: the map `x ↦ φ [x]` is
  continuous and open.
-/

public section

/-- **An open embedding of an orbit space, as a map on the space itself, is continuous and open.**
The action is an implicit argument, found from the domain of `φ`, and its continuity is an explicit
hypothesis. So the theorem also applies to actions for which instance search is too slow, such as
that of a stabilizer on an invariant subset of a function space. -/
@[to_additive continuous_and_isOpenMap_comp_addQuotientMk /-- **An open embedding of the orbit space
of an additive action, as a map on the space itself, is continuous and open.** The action is an
implicit argument, found from the domain of `φ`, and its continuity is an explicit hypothesis. -/]
theorem Topology.IsOpenEmbedding.continuous_and_isOpenMap_comp_quotientMk {H X Y : Type*} [Group H]
    [TopologicalSpace X] [TopologicalSpace Y] {_ : MulAction H X}
    {φ : MulAction.orbitRel.Quotient H X → Y} (hφ : IsOpenEmbedding φ)
    (hc : ∀ g : H, Continuous fun x : X ↦ g • x) :
    Continuous (fun x ↦ φ (Quotient.mk'' x)) ∧ IsOpenMap fun x ↦ φ (Quotient.mk'' x) :=
  have : ContinuousConstSMul H X := ⟨hc⟩
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := H) (T := X)
  ⟨hφ.continuous.comp hq.continuous, hφ.isOpenMap.comp hq.isOpenMap⟩
