/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Hausdorff models of the orbit space of a proper action

The orbit space `X ⧸ G` of a proper action is Hausdorff
(`t2Space_quotient_mulAction_of_properSMul`). Many orbit spaces come with another model, such as a
manifold `Y` with a submersion `π : X → Y` whose fibres are the orbits. This file shows that every
such model is Hausdorff, for any open quotient map `π`.

## Main results

* `IsOpenQuotientMap.t2Space_of_properSMul`: the target of an open quotient map whose fibres are
  the orbits of a proper action is Hausdorff, with the additive version
  `IsOpenQuotientMap.t2Space_of_properVAdd`.
-/

public section

/-- **Orbit spaces of proper actions are Hausdorff.** If the fibres of an open quotient map
`π : X → Y` are the orbits of a proper action of `G` on `X`, then `Y` is Hausdorff: the relation
`π x = π x'` is, up to swapping the factors, the closed range of the proper map
`(g, x) ↦ (g • x, x)`. This applies to any model of the orbit space, not only to the quotient by
`MulAction.orbitRel`. -/
@[to_additive /-- **Orbit spaces of proper additive actions are Hausdorff.** If the fibres of an
open quotient map `π : X → Y` are the orbits of a proper additive action of `G` on `X`, then `Y` is
Hausdorff. -/]
theorem IsOpenQuotientMap.t2Space_of_properSMul {G X Y : Type*} [Group G] [TopologicalSpace G]
    [MulAction G X] [TopologicalSpace X] [ProperSMul G X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsOpenQuotientMap π) (hfib : ∀ x x', π x = π x' ↔ ∃ g : G, g • x = x') :
    T2Space Y := by
  rw [t2Space_iff_of_isOpenQuotientMap hπ]
  have : {q : X × X | π q.1 = π q.2} =
      Prod.swap ⁻¹' Set.range fun gx : G × X ↦ (gx.1 • gx.2, gx.2) := by
    ext ⟨x, x'⟩
    refine (hfib x x').trans ⟨fun ⟨g, hg⟩ ↦ ⟨(g, x), Prod.ext hg rfl⟩, fun ⟨⟨g, y⟩, h⟩ ↦ ?_⟩
    have hy : y = x := congrArg Prod.snd h
    exact ⟨g, hy ▸ congrArg Prod.fst h⟩
  rw [this]
  exact ProperSMul.isProperMap_smul_pair.isClosedMap.isClosed_range.preimage continuous_swap
