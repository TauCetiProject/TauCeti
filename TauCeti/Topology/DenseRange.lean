/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Dense range under homeomorphisms and product maps

Density of the range of a map is unchanged by composing with a homeomorphism, or by precomposing
with a surjection. A product map into a
product of nonempty spaces has dense range exactly when both factors do; this is the converse of
Mathlib's `DenseRange.prodMap`.

## Main results

* `HomeomorphClass.comp_denseRange_iff`: `e ∘ f` has dense range exactly when `f` has, for a
  homeomorphism `e`.
* `Function.Surjective.denseRange_comp_iff`: `f ∘ e` has dense range exactly when `f` has, for a
  surjection `e`.
* `TauCeti.denseRange_prodMap_iff`: `Prod.map f g` has dense range exactly when `f` and `g` have.
-/

public section

/-- Density transfers along a homeomorphism `e`: `e ∘ f` has dense range exactly when `f` has. -/
theorem HomeomorphClass.comp_denseRange_iff {X Y Z F : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [EquivLike F Y Z] [HomeomorphClass F Y Z] (e : F) {f : X → Y} :
    DenseRange (e ∘ f) ↔ DenseRange f := by
  rw [DenseRange, DenseRange, Set.range_comp, ← Homeomorph.coe_ofClass,
    (Homeomorph.ofClass e).isDenseEmbedding.dense_image]

/-- Precomposing with a surjection `e` does not change the range: `f ∘ e` has dense range exactly
when `f` has. -/
theorem Function.Surjective.denseRange_comp_iff {X Y Z : Type*} [TopologicalSpace Z] {e : X → Y}
    (he : Function.Surjective e) (f : Y → Z) : DenseRange (f ∘ e) ↔ DenseRange f := by
  rw [DenseRange, DenseRange, he.range_comp]

namespace TauCeti

/-- A product map into a product of nonempty spaces has dense range exactly when both factors
have. -/
theorem denseRange_prodMap_iff {X Y X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']
    [Nonempty X'] [Nonempty Y'] {f : X → X'} {g : Y → Y'} :
    DenseRange (Prod.map f g) ↔ DenseRange f ∧ DenseRange g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.1.prodMap h.2⟩
  rw [DenseRange, Set.range_prodMap, dense_iff_closure_eq, closure_prod_eq, Set.prod_eq_univ] at h
  exact ⟨dense_iff_closure_eq.2 h.1, dense_iff_closure_eq.2 h.2⟩

end TauCeti
