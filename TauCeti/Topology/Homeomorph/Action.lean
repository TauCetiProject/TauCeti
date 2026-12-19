/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Points moved by homeomorphisms and by group actions through homeomorphisms

A homeomorphism `e : X ≃ₜ Y` sending `x` to `y` sends no other point to `y`
(`Homeomorph.preimage_singleton_subset_of_apply_eq`), so it induces a map from the local homology
of `X` at `x` to that of `Y` at `y`.

For a monoid homomorphism `φ : G →* (X ≃ₜ X)`, if `g` sends `x` to `x'` and `g'` sends `x'` to
`x''`, then `g' * g` sends `x` to `x''` (`Homeomorph.map_mul_apply_eq`). When `G` is a group,
`g⁻¹` sends `x'` back to `x` (`Homeomorph.map_inv_apply_eq`).
-/

public section

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism sending `x` to `y` sends no other point to `y`. This is stated for the
underlying continuous map, the form in which maps of pairs `(X, X ∖ {x}) → (Y, Y ∖ {y})` take it. -/
theorem preimage_singleton_subset_of_apply_eq {e : X ≃ₜ Y} {x : X} {y : Y} (h : e x = y) :
    ⇑e.toContinuousMap ⁻¹' {y} ⊆ {x} :=
  fun _ hz ↦ e.injective (hz.trans h.symm)

section Monoid

variable {G : Type*} [Monoid G] {φ : G →* (X ≃ₜ X)}

/-- For a monoid acting by homeomorphisms, if `g` sends `x` to `x'` and `g'` sends `x'` to `x''`,
then `g' * g` sends `x` to `x''`. -/
theorem map_mul_apply_eq {g g' : G} {x x' x'' : X} (hg : φ g x = x') (hg' : φ g' x' = x'') :
    φ (g' * g) x = x'' := by
  rw [map_mul, mul_apply, hg, hg']

end Monoid

section Group

variable {G : Type*} [Group G] {φ : G →* (X ≃ₜ X)}

/-- For a group acting by homeomorphisms, if `g` sends `x` to `x'`, then `g⁻¹` sends `x'` to
`x`. -/
theorem map_inv_apply_eq {g : G} {x x' : X} (hg : φ g x = x') : φ g⁻¹ x' = x := by
  rw [← hg, map_inv, inv_apply, symm_apply_apply]

end Group

end Homeomorph
