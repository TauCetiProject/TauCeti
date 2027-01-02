/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Maps that act on each coordinate of a chart

Let `χ` be a chart with values in a product `∀ i, Y i`. Functions `φ i : Y i → Y i` define the map
`χ.coordMap φ = χ⁻¹ ∘ (φ i)ᵢ ∘ χ`, which applies `φ i` to the coordinate `i`.

Its smoothness and its derivative, for charts of normed spaces, are in
`TauCeti.Analysis.Calculus.CoordinateMap`.

## Main declarations

* `OpenPartialHomeomorph.coordMap`: the map, with its formula `OpenPartialHomeomorph.coordMap_apply`
  and its coordinates `OpenPartialHomeomorph.apply_coordMap`.
* `OpenPartialHomeomorph.injOn_coordMap`: it is injective if the `φ i` are.
-/

public section

noncomputable section

open Function Set

namespace OpenPartialHomeomorph

variable {E ι : Type*} {Y : ι → Type*} [TopologicalSpace E] [∀ i, TopologicalSpace (Y i)]
  {χ : OpenPartialHomeomorph E (∀ i, Y i)} {φ : ∀ i, Y i → Y i} {x : E}

/-- The map which applies `φ i` to the coordinate `i` in the chart `χ`. -/
def coordMap (χ : OpenPartialHomeomorph E (∀ i, Y i)) (φ : ∀ i, Y i → Y i) : E → E :=
  χ.symm ∘ Pi.map φ ∘ χ

theorem coordMap_def (χ : OpenPartialHomeomorph E (∀ i, Y i)) (φ : ∀ i, Y i → Y i) :
    χ.coordMap φ = χ.symm ∘ Pi.map φ ∘ χ := by
  rw [coordMap]

theorem coordMap_apply (χ : OpenPartialHomeomorph E (∀ i, Y i)) (φ : ∀ i, Y i → Y i) (x : E) :
    χ.coordMap φ x = χ.symm fun i => φ i (χ x i) := by
  rfl

/-- If the new coordinates `φ i (χ x i)` are those of a point of the chart, then `χ.coordMap φ x` is
in the source of `χ`. -/
@[simp]
theorem coordMap_mem_source (h : (fun i => φ i (χ x i)) ∈ χ.target) :
    χ.coordMap φ x ∈ χ.source := by
  rw [coordMap_apply]
  exact χ.map_target h

/-- If the new coordinates `φ i (χ x i)` are in the target of `χ`, then they are the coordinates of
`χ.coordMap φ x`. -/
@[simp]
theorem apply_coordMap (h : (fun i => φ i (χ x i)) ∈ χ.target) (i : ι) :
    χ (χ.coordMap φ x) i = φ i (χ x i) := by
  rw [coordMap_apply, χ.right_inv h]

/-- `χ.coordMap φ` fixes the points of the source of `χ` whose coordinates are fixed by the
`φ i`. -/
theorem coordMap_eq_self (hx : x ∈ χ.source) (h : ∀ i, φ i (χ x i) = χ x i) :
    χ.coordMap φ x = x := by
  rw [coordMap_apply, funext h, χ.left_inv hx]

/-- If the `φ i` are injective and their product maps the target of `χ` into itself, then
`χ.coordMap φ` is injective on the source of `χ`. -/
theorem injOn_coordMap (ht : MapsTo (Pi.map φ) χ.target χ.target) (hφ : ∀ i, Injective (φ i)) :
    InjOn (χ.coordMap φ) χ.source := fun x hx y hy h =>
  χ.injOn hx hy <| funext fun i => hφ i <| by
    rw [← apply_coordMap (ht (χ.map_source hx)), h, apply_coordMap (ht (χ.map_source hy))]

end OpenPartialHomeomorph
