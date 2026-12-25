/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.Order.OrderEmbedding

/-!
# Polar coordinates on an annulus

Let `Y` be an interval of `ℝ`, given as a linear order with an order embedding `j : Y ↪o ℝ` with
order-connected range. The annulus `AddCircle ℓ × Y` is mapped to the punctured plane by
`(x, y) ↦ exp (j y) · exp (2πix/ℓ)`, and this map is an embedding when `ℓ ≠ 0`.

## Main definitions

* `TauCeti.polarMap ℓ j`: the map `(x, y) ↦ exp (j y) · exp (2πix/ℓ)`.

## Main results

* `TauCeti.norm_polarMap`: the image of `(x, y)` has modulus `exp (j y)`.
* `TauCeti.isEmbedding_polarMap`: for `ℓ ≠ 0`, the map is an embedding.
-/

public section

open Set Topology

namespace TauCeti

variable {ℓ : ℝ} {Y : Type*} [LinearOrder Y] {j : Y ↪o ℝ}

/-- The map `(x, y) ↦ exp (j y) · exp (2πix/ℓ)` of an annulus to the plane. -/
noncomputable def polarMap (ℓ : ℝ) (j : Y ↪o ℝ) (p : AddCircle ℓ × Y) : ℂ :=
  Real.exp (j p.2) * (AddCircle.toCircle p.1 : ℂ)

theorem polarMap_apply (ℓ : ℝ) (j : Y ↪o ℝ) (p : AddCircle ℓ × Y) :
    polarMap ℓ j p = Real.exp (j p.2) * (AddCircle.toCircle p.1 : ℂ) := (rfl)

/-- The polar map sends the circle at height `y` to the circle of radius `exp (j y)`. -/
@[simp]
theorem norm_polarMap (p : AddCircle ℓ × Y) : ‖polarMap ℓ j p‖ = Real.exp (j p.2) := by
  simp [polarMap]

/-- The polar map takes values in the punctured plane. -/
@[simp]
theorem polarMap_ne_zero (p : AddCircle ℓ × Y) : polarMap ℓ j p ≠ 0 := by
  rw [← norm_pos_iff, norm_polarMap]
  exact Real.exp_pos _

/-- For a nonzero period, the polar map is an embedding of the annulus in the plane. -/
theorem isEmbedding_polarMap [TopologicalSpace Y] [OrderTopology Y] (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) : IsEmbedding (polarMap ℓ j) := by
  have hemb : IsEmbedding j := j.isEmbedding_of_ordConnected hj
  have h1 : IsEmbedding (Prod.map (AddCircle.homeomorphCircle hℓ)
      (Real.expOrderIso.toHomeomorph ∘ j)) :=
    (Homeomorph.isEmbedding _).prodMap ((Homeomorph.isEmbedding _).comp hemb)
  have h2 := (IsEmbedding.subtypeVal.comp (homeomorphUnitSphereProd ℂ).symm.isEmbedding).comp
    (((Circle.homeomorphSphere.prodCongr (Homeomorph.refl _)).isEmbedding).comp h1)
  convert h2 using 1
  ext1 p
  simp [polarMap, AddCircle.homeomorphCircle_apply]

end TauCeti
