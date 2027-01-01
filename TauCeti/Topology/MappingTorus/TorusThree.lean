/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Topology.MappingTorus.Refl

/-!
# `T² × S¹ ≃ T³` and the mapping torus of the identity of the two-torus

For the unit circle `S¹ = UnitAddCircle = AddCircle 1` and the two-torus
`T² = UnitAddTorus (Fin 2)`, the product `S¹ × T²` is the three-torus
`T³ = UnitAddTorus (Fin 3)`: prepending the circle coordinate,
`(t, x) ↦ Fin.cons t x`, with inverse `y ↦ (y 0, fun i => y i.succ)`.

Consequently the mapping torus of the identity of the two-torus is the three-torus:
`MappingTorus (Homeomorph.refl (Fin 2 → UnitAddCircle)) ≃ₜ UnitAddTorus (Fin 3)`, by
`MappingTorus.reflHomeomorph`, `Homeomorph.prodComm` and the product homeomorphism. Once the
torus bundle `M_A` of the mapping torus of a linear torus automorphism is available, the case
`A = 1` follows by composing with this homeomorphism.

## Main results

* `TauCeti.torusThreeHomeomorph`: the product homeomorphism
  `UnitAddCircle × UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 3)`.
* `TauCeti.mappingTorusTorusIdentityHomeomorph`:
  `MappingTorus (Homeomorph.refl (Fin 2 → UnitAddCircle)) ≃ₜ UnitAddTorus (Fin 3)`.
-/

public section

noncomputable section

open scoped Topology

namespace TauCeti

/-- **`S¹ × T² ≃ T³`.** The product of the unit circle with the two-torus is the three-torus,
by prepending the circle coordinate: `(t, x) ↦ Fin.cons t x`. -/
def torusThreeHomeomorph :
    UnitAddCircle × UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 3) where
  toFun p := Fin.cons p.1 p.2
  invFun y := (y 0, fun i => y i.succ)
  left_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp
  right_inv y := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ ?_ i
    · change Continuous fun p : UnitAddCircle × UnitAddTorus (Fin 2) => p.1
      exact continuous_fst
    · intro j
      change Continuous fun p : UnitAddCircle × UnitAddTorus (Fin 2) => p.2 j
      exact (continuous_apply j).comp continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · exact continuous_apply (0 : Fin 3)
    · exact continuous_pi fun i : Fin 2 => continuous_apply (i.succ : Fin 3)

/-- The homeomorphism `S¹ × T² ≃ T³` acts by prepending the circle coordinate. -/
theorem torusThreeHomeomorph_apply (t : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    torusThreeHomeomorph (t, x) = Fin.cons t x :=
  by simp [torusThreeHomeomorph]

/-- **The mapping torus of the identity of `T²` is `T³`.** -/
def mappingTorusTorusIdentityHomeomorph :
    MappingTorus (Homeomorph.refl (Fin 2 → UnitAddCircle)) ≃ₜ UnitAddTorus (Fin 3) :=
  (MappingTorus.reflHomeomorph (F := Fin 2 → UnitAddCircle)).trans
    ((Homeomorph.prodComm (Fin 2 → UnitAddCircle) UnitAddCircle).trans torusThreeHomeomorph)

end TauCeti
