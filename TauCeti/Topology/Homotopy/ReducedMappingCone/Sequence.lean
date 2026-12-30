/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Whiskering
public import TauCeti.Topology.Homotopy.ReducedMappingCone.Basic

/-!
# The based Puppe sequence

For a based map `f : X → Y`, its Puppe sequence starts with
`X → Y → C_f → ΣX → ΣY → C_(-Σf) → ...`.
Each block starts with a based map, followed by
the inclusion into its reduced mapping cone and the collapse to the suspension of its source.
The next block starts with the suspension of this map precomposed with reversal of the new
suspension coordinate. This is the sign from the cofiber comparison for the cone inclusion.

The sequence is functorial in commutative squares of based maps. The map on each cone is the
map induced by the suspended square, including the same reversals in the horizontal maps.

## References

* A. Hatcher, *Algebraic Topology*, §4.3, the Puppe sequence of a map.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.BasedTopologicalSpace.reducedMappingCone

/-- Suspend an arrow of based spaces and reverse the suspension coordinate of its source.
On squares, the vertical maps are the ordinary suspensions of the original vertical maps. -/
@[expose]
def signedSuspension : Arrow BasedTopologicalSpace.{u} ⥤ Arrow BasedTopologicalSpace.{u} where
  obj a := Arrow.mk (reducedSuspensionReverse a.left ≫ reducedSuspension.map a.hom)
  map s := Arrow.homMk' (reducedSuspension.map s.left) (reducedSuspension.map s.right) (by
    rw [reducedSuspension_map_comp_reducedSuspensionReverse_assoc, ← Functor.map_comp,
      Arrow.w, Functor.map_comp, Category.assoc])
  map_id _ := Arrow.hom_ext _ _
    (by simpa only [Arrow.homMk'_left, Arrow.id_left, Arrow.mk_left] using
      reducedSuspension.map_id _)
    (by simpa only [Arrow.homMk'_right, Arrow.id_right, Arrow.mk_right] using
      reducedSuspension.map_id _)
  map_comp _ _ := Arrow.hom_ext _ _
    (by simp only [Arrow.homMk'_left, Arrow.comp_left, Functor.map_comp])
    (by simp only [Arrow.homMk'_right, Arrow.comp_right, Functor.map_comp])

@[simp]
theorem signedSuspension_obj_left (a : Arrow BasedTopologicalSpace.{u}) :
    (signedSuspension.obj a).left = reducedSuspension.obj a.left := (rfl)

@[simp]
theorem signedSuspension_obj_right (a : Arrow BasedTopologicalSpace.{u}) :
    (signedSuspension.obj a).right = reducedSuspension.obj a.right := (rfl)

@[simp]
theorem signedSuspension_obj_hom (a : Arrow BasedTopologicalSpace.{u}) :
    (signedSuspension.obj a).hom =
      reducedSuspensionReverse a.left ≫ reducedSuspension.map a.hom := (rfl)

@[simp]
theorem signedSuspension_map_left {a b : Arrow BasedTopologicalSpace.{u}} (s : a ⟶ b) :
    (signedSuspension.map s).left = reducedSuspension.map s.left := (rfl)

@[simp]
theorem signedSuspension_map_right {a b : Arrow BasedTopologicalSpace.{u}} (s : a ⟶ b) :
    (signedSuspension.map s).right = reducedSuspension.map s.right := (rfl)

/-- The terms of the Puppe sequence of a based map. The first block consists of its source,
its target and its reduced mapping cone. Each next block uses the signed suspension. The
definition is exposed so the types of the successive maps compute to these spaces. -/
@[expose]
def puppeTerm : ℕ → Arrow BasedTopologicalSpace.{u} ⥤ BasedTopologicalSpace.{u}
  | 0 => Arrow.leftFunc
  | 1 => Arrow.rightFunc
  | 2 => functor
  | n + 3 => signedSuspension ⋙ puppeTerm n

/-- The maps of the Puppe sequence are the attaching map, inclusion and collapse in each block. -/
def puppeStep : (n : ℕ) → puppeTerm.{u} n ⟶ puppeTerm (n + 1)
  | 0 => Arrow.leftToRight
  | 1 => inclNatTrans
  | 2 =>
    { app := fun a ↦ collapse a.hom
      naturality := fun _ _ s ↦ by
        simpa only [puppeTerm, Functor.comp_obj, Arrow.leftFunc_obj, signedSuspension_obj_left,
          Functor.comp_map, Arrow.leftFunc_map, signedSuspension_map_left, collapseNatTrans_app]
          using! collapseNatTrans.naturality s }
  | n + 3 => Functor.whiskerLeft signedSuspension (puppeStep n)

@[simp]
theorem puppeStep_zero_app (a : Arrow BasedTopologicalSpace.{u}) :
    (puppeStep 0).app a = a.hom := (rfl)

@[simp]
theorem puppeStep_one_app (a : Arrow BasedTopologicalSpace.{u}) :
    (puppeStep 1).app a = incl a.hom := inclNatTrans_app a

@[simp]
theorem puppeStep_two_app (a : Arrow BasedTopologicalSpace.{u}) :
    (puppeStep 2).app a = collapse a.hom := (rfl)

@[simp]
theorem puppeStep_add_three_app (a : Arrow BasedTopologicalSpace.{u}) (n : ℕ) :
    (puppeStep (n + 3)).app a = (puppeStep n).app (signedSuspension.obj a) := (rfl)

/-- The Puppe sequence, functorial in the attaching map. -/
@[expose]
def puppeSequence : Arrow BasedTopologicalSpace.{u} ⥤ ℕ ⥤ BasedTopologicalSpace.{u} where
  obj a := Functor.ofSequence (fun n ↦ (puppeStep n).app a)
  map s := NatTrans.ofSequence (fun n ↦ (puppeTerm n).map s) (fun n ↦ by
    simpa only [Functor.ofSequence_map_homOfLE_succ] using ((puppeStep n).naturality s).symm)
  map_id _ := by ext n; simp [NatTrans.ofSequence]
  map_comp _ _ := by ext n; simp [NatTrans.ofSequence]

@[simp]
theorem puppeSequence_obj_obj (a : Arrow BasedTopologicalSpace.{u}) (n : ℕ) :
    (puppeSequence.obj a).obj n = (puppeTerm n).obj a := (rfl)

@[simp]
theorem puppeSequence_obj_map_succ (a : Arrow BasedTopologicalSpace.{u}) (n : ℕ) :
    (puppeSequence.obj a).map (homOfLE (Nat.le_add_right n 1)) = (puppeStep n).app a :=
  Functor.ofSequence_map_homOfLE_succ _ n

@[simp]
theorem puppeSequence_map_app {a b : Arrow BasedTopologicalSpace.{u}} (s : a ⟶ b) (n : ℕ) :
    (puppeSequence.map s).app n = (puppeTerm n).map s := (rfl)

end TauCeti.BasedTopologicalSpace.reducedMappingCone
