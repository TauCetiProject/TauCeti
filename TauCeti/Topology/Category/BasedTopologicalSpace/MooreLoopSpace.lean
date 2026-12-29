/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace
public import TauCeti.Topology.PathSpace.Moore

/-!
# The Moore loop space functor on based spaces

The Moore loop space `Ωᴹ X` of a based space, based at the constant loop of length zero, is a
functor `TauCeti.BasedTopologicalSpace.mooreLoopSpace` from based spaces to based spaces. It sends a
based map to postcomposition with it.

The functor carries pointed-homotopic maps to pointed-homotopic maps, so it descends to the
pointed homotopy category; see the module
`TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.MooreLoopSpace`.

## Main declarations

* `TauCeti.BasedTopologicalSpace.mooreLoopSpace`: the Moore loop space functor.
* `TauCeti.BasedTopologicalSpace.mooreLoopSpace_map_apply`: its action on maps is
  `TauCeti.MooreLoopSpace.map`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.3 (loop spaces) and
  Section 4.J, p. 470 (Moore loops).
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.BasedTopologicalSpace

/-- The **Moore loop space functor** on based spaces: a based space `(X, x₀)` goes to its Moore loop
space at `x₀`, based at the constant loop of length zero, and a based map goes to postcomposition
with it. -/
@[expose, implicit_reducible]
def mooreLoopSpace : BasedTopologicalSpace.{u} ⥤ BasedTopologicalSpace.{u} where
  obj X := ⟨MooreLoopSpace X.carrier X.basepoint, 1⟩
  map f := ⟨(MooreLoopSpace.map f.toContinuousMap f.map_basepoint).toContinuousMap,
    map_one (MooreLoopSpace.map f.toContinuousMap f.map_basepoint)⟩
  map_id X := Hom.ext <| by
    simp only [id_eq_hom_id, Hom.toContinuousMap_id, MooreLoopSpace.map_id]
    exact ContinuousMap.ext fun _ ↦ by simp
  map_comp f g := Hom.ext <| by
    simp only [comp_eq_hom_comp, Hom.toContinuousMap_comp]
    rw [MooreLoopSpace.map_comp (hf := f.map_basepoint) (hg := g.map_basepoint)]
    exact ContinuousMap.ext fun _ ↦ by simp

variable {X Y : BasedTopologicalSpace.{u}}

@[simp]
theorem mooreLoopSpace_obj_basepoint (X : BasedTopologicalSpace.{u}) :
    (mooreLoopSpace.obj X).basepoint = (1 : MooreLoopSpace X.carrier X.basepoint) :=
  (rfl)

@[simp]
theorem mooreLoopSpace_map_toContinuousMap (f : X ⟶ Y) :
    (mooreLoopSpace.map f).toContinuousMap =
      (MooreLoopSpace.map f.toContinuousMap f.map_basepoint).toContinuousMap :=
  (rfl)

/-- The map of Moore loop spaces induced by a based map `f` sends a Moore loop `γ` to its
postcomposition with `f`. -/
@[simp]
theorem mooreLoopSpace_map_apply (f : X ⟶ Y) (γ : MooreLoopSpace X.carrier X.basepoint) :
    DFunLike.coe (F := Hom (mooreLoopSpace.obj X) (mooreLoopSpace.obj Y))
        (mooreLoopSpace.map f) γ =
      MooreLoopSpace.map f.toContinuousMap f.map_basepoint γ :=
  (rfl)

end TauCeti.BasedTopologicalSpace
