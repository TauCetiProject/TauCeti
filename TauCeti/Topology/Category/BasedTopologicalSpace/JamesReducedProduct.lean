/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Basic
public import TauCeti.Topology.Category.BasedTopologicalSpace

/-!
# The James reduced product functor on based spaces

The James reduced product `J X` of a based space, based at the empty word, is a functor
`TauCeti.BasedTopologicalSpace.jamesReducedProduct` from based spaces to based spaces. It sends a
based map `f` to the map applying `f` to every letter.

The functor carries pointed-homotopic maps to pointed-homotopic maps, so it descends to the
pointed homotopy category; see the module
`TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.JamesReducedProduct`.

## Main declarations

* `TauCeti.BasedTopologicalSpace.jamesReducedProduct`: the James reduced product functor.
* `TauCeti.BasedTopologicalSpace.jamesReducedProduct_map_apply_mk`: `J f` sends the word
  `x₁ ⋯ xₙ` to `f x₁ ⋯ f xₙ`.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2, p. 224.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.BasedTopologicalSpace

/-- The **James reduced product functor** on based spaces: a based space `(X, x₀)` goes to `J X`,
based at the empty word, and a based map `f` goes to the map applying `f` to every letter. -/
@[expose, implicit_reducible]
def jamesReducedProduct : BasedTopologicalSpace.{u} ⥤ BasedTopologicalSpace.{u} where
  obj X := ⟨JamesReducedProduct X.carrier X.basepoint, 1⟩
  map f := ⟨(JamesReducedProduct.map f.toContinuousMap f.map_basepoint).toContinuousMap,
    map_one (JamesReducedProduct.map f.toContinuousMap f.map_basepoint)⟩
  map_id X := Hom.ext <| by
    simp only [id_eq_hom_id, Hom.toContinuousMap_id, JamesReducedProduct.map_id]
    exact ContinuousMap.ext fun _ ↦ by simp
  map_comp f g := Hom.ext <| by
    simp only [comp_eq_hom_comp, Hom.toContinuousMap_comp]
    rw [JamesReducedProduct.map_comp (hf := f.map_basepoint) (hg := g.map_basepoint)]
    exact ContinuousMap.ext fun _ ↦ by simp

variable {X Y : BasedTopologicalSpace.{u}}

@[simp]
theorem jamesReducedProduct_obj_basepoint (X : BasedTopologicalSpace.{u}) :
    (jamesReducedProduct.obj X).basepoint = (1 : JamesReducedProduct X.carrier X.basepoint) :=
  (rfl)

@[simp]
theorem jamesReducedProduct_map_toContinuousMap (f : X ⟶ Y) :
    (jamesReducedProduct.map f).toContinuousMap =
      (JamesReducedProduct.map f.toContinuousMap f.map_basepoint).toContinuousMap :=
  (rfl)

/-- The map `J f` induced by a based map `f` applies `f` to every letter of a word. -/
@[simp]
theorem jamesReducedProduct_map_apply_mk (f : X ⟶ Y) {n : ℕ} (v : Fin n → X.carrier) :
    DFunLike.coe (F := Hom (jamesReducedProduct.obj X) (jamesReducedProduct.obj Y))
        (jamesReducedProduct.map f) (JamesReducedProduct.mk v) =
      JamesReducedProduct.mk (DFunLike.coe (F := Hom X Y) f ∘ v) :=
  -- The value of `jamesReducedProduct.map f` is that of `JamesReducedProduct.map`, by definition.
  JamesReducedProduct.map_mk _ _ v

/-- The map `J f` induced by a based map `f` sends the one-letter word on `x` to that on `f x`. -/
@[simp]
theorem jamesReducedProduct_map_apply_letter (f : X ⟶ Y) (x : X.carrier) :
    DFunLike.coe (F := Hom (jamesReducedProduct.obj X) (jamesReducedProduct.obj Y))
        (jamesReducedProduct.map f) (JamesReducedProduct.letter x) =
      JamesReducedProduct.letter (DFunLike.coe (F := Hom X Y) f x) :=
  -- The value of `jamesReducedProduct.map f` is that of `JamesReducedProduct.map`, by definition.
  JamesReducedProduct.map_letter _ _ x

end TauCeti.BasedTopologicalSpace
