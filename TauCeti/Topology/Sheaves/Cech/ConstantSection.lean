/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import TauCeti.Topology.Sheaves.Flasque.ConstantSheaf
import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-!
# Constant sections over the intersections of Čech tuples

Let `U : ι → Opens X` be an indexed family of opens of a topological space `X`. In degree `n`, the
Čech complex of a presheaf `P` for `U` (`CategoryTheory.cechComplexFunctor`) has one factor
`P(U (i 0) × ⋯ × U (i n))` for every ordered tuple `i : Fin (n + 1) → ι`, repetitions included,
where the categorical product of opens is their intersection. For the constant sheaf `A_X` with
value `A`, the sections of locally constant `A`-valued functions, each factor receives the
*constant section* map

`A ⟶ A_X(U (i 0) × ⋯ × U (i n))`

(`TauCeti.Topology.cechTupleConstantSection`): the unit of the adjunction between the constant
sheaf functor and global sections (`CategoryTheory.constantSheafAdj`), followed by restriction
from `X` to the tuple intersection. It is the canonical map from `A` to the sheafification of the
constant presheaf (`TauCeti.Topology.cechTupleConstantSection_eq`), so it commutes with every
restriction map between tuple intersections, such as the face maps of the Čech complex and the
maps induced by refinements (`TauCeti.Topology.cechTupleConstantSection_comp_map`, elementwise
`TauCeti.Topology.cechTupleConstantSection_map_apply`).

When the tuple intersection is preconnected, a locally constant function on it is constant, so the
constant section map is a bijection exactly when the intersection is nonempty, for `A` with two
distinct elements (`TauCeti.Topology.cechTupleConstantSection_bijective_iff`). Over the empty
intersection the sections form a single point: the zero module for sheaves of modules. For a
cover whose nonempty finite intersections are connected, such as a good cover, these bijections
are the factorwise comparison between the Čech cochains of the constant sheaf and the `A`-valued
functions on ordered tuples vanishing on the tuples with empty intersection.

## Main declarations

* `TauCeti.Topology.cechTupleConstantSection`: the constant section map over the intersection of
  a tuple.
* `TauCeti.Topology.cechTupleConstantSection_eq`: it is the sheafification map of the constant
  presheaf.
* `TauCeti.Topology.cechTupleConstantSection_comp_map`: it commutes with restriction; its
  elementwise form is `TauCeti.Topology.cechTupleConstantSection_map_apply`.
* `TauCeti.Topology.cechTupleConstantSection_bijective_iff`: over a preconnected tuple
  intersection it is bijective exactly when the intersection is nonempty.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §8 and
  §10 (the Čech complex of a good cover with constant coefficients).
* The Stacks Project, tag 01ED (the Čech complex of a presheaf on an ordered-tuple index).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti

namespace Topology

variable {X : TopCat.{u}} {D : Type*} [Category* D]
  [HasWeakSheafify (Opens.grothendieckTopology X) D]

/-- The constant section map `A ⟶ A_X(U (i 0) × ⋯ × U (i n))` of the constant sheaf `A_X` over the
intersection of the members of a tuple `i` of indices of a family of opens `U`: the unit of the
adjunction between the constant sheaf functor and global sections, followed by restriction from
`X` to the tuple intersection. -/
def cechTupleConstantSection {ι : Type*} (U : ι → Opens X) (A : D) {n : ℕ}
    (i : Fin (n + 1) → ι) :
    A ⟶ ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.obj
      (op (∏ᶜ fun j ↦ U (i j))) :=
  (constantSheafAdj (Opens.grothendieckTopology X) D isTerminalTop).unit.app A ≫
    ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.map
      (isTerminalTop.from (∏ᶜ fun j ↦ U (i j))).op

/-- The constant section map over a tuple intersection is the sheafification map of the constant
presheaf at that open. -/
theorem cechTupleConstantSection_eq {ι : Type*} (U : ι → Opens X) (A : D) {n : ℕ}
    (i : Fin (n + 1) → ι) :
    cechTupleConstantSection U A i =
      (toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app
        (op (∏ᶜ fun j ↦ U (i j))) := by
  rw [cechTupleConstantSection, constantSheafAdj_unit_app, toSheafify_app_const_comp_map]

/-- The constant section maps commute with restriction from one tuple intersection to a smaller
one, for tuples of indices of two possibly different families of opens. This covers the face maps
of a Čech complex and the maps induced by refinements of covers. -/
@[reassoc (attr := simp)]
theorem cechTupleConstantSection_comp_map {ι κ : Type*} (U : ι → Opens X) (V : κ → Opens X)
    (A : D) {m n : ℕ} (i : Fin (m + 1) → ι) (k : Fin (n + 1) → κ)
    (f : op (∏ᶜ fun j ↦ U (i j)) ⟶ op (∏ᶜ fun j ↦ V (k j))) :
    cechTupleConstantSection U A i ≫
        ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.map f =
      cechTupleConstantSection V A k := by
  rw [cechTupleConstantSection_eq, cechTupleConstantSection_eq, toSheafify_app_const_comp_map]

variable {FD : D → D → Type*} {CD : D → Type*} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)]
  [ConcreteCategory D FD]

/-- The elementwise form of `cechTupleConstantSection_comp_map`: restricting the constant section
of `a : A` over one tuple intersection to a smaller one gives the constant section of `a` there. -/
@[simp]
theorem cechTupleConstantSection_map_apply {ι κ : Type*} (U : ι → Opens X) (V : κ → Opens X)
    (A : D) {m n : ℕ} (i : Fin (m + 1) → ι) (k : Fin (n + 1) → κ)
    (f : op (∏ᶜ fun j ↦ U (i j)) ⟶ op (∏ᶜ fun j ↦ V (k j))) (a : ToType A) :
    ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.map f
        (cechTupleConstantSection U A i a) =
      cechTupleConstantSection V A k a := by
  rw [← ConcreteCategory.comp_apply, cechTupleConstantSection_comp_map]

variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective D]
  [(Opens.grothendieckTopology X).HasSheafCompose (forget D)]

/-- Over a preconnected tuple intersection, and for `A` with two distinct elements, the constant
section map is bijective exactly when the intersection is nonempty. -/
theorem cechTupleConstantSection_bijective_iff {ι : Type*} (U : ι → Opens X) (A : D)
    [Nontrivial (ToType A)] {n : ℕ} (i : Fin (n + 1) → ι)
    (hU : IsPreconnected ((∏ᶜ fun j ↦ U (i j) : Opens X) : Set X)) :
    Function.Bijective (cechTupleConstantSection U A i) ↔
      ((∏ᶜ fun j ↦ U (i j) : Opens X) : Set X).Nonempty := by
  rw [cechTupleConstantSection_eq]
  exact bijective_toSheafify_app_const_iff A hU

end Topology

end TauCeti
