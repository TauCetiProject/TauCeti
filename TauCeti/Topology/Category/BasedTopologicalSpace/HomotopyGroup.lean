/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import TauCeti.Topology.Category.BasedTopologicalSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Homotopy groups of based spaces as functors

The homotopy group `π_N(X, x₀)` of a based space, indexed as in Mathlib by the type `N` of cube
directions, is a functor of the based space: a based map acts by `HomotopyGroup.mapHom`. It is a
functor to groups when `N` is nonempty (`TauCeti.BasedTopologicalSpace.homotopyGroupFunctor`)
and to commutative groups when `N` has two distinct directions
(`TauCeti.BasedTopologicalSpace.homotopyCommGroupFunctor`). For a finite `N`, a based map whose
underlying map is a weak homotopy equivalence induces isomorphisms of these groups.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1.
-/

public section

noncomputable section

universe u v

open CategoryTheory

namespace TauCeti.BasedTopologicalSpace

variable (N : Type v) [DecidableEq N]

/-- The homotopy group `π_N(X, x₀)` of a based space at its base point, as a functor to groups.
A based map acts by the homomorphism `HomotopyGroup.mapHom` it induces. -/
-- Exposed so that the action of a based map can be stated on elements of the homotopy group:
-- without the body, `(homotopyGroupFunctor N).obj X` is not known to be `HomotopyGroup N _ _`.
@[expose]
def homotopyGroupFunctor [Nonempty N] : BasedTopologicalSpace.{u} ⥤ GrpCat.{max u v} where
  obj X := GrpCat.of (HomotopyGroup N X.carrier X.basepoint)
  map f := GrpCat.ofHom (HomotopyGroup.mapHom f.toContinuousMap f.map_basepoint)
  map_id X := GrpCat.hom_ext <| MonoidHom.ext fun a ↦
    (HomotopyGroup.map_congr (Hom.toContinuousMap_id X) _ rfl a).trans
      (HomotopyGroup.map_id_apply a)
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun a ↦
    (HomotopyGroup.map_congr (Hom.toContinuousMap_comp g f) _ _ a).trans
      (HomotopyGroup.map_comp_apply _ g.map_basepoint _ f.map_basepoint a).symm

/-- The group `π_N(X, x₀)` of a based space is its homotopy group at the base point. -/
@[simp]
theorem homotopyGroupFunctor_obj [Nonempty N] (X : BasedTopologicalSpace.{u}) :
    (homotopyGroupFunctor N).obj X = GrpCat.of (HomotopyGroup N X.carrier X.basepoint) := (rfl)

/-- A based map acts on `π_N` by the map it induces on homotopy groups. -/
@[simp]
theorem homotopyGroupFunctor_map_hom_apply [Nonempty N] {X Y : BasedTopologicalSpace.{u}}
    (f : X ⟶ Y) (a : HomotopyGroup N X.carrier X.basepoint) :
    ((homotopyGroupFunctor N).map f).hom a =
      HomotopyGroup.map f.toContinuousMap f.map_basepoint a := (rfl)

/-- The homotopy group `π_N(X, x₀)` of a based space at its base point, as a functor to commutative
groups when `N` has two distinct directions. -/
-- Exposed for the same reason as `homotopyGroupFunctor`.
@[expose]
def homotopyCommGroupFunctor [Nontrivial N] :
    BasedTopologicalSpace.{u} ⥤ CommGrpCat.{max u v} where
  obj X := CommGrpCat.of (HomotopyGroup N X.carrier X.basepoint)
  map f := CommGrpCat.ofHom (HomotopyGroup.mapHom f.toContinuousMap f.map_basepoint)
  map_id X := CommGrpCat.hom_ext <| MonoidHom.ext fun a ↦
    (HomotopyGroup.map_congr (Hom.toContinuousMap_id X) _ rfl a).trans
      (HomotopyGroup.map_id_apply a)
  map_comp f g := CommGrpCat.hom_ext <| MonoidHom.ext fun a ↦
    (HomotopyGroup.map_congr (Hom.toContinuousMap_comp g f) _ _ a).trans
      (HomotopyGroup.map_comp_apply _ g.map_basepoint _ f.map_basepoint a).symm

/-- The commutative group `π_N(X, x₀)` of a based space is its homotopy group at the base point. -/
@[simp]
theorem homotopyCommGroupFunctor_obj [Nontrivial N] (X : BasedTopologicalSpace.{u}) :
    (homotopyCommGroupFunctor N).obj X =
      CommGrpCat.of (HomotopyGroup N X.carrier X.basepoint) := (rfl)

/-- A based map acts on the commutative group `π_N` by the map it induces on homotopy groups. -/
@[simp]
theorem homotopyCommGroupFunctor_map_hom_apply [Nontrivial N]
    {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) (a : HomotopyGroup N X.carrier X.basepoint) :
    ((homotopyCommGroupFunctor N).map f).hom a =
      HomotopyGroup.map f.toContinuousMap f.map_basepoint a := (rfl)

variable {N}

omit [DecidableEq N] in
/-- A based map whose underlying map is a weak homotopy equivalence induces bijections of the
homotopy groups at the base points, indexed by any finite type of cube directions. -/
theorem bijective_homotopyGroup_map_of_isWeakHomotopyEquivalence [Finite N]
    {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y)
    (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) :
    Function.Bijective (HomotopyGroup.map (N := N) f.toContinuousMap f.map_basepoint) :=
  (HomotopyGroup.bijective_map_congr rfl rfl _).1 (hf.map_bijective N X.basepoint)

/-- **Weak homotopy equivalences induce isomorphisms on `π_N`.** -/
theorem isIso_homotopyGroupFunctor_map_of_isWeakHomotopyEquivalence [Finite N] [Nonempty N]
    {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y)
    (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) :
    IsIso ((homotopyGroupFunctor N).map f) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_homotopyGroup_map_of_isWeakHomotopyEquivalence f hf)

/-- **Weak homotopy equivalences induce isomorphisms on the commutative groups `π_N`.** -/
theorem isIso_homotopyCommGroupFunctor_map_of_isWeakHomotopyEquivalence [Finite N]
    [Nontrivial N] {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y)
    (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) :
    IsIso ((homotopyCommGroupFunctor N).map f) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_homotopyGroup_map_of_isWeakHomotopyEquivalence f hf)

end TauCeti.BasedTopologicalSpace
