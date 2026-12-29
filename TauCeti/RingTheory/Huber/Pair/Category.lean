/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.Topology.Category.TopCommRingCat.CompleteSeparated.Basic

/-!
# The category of Huber pairs

`TauCeti.HuberPairCat` bundles Huber pairs `(A, A⁺)` with the morphisms
`TauCeti.Huber.Pair.Hom`: continuous ring homomorphisms carrying `A⁺` into `B⁺`. The adic
spectrum is a contravariant functor out of the full subcategory of sheafy Huber pairs
(`TauCeti.HuberPairCat.isSheafy`, `TauCeti.AdicSpace.spaFunctor`).

## Main definitions

* `TauCeti.HuberPairCat`: the bundled category, with object constructor `HuberPairCat.of`.
* `TauCeti.HuberPairCat.Hom.hom` and `TauCeti.HuberPairCat.ofHom`: conversions between
  categorical morphisms and morphisms of Huber pairs.
* `TauCeti.HuberPairCat.toPowerBounded`: the morphism from a pair to its power-bounded pair.
* `TauCeti.HuberPairCat.hom_id`, `TauCeti.HuberPairCat.hom_comp`: identity and composition of
  the underlying morphisms of Huber pairs.
* `TauCeti.HuberPairCat.hom_ext`: equality of morphisms from their underlying ring
  homomorphisms.
* `TauCeti.HuberPairCat.plusEquiv`: an isomorphism of Huber pairs induces a ring equivalence
  of their rings of integral elements. The underlying map is the restriction
  (`TauCeti.HuberPairCat.plusEquiv_toRingHom`). The ambient values in both directions are
  given by `TauCeti.HuberPairCat.coe_plusEquiv_apply` and
  `TauCeti.HuberPairCat.coe_plusEquiv_symm_apply`. This construction preserves identities
  and composition (`TauCeti.HuberPairCat.plusEquiv_refl`, `TauCeti.HuberPairCat.plusEquiv_trans`).
* `TauCeti.HuberPairCat.toTopCommRingCat`: the functor forgetting the ring of integral
  elements.
* `TauCeti.HuberPairCat.isCompleteSeparated`: the Huber pairs whose ring is complete and
  Hausdorff, in the sense of `TauCeti.TopCommRingCat.IsCompleteSeparated`.
* `TauCeti.HuberPairCat.uniformSpace`, `TauCeti.HuberPairCat.isUniformAddGroup`: the group
  uniformity of the topology on every object, as `scoped` instances, for which
  `TauCeti.HuberPairCat.completeSpace_of_isCompleteSeparated` gives completeness.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

open Huber

/-- The category of Huber pairs: a Huber ring `A` with a ring of integral elements `A⁺`. -/
structure HuberPairCat where
  /-- The underlying Huber ring. -/
  carrier : Type u
  /-- The ring structure. -/
  [commRing : CommRing carrier]
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The ring operations are continuous. -/
  [isTopologicalRing : IsTopologicalRing carrier]
  /-- The topological ring is a Huber ring. -/
  [isHuberRing : IsHuberRing carrier]
  /-- The ring of integral elements. -/
  pair : Pair carrier

attribute [instance] HuberPairCat.commRing HuberPairCat.topologicalSpace
  HuberPairCat.isTopologicalRing HuberPairCat.isHuberRing

instance : CoeSort HuberPairCat.{u} (Type u) :=
  ⟨HuberPairCat.carrier⟩

namespace HuberPairCat

/-- Bundle a Huber pair. -/
abbrev of {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    (S : Pair A) : HuberPairCat.{u} :=
  ⟨A, S⟩

/-- A morphism of bundled Huber pairs. -/
@[ext]
structure Hom (X Y : HuberPairCat.{u}) where
  /-- The underlying morphism of Huber pairs. Use `Hom.hom` to access it. -/
  hom' : Pair.Hom X.pair Y.pair

instance : Category HuberPairCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨Pair.Hom.id X.pair⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory HuberPairCat.{u} (fun X Y ↦ Pair.Hom X.pair Y.pair) where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply x := congrArg (fun φ : _ →+* _ ↦ φ x) (Pair.Hom.toRingHom_id _)
  comp_apply f g x := congrArg (fun φ : _ →+* _ ↦ φ x) (Pair.Hom.toRingHom_comp g.hom' f.hom')

variable {X Y Z : HuberPairCat.{u}}

/-- The morphism of Huber pairs underlying a categorical morphism. -/
abbrev Hom.hom (f : X ⟶ Y) : Pair.Hom X.pair Y.pair := ConcreteCategory.hom f

/-- Regard a morphism of Huber pairs as a categorical morphism. -/
abbrev ofHom {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {S : Pair A} {T : Pair B} (f : Pair.Hom S T) : of S ⟶ of T :=
  ConcreteCategory.ofHom (C := HuberPairCat) f

/-- The identity on the underlying ring gives a map from `(A, A⁺)` to `(A, A°)`.
For a covariant functor `Y`, this induces restriction from `Y(A, A⁺)` to `Y(A, A°)`. -/
def toPowerBounded (S : HuberPairCat.{u}) : S ⟶ of (Pair.powerBounded S) :=
  ofHom (Pair.Hom.ofLE (by
    rw [Pair.powerBounded_plus]
    exact S.pair.isRingOfIntegralElements.le_powerBoundedSubring))

/-- The map to the power-bounded pair induces the identity on the underlying ring. -/
@[simp]
theorem toRingHom_toPowerBounded (S : HuberPairCat.{u}) :
    S.toPowerBounded.hom.toRingHom = RingHom.id S :=
  Pair.Hom.toRingHom_ofLE _

/-- The underlying morphism of the identity is the identity morphism of Huber pairs. -/
@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = Pair.Hom.id X.pair := (rfl)

/-- The underlying morphism of a composite is the composite of the underlying morphisms. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := (rfl)

/-- Constructing a categorical morphism preserves its underlying morphism of Huber pairs. Not
`@[simp]`: `ConcreteCategory.hom_ofHom` already proves it. -/
theorem hom_ofHom {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {S : Pair A} {T : Pair B} (f : Pair.Hom S T) : (ofHom f).hom = f := (rfl)

/-- A categorical morphism is recovered from its underlying morphism of Huber pairs. Not
`@[simp]`: `ConcreteCategory.ofHom_hom` already proves it. -/
theorem ofHom_hom (f : X ⟶ Y) : ofHom (S := X.pair) (T := Y.pair) f.hom = f := (rfl)

/-- Converting a composite of morphisms of Huber pairs gives the composite categorical morphism. -/
@[simp]
theorem ofHom_comp {A B C : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    {S : Pair A} {T : Pair B} {U : Pair C} (f : Pair.Hom S T) (g : Pair.Hom T U) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  (rfl)

/-- Converting the identity morphism of Huber pairs gives the identity categorical morphism. -/
@[simp]
theorem ofHom_id {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] (S : Pair A) : ofHom (Pair.Hom.id S) = 𝟙 (of S) :=
  (rfl)

/-- `ofHom` is injective. -/
@[simp]
theorem ofHom_inj {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {S : Pair A} {T : Pair B} {f g : Pair.Hom S T} : ofHom f = ofHom g ↔ f = g :=
  ⟨congrArg Hom.hom, congrArg ofHom⟩

/-- A square of converted morphisms of Huber pairs commutes exactly when the square of morphisms
of Huber pairs does. -/
theorem ofHom_comp_eq_ofHom_comp_iff {A B C E : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsHuberRing E]
    {S : Pair A} {T : Pair B} {U : Pair C} {W : Pair E} {f : Pair.Hom S T} {g : Pair.Hom S U}
    {i : Pair.Hom T W} {j : Pair.Hom U W} :
    ofHom f ≫ ofHom i = ofHom g ≫ ofHom j ↔ i.comp f = j.comp g := by
  rw [← ofHom_comp, ← ofHom_comp, ofHom_inj]

/-- Categorical morphisms are equal if their underlying ring homomorphisms agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom.toRingHom = g.hom.toRingHom) : f = g :=
  Hom.ext (Pair.Hom.ext h)

/-- The ring equivalence on integral elements induced by an isomorphism of Huber pairs. -/
def plusEquiv (e : X ≅ Y) : X.pair.plus ≃+* Y.pair.plus :=
  { e.hom.hom.toRingHom.restrict _ _ e.hom.hom.map_mem_plus with
    invFun := e.inv.hom.toRingHom.restrict _ _ e.inv.hom.map_mem_plus
    left_inv := fun a ↦ Subtype.ext (Iso.hom_inv_id_apply e (a : X) :)
    right_inv := fun a ↦ Subtype.ext (Iso.inv_hom_id_apply e (a : Y) :) }

/-- The underlying ring homomorphism of `plusEquiv e` is the restriction of `e.hom`. -/
theorem plusEquiv_toRingHom (e : X ≅ Y) :
    (plusEquiv e).toRingHom = e.hom.hom.toRingHom.restrict _ _ e.hom.hom.map_mem_plus :=
  (rfl)

/-- On the ambient ring, `plusEquiv e` acts by the underlying map of `e.hom`. -/
@[simp]
theorem coe_plusEquiv_apply (e : X ≅ Y) (a : X.pair.plus) :
    (plusEquiv e a : Y) = e.hom.hom.toRingHom a :=
  (rfl)

/-- On the ambient ring, the inverse of `plusEquiv e` acts by the underlying map of `e.inv`. -/
@[simp]
theorem coe_plusEquiv_symm_apply (e : X ≅ Y) (a : Y.pair.plus) :
    ((plusEquiv e).symm a : X) = e.inv.hom.toRingHom a :=
  (rfl)

/-- The identity isomorphism induces the identity on the plus ring. -/
@[simp]
theorem plusEquiv_refl (X : HuberPairCat.{u}) :
    plusEquiv (Iso.refl X) = RingEquiv.refl X.pair.plus := by
  exact RingEquiv.ext fun a ↦ Subtype.ext (ConcreteCategory.id_apply (a : X) :)

/-- The equivalence on plus rings respects composition. -/
theorem plusEquiv_trans (e : X ≅ Y) (f : Y ≅ Z) :
    plusEquiv (e.trans f) = (plusEquiv e).trans (plusEquiv f) := by
  exact RingEquiv.ext fun a ↦ Subtype.ext (ConcreteCategory.comp_apply e.hom f.hom (a : X) :)

/-- The functor forgetting the ring of integral elements of a Huber pair. -/
@[expose, simps obj map]
def toTopCommRingCat : HuberPairCat.{u} ⥤ TopCommRingCat.{u} where
  obj X := TopCommRingCat.of X
  map f := ⟨f.hom.toRingHom, f.hom.continuous_toRingHom⟩

/-- The Huber pairs whose ring is complete and Hausdorff for the group uniformity of its
topology. -/
abbrev isCompleteSeparated : ObjectProperty HuberPairCat.{u} :=
  TopCommRingCat.isCompleteSeparated.inverseImage toTopCommRingCat

/-- The group uniformity of the topology, on every object: the uniformity for which
`isCompleteSeparated` asks completeness. It is `scoped`, as for
`TauCeti.TopCommRingCat.uniformSpace`. -/
noncomputable scoped instance uniformSpace (X : HuberPairCat.{u}) : UniformSpace X :=
  IsTopologicalAddGroup.rightUniformSpace X

/-- The group uniformity of `uniformSpace` is a uniformity of additive groups. -/
scoped instance isUniformAddGroup (X : HuberPairCat.{u}) : IsUniformAddGroup X :=
  isUniformAddGroup_of_addCommGroup

/-- A complete separated Huber pair is complete for the group uniformity of its topology. -/
theorem completeSpace_of_isCompleteSeparated {X : HuberPairCat.{u}}
    (hX : isCompleteSeparated X) : CompleteSpace X :=
  ((TopCommRingCat.isCompleteSeparated_iff _).mp hX).completeSpace

/-- A complete separated Huber pair is separated. -/
theorem t0Space_of_isCompleteSeparated {X : HuberPairCat.{u}} (hX : isCompleteSeparated X) :
    T0Space X :=
  ((TopCommRingCat.isCompleteSeparated_iff _).mp hX).t0Space

end HuberPairCat

end TauCeti
