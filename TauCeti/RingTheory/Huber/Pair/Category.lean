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
spectrum is a contravariant functor out of this category
(`TauCeti.AdicSpace.spaFunctor`).

## Main definitions

* `TauCeti.HuberPairCat`: the bundled category, with object constructor `HuberPairCat.of`.
* `TauCeti.HuberPairCat.Hom.hom` and `TauCeti.HuberPairCat.ofHom`: conversions between
  categorical morphisms and morphisms of Huber pairs.
* `TauCeti.HuberPairCat.hom_id`, `TauCeti.HuberPairCat.hom_comp`: identity and composition of
  the underlying morphisms of Huber pairs.
* `TauCeti.HuberPairCat.hom_ext`: equality of morphisms from their underlying ring
  homomorphisms.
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

section FunLike

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]

/-- A morphism of Huber pairs is a function `A → B`, through its ring homomorphism. This is the
function type `HuberPairCat` is concrete over. -/
instance Huber.Pair.Hom.instFunLike {S : Pair A} {T : Pair B} : FunLike (Pair.Hom S T) A B where
  coe f := f.toRingHom
  coe_injective _ _ h := Pair.Hom.ext (RingHom.coe_inj h)

instance Huber.Pair.Hom.instRingHomClass {S : Pair A} {T : Pair B} :
    RingHomClass (Pair.Hom S T) A B where
  map_mul f := f.toRingHom.map_mul
  map_one f := f.toRingHom.map_one
  map_add f := f.toRingHom.map_add
  map_zero f := f.toRingHom.map_zero

/-- The function underlying a morphism of Huber pairs is that of its ring homomorphism. -/
theorem Huber.Pair.Hom.coe_toRingHom {S : Pair A} {T : Pair B} (f : Pair.Hom S T) :
    ⇑f.toRingHom = ⇑f := (rfl)

end FunLike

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

/-- Categorical morphisms are equal if their underlying ring homomorphisms agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom.toRingHom = g.hom.toRingHom) : f = g :=
  Hom.ext (Pair.Hom.ext (by exact h))

/-- The functor forgetting the ring of integral elements of a Huber pair. -/
@[expose, simps obj]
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
