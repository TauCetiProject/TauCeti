/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.Category
public import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Basic
import TauCeti.RingTheory.Perfectoid.Plus
import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Theta.Basic

/-!
# The tilting functor on perfectoid Tate pairs

This file defines the category of Huber pairs `(S, S⁺)` on complete Hausdorff perfectoid Tate rings
and the tilting functor `(S, S⁺) ↦ (S♭, S♭⁺)` on it, and shows that the functor is faithful.
The zero pair is allowed and no perfectoid base field is fixed.

## Main definitions

* `TauCeti.Perfectoid.PairCat p`: the category of Huber pairs on complete Hausdorff perfectoid Tate
  rings, with the morphisms of Huber pairs.
* `TauCeti.Perfectoid.PairCat.tiltFunctor p`: the tilting functor, for a prime `p`.

* `TauCeti.Perfectoid.PairCat.Hom.hom` and `TauCeti.Perfectoid.PairCat.ofHom`: conversions between
  morphisms of `PairCat p` and morphisms of Huber pairs.

## Main results

* `TauCeti.Perfectoid.PairCat.tiltFunctor` is faithful, for a prime `p`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Theorem 3.13.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 6.2.7.
* The bundle of objects and its instances follow `TauCeti.Perfectoid.MarkedUntilt`, and the proof of
  faithfulness follows `TauCeti.Perfectoid.MarkedUntilt.subsingleton_hom`: a morphism is determined
  by its tilt.
-/

public section

open CategoryTheory TauCeti.Huber

universe u

namespace TauCeti

namespace Perfectoid

/-- The category of Huber pairs `(S, S⁺)` on complete Hausdorff perfectoid Tate rings, a full
subcategory of `TauCeti.HuberPairCat`. -/
structure PairCat (p : ℕ) where
  /-- The underlying ring `S`. -/
  carrier : Type u
  /-- The ring structure of `S`. -/
  [commRing : CommRing carrier]
  /-- The uniformity of `S`. -/
  [uniformSpace : UniformSpace carrier]
  /-- The uniformity of `S` is that of its additive group. -/
  [isUniformAddGroup : IsUniformAddGroup carrier]
  /-- The ring operations of `S` are continuous. -/
  [isTopologicalRing : IsTopologicalRing carrier]
  /-- `S` is a Tate ring. -/
  [isTateRing : IsTateRing carrier]
  /-- `S` is complete. -/
  [completeSpace : CompleteSpace carrier]
  /-- `S` is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- `S` is a perfectoid Tate ring. -/
  [isPerfectoidTateRing : IsPerfectoidTateRing p carrier]
  /-- The Huber pair `(S, S⁺)`. -/
  pair : Pair carrier

namespace PairCat

attribute [instance] commRing uniformSpace isUniformAddGroup isTopologicalRing isTateRing
  completeSpace t2Space isPerfectoidTateRing

variable {p : ℕ}

/-- A perfectoid Tate pair `(S, S⁺)` coerces to its ring `S`. -/
instance : CoeSort (PairCat.{u} p) (Type u) :=
  ⟨PairCat.carrier⟩

/-- The underlying object of the category of Huber pairs. -/
-- An `abbrev`, so that the structure of `HuberPairCat` applies to it by reducible unfolding.
abbrev toHuberPairCat (X : PairCat.{u} p) : HuberPairCat.{u} :=
  HuberPairCat.of X.pair

/-- The category structure induced from `TauCeti.HuberPairCat`. -/
instance : Category (PairCat.{u} p) :=
  inferInstanceAs (Category (InducedCategory HuberPairCat.{u} toHuberPairCat))

/-- The concrete category structure induced from `TauCeti.HuberPairCat`. -/
instance : ConcreteCategory (PairCat.{u} p) (fun X Y ↦ Pair.Hom X.pair Y.pair) :=
  inferInstanceAs (ConcreteCategory (InducedCategory HuberPairCat.{u} toHuberPairCat) _)

variable {X Y Z : PairCat.{u} p}

/-- The morphism of Huber pairs underlying a morphism of perfectoid Tate pairs. -/
-- An `abbrev`, so that the lemmas on `ConcreteCategory.hom` apply to it.
abbrev Hom.hom (f : X ⟶ Y) : Pair.Hom X.pair Y.pair :=
  ConcreteCategory.hom f

/-- Regard a morphism of Huber pairs as a morphism of perfectoid Tate pairs. -/
-- An `abbrev`, so that the lemmas on `ConcreteCategory.ofHom` apply to it.
abbrev ofHom (f : Pair.Hom X.pair Y.pair) : X ⟶ Y :=
  ConcreteCategory.ofHom f

/-- Morphisms are equal if their underlying morphisms of Huber pairs are. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : Hom.hom f = Hom.hom g) : f = g :=
  ConcreteCategory.ext h

/-- The underlying morphism of a composite is the composite of the underlying morphisms. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) :=
  (rfl)

/-- The underlying morphism of the identity is the identity. -/
@[simp]
theorem hom_id (X : PairCat.{u} p) : Hom.hom (𝟙 X) = Pair.Hom.id X.pair :=
  (rfl)

/-- `ofHom f` has the underlying morphism `f`. Not `@[simp]`: `ConcreteCategory.hom_ofHom` already
proves it. -/
theorem hom_ofHom (f : Pair.Hom X.pair Y.pair) : Hom.hom (ofHom f) = f :=
  (rfl)

/-- A morphism is recovered from its underlying morphism of Huber pairs. Not `@[simp]`:
`ConcreteCategory.ofHom_hom` already proves it. -/
theorem ofHom_hom (f : X ⟶ Y) : ofHom (Hom.hom f) = f :=
  (rfl)

/-- `ofHom` sends the identity morphism of Huber pairs to the identity. -/
@[simp]
theorem ofHom_id (X : PairCat.{u} p) : ofHom (Pair.Hom.id X.pair) = 𝟙 X :=
  (rfl)

/-- `ofHom` sends a composite of morphisms of Huber pairs to the composite. -/
@[simp]
theorem ofHom_comp (f : Pair.Hom X.pair Y.pair) (g : Pair.Hom Y.pair Z.pair) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  (rfl)

variable [Fact p.Prime]

/-- The ring of a perfectoid Tate pair is uniform. -/
instance (X : PairCat.{u} p) : IsUniform X :=
  IsPerfectoidTateRing.isUniform p

/-- `p` is topologically nilpotent in the ring of a perfectoid Tate pair. -/
instance (X : PairCat.{u} p) : Fact (IsTopologicallyNilpotent (p : X)) :=
  ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩

/-- The tilt of the ring of a perfectoid Tate pair is a Tate ring. -/
instance (X : PairCat.{u} p) : IsTateRing (uniformTilt p X) :=
  (RingHom.id X).isTateRing_uniformTilt (p := p) continuous_id

/-- The tilt of the ring of a perfectoid Tate pair is a perfectoid Tate ring. -/
instance (X : PairCat.{u} p) : IsPerfectoidTateRing p (uniformTilt p X) :=
  (RingHom.id X).isPerfectoidTateRing_uniformTilt (p := p) continuous_id

variable (p) in
/-- **The tilting functor** `(S, S⁺) ↦ (S♭, S♭⁺)` on perfectoid Tate pairs. -/
-- Exposed: the statement of `hom_tiltFunctor_map` needs `(tiltFunctor p).obj X` to unfold to the
-- tilt.
@[expose, simps obj]
noncomputable def tiltFunctor : PairCat.{u} p ⥤ PairCat.{u} p where
  obj X := { carrier := uniformTilt p X, pair := X.pair.tilt (p := p) }
  map f := ofHom ((Hom.hom f).tilt (p := p))
  map_id X := hom_ext (Pair.Hom.tilt_id X.pair)
  map_comp f g := hom_ext (Pair.Hom.tilt_comp (Hom.hom g) (Hom.hom f))

/-- The tilting functor sends a morphism to its tilt. -/
@[simp]
theorem hom_tiltFunctor_map (f : X ⟶ Y) :
    Hom.hom ((tiltFunctor p).map f) = (Hom.hom f).tilt (p := p) :=
  (rfl)

/-- There is at most one morphism to a zero pair. -/
instance subsingleton_hom [Subsingleton Y] : Subsingleton (X ⟶ Y) where
  allEq _ _ := hom_ext (Subsingleton.elim _ _)

/-- A morphism of perfectoid Tate pairs is determined by its tilt: tilting is faithful. -/
instance : (tiltFunctor.{u} p).Faithful where
  map_injective {X Y} f g h := by
    refine hom_ext (Pair.Hom.tilt_injective (p := p)
      (X.pair.isRingOfIntegralElements.exists_natCast_dvd_sub_pow (p := p)) ?_)
    rw [← hom_tiltFunctor_map, h, hom_tiltFunctor_map]

end PairCat

end Perfectoid

end TauCeti
