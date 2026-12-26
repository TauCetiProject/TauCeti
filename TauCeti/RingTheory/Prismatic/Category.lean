/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Prismatic.Hom

/-!
# The category of prisms

Prisms `(A, I)` and maps of prisms (Bhatt and Scholze, Definition 3.2) form a category
`TauCeti.PrismCat p`, with the identities and composites of `TauCeti.Prism.Hom`. No orientation
is part of an object. Forgetting the `δ`-structure and the ideal is a faithful functor to
commutative rings, so a map of prisms is determined by its underlying ring homomorphism.

A map of prisms is an isomorphism exactly when its underlying ring homomorphism is bijective: the
inverse ring isomorphism commutes with `δ`, and it carries the target ideal into the source ideal
because, by rigidity, the source ideal generates the target ideal.

The bounded prisms form the full subcategory `TauCeti.BoundedPrismCat p`.

## Main definitions

* `TauCeti.PrismCat p`: prisms over the prime `p`, with `TauCeti.PrismCat.of`.
* `TauCeti.PrismCat.forgetToCommRingCat`: the faithful forgetful functor to commutative rings.
* `TauCeti.BoundedPrismCat p`: the category of bounded prisms, with `TauCeti.BoundedPrismCat.of`
  and `TauCeti.BoundedPrismCat.ofHom`.

## Main results

* `TauCeti.PrismCat.hom_ext`: maps with the same underlying ring homomorphism are equal.
* `TauCeti.PrismCat.isIso_iff_bijective`: a map of prisms is an isomorphism exactly when its
  underlying ring homomorphism is bijective.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

/-- The **category of prisms** over the prime `p` (Bhatt and Scholze, Definition 3.2): an object
is a commutative `δ`-ring with a prism structure, and the morphisms are the maps of prisms. -/
structure PrismCat (p : ℕ) [Fact p.Prime] where
  /-- The underlying ring of a prism. -/
  carrier : Type u
  [commRing : CommRing carrier]
  [deltaRing : DeltaRing p carrier]
  /-- The prism structure on the underlying `δ`-ring. -/
  prism : Prism p carrier

namespace PrismCat

variable {p : ℕ} [Fact p.Prime]

attribute [instance] commRing deltaRing

instance : CoeSort (PrismCat.{u} p) (Type u) :=
  ⟨carrier⟩

/-- The object of `PrismCat p` given by a prism structure on a `δ`-ring. -/
abbrev of {A : Type u} [CommRing A] [DeltaRing p A] (P : Prism p A) : PrismCat.{u} p :=
  ⟨A, P⟩

/-- The category of prisms, with the maps of prisms `TauCeti.Prism.Hom` as morphisms. -/
instance instCategory : Category (PrismCat.{u} p) where
  Hom X Y := Prism.Hom X.prism Y.prism
  id X := Prism.Hom.id X.prism
  comp f g := g.comp f
  id_comp := Prism.Hom.comp_id
  comp_id := Prism.Hom.id_comp
  assoc f g h := (Prism.Hom.comp_assoc h g f).symm

variable {X Y Z : PrismCat.{u} p}

/-- Maps of prisms with the same underlying ring homomorphism are equal. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : Prism.Hom.toRingHom f = Prism.Hom.toRingHom g) : f = g :=
  Prism.Hom.ext h

/-- The ring homomorphism underlying the identity of a prism is the identity. -/
@[simp]
theorem id_toRingHom (X : PrismCat.{u} p) : Prism.Hom.toRingHom (𝟙 X) = RingHom.id X :=
  Prism.Hom.id_toRingHom X.prism

/-- The ring homomorphism underlying a composite is the composite. -/
@[simp]
theorem comp_toRingHom (f : X ⟶ Y) (g : Y ⟶ Z) :
    Prism.Hom.toRingHom (f ≫ g) = (Prism.Hom.toRingHom g).comp (Prism.Hom.toRingHom f) :=
  Prism.Hom.comp_toRingHom g f

/-- The forgetful functor from prisms to commutative rings. -/
@[expose] def forgetToCommRingCat : PrismCat.{u} p ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of X
  map f := CommRingCat.ofHom (Prism.Hom.toRingHom f)

@[simp]
theorem forgetToCommRingCat_obj (X : PrismCat.{u} p) :
    forgetToCommRingCat.obj X = CommRingCat.of X :=
  (rfl)

@[simp]
theorem forgetToCommRingCat_map (f : X ⟶ Y) :
    forgetToCommRingCat.map f = CommRingCat.ofHom (Prism.Hom.toRingHom f) :=
  (rfl)

/-- Forgetting to commutative rings is faithful: a map of prisms is determined by its underlying
ring homomorphism. -/
instance faithful_forgetToCommRingCat : (forgetToCommRingCat (p := p)).Faithful where
  map_injective h := hom_ext (congrArg CommRingCat.Hom.hom h)

section invOfBijective

variable (f : X ⟶ Y) (hf : Function.Bijective (Prism.Hom.toRingHom f))

/-- The ring inverse of a bijective map of prisms, after the map, is the identity. -/
private theorem symm_comp_toRingHom :
    (RingEquiv.ofBijective (Prism.Hom.toRingHom f) hf).symm.toRingHom.comp
      (Prism.Hom.toRingHom f) = RingHom.id X :=
  (RingEquiv.ofBijective _ hf).symm_toRingHom_comp_toRingHom

/-- A bijective map of prisms, after its ring inverse, is the identity. -/
private theorem toRingHom_comp_symm :
    (Prism.Hom.toRingHom f).comp
      (RingEquiv.ofBijective (Prism.Hom.toRingHom f) hf).symm.toRingHom = RingHom.id Y :=
  (RingEquiv.ofBijective _ hf).toRingHom_comp_symm_toRingHom

/-- The inverse of a map of prisms whose underlying ring homomorphism is bijective. It carries
the target ideal into the source ideal by rigidity, `I B = J`. -/
noncomputable def invOfBijective : Y ⟶ X where
  toRingHom := (RingEquiv.ofBijective (Prism.Hom.toRingHom f) hf).symm.toRingHom
  isDeltaMap := (f.isDeltaMap.comp_iff_of_surjective hf.2).1 <| by
    rw [symm_comp_toRingHom]
    exact DeltaRing.isDeltaMap_id p X
  map_ideal_le := by
    rw [← Prism.Hom.map_ideal_eq f, Ideal.map_map, symm_comp_toRingHom, Ideal.map_id]

/-- The ring homomorphism underlying `invOfBijective f hf` is the inverse ring isomorphism. -/
@[simp]
theorem invOfBijective_toRingHom :
    Prism.Hom.toRingHom (invOfBijective f hf) =
      (RingEquiv.ofBijective (Prism.Hom.toRingHom f) hf).symm.toRingHom :=
  (rfl)

/-- A bijective map of prisms, followed by its inverse, is the identity. -/
@[simp]
theorem comp_invOfBijective : f ≫ invOfBijective f hf = 𝟙 X :=
  hom_ext (by rw [comp_toRingHom, invOfBijective_toRingHom, id_toRingHom, symm_comp_toRingHom])

/-- The inverse of a bijective map of prisms, followed by the map, is the identity. -/
@[simp]
theorem invOfBijective_comp : invOfBijective f hf ≫ f = 𝟙 Y :=
  hom_ext (by rw [comp_toRingHom, invOfBijective_toRingHom, id_toRingHom, toRingHom_comp_symm])

end invOfBijective

/-- **Isomorphisms of prisms.** A map of prisms is an isomorphism exactly when its underlying ring
homomorphism is bijective. -/
theorem isIso_iff_bijective (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (Prism.Hom.toRingHom f) := by
  refine ⟨fun _ ↦ ?_, fun hf ↦ ⟨invOfBijective f hf, comp_invOfBijective f hf,
    invOfBijective_comp f hf⟩⟩
  rw [← CommRingCat.hom_ofHom (Prism.Hom.toRingHom f), ← forgetToCommRingCat_map]
  exact ConcreteCategory.bijective_of_isIso (forgetToCommRingCat.map f)

end PrismCat

section Bounded

variable (p : ℕ) [Fact p.Prime]

/-- The property of a prism `(A, I)` of being bounded: `A ⧸ I` has bounded `p`-power torsion. -/
@[expose] def PrismCat.isBounded : ObjectProperty (PrismCat.{u} p) :=
  fun X ↦ X.prism.IsBounded

@[simp]
theorem PrismCat.isBounded_iff (X : PrismCat.{u} p) :
    PrismCat.isBounded p X ↔ X.prism.IsBounded :=
  Iff.rfl

/-- The **category of bounded prisms** over the prime `p`, a full subcategory of the category of
prisms. -/
abbrev BoundedPrismCat : Type (u + 1) :=
  (PrismCat.isBounded.{u} p).FullSubcategory

namespace BoundedPrismCat

variable {p}

/-- The bounded prism given by a bounded prism structure on a `δ`-ring. -/
abbrev of {A : Type u} [CommRing A] [DeltaRing p A] (P : Prism p A) (hP : P.IsBounded) :
    BoundedPrismCat.{u} p :=
  ⟨.of P, hP⟩

/-- The map of bounded prisms given by a map of prisms. -/
abbrev ofHom {A B : Type u} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B]
    {P : Prism p A} {Q : Prism p B} {hP : P.IsBounded} {hQ : Q.IsBounded} (f : Prism.Hom P Q) :
    of P hP ⟶ of Q hQ :=
  ObjectProperty.homMk f

end BoundedPrismCat

end Bounded

end TauCeti
