/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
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

## Main definitions

* `TauCeti.PrismCat p`: prisms over the prime `p`, with `TauCeti.PrismCat.of`.
* `TauCeti.PrismCat.forgetToCommRingCat`: the faithful forgetful functor to commutative rings.

## Main results

* `TauCeti.PrismCat.hom_ext`: maps with the same underlying ring homomorphism are equal.
* `TauCeti.PrismCat.isIso_iff_bijective`: a map of prisms is an isomorphism exactly when its
  underlying ring homomorphism is bijective.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2.
-/

@[expose] public section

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
def forgetToCommRingCat : PrismCat.{u} p ⥤ CommRingCat.{u} where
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

/-- The inverse of a map of prisms whose underlying ring homomorphism is bijective. It carries
the target ideal into the source ideal by rigidity, `I B = J`. -/
noncomputable def invOfBijective (f : X ⟶ Y) (hf : Function.Bijective (Prism.Hom.toRingHom f)) :
    Y ⟶ X where
  toRingHom := (RingEquiv.ofBijective (Prism.Hom.toRingHom f) hf).symm.toRingHom
  isDeltaMap := ⟨fun y ↦ hf.1 (by
    have h := (RingEquiv.ofBijective (Prism.Hom.toRingHom f) hf).apply_symm_apply
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Prism.Hom.coe_toRingHom,
      RingEquiv.ofBijective_apply] at h ⊢
    rw [h, Prism.Hom.map_delta, h])⟩
  map_ideal_le := by
    rw [← Prism.Hom.map_ideal_eq f, Ideal.map_map]
    refine le_of_eq ?_
    convert Ideal.map_id X.prism.ideal
    ext x
    exact (RingEquiv.ofBijective (Prism.Hom.toRingHom f) hf).symm_apply_apply x

/-- **Isomorphisms of prisms.** A map of prisms is an isomorphism exactly when its underlying ring
homomorphism is bijective. -/
theorem isIso_iff_bijective (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (Prism.Hom.toRingHom f) := by
  refine ⟨fun _ ↦ ?_, fun hf ↦ ⟨invOfBijective f hf, ?_, ?_⟩⟩
  · have : IsIso (forgetToCommRingCat.map f) := inferInstance
    exact (ConcreteCategory.bijective_of_isIso (forgetToCommRingCat.map f) :)
  · ext x
    rw [comp_toRingHom, id_toRingHom, RingHom.comp_apply, RingHom.id_apply]
    exact (RingEquiv.ofBijective (Prism.Hom.toRingHom f) hf).symm_apply_apply x
  · ext y
    rw [comp_toRingHom, id_toRingHom, RingHom.comp_apply, RingHom.id_apply]
    exact (RingEquiv.ofBijective (Prism.Hom.toRingHom f) hf).apply_symm_apply y

end PrismCat

end TauCeti
