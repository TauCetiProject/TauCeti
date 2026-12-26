/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Prismatic.Bounded
public import TauCeti.RingTheory.Prismatic.Category

/-!
# Relative prisms of an affine algebra

Fix a prism `P = (A,I)` and an `A`-algebra `R`. We use maps in the ring direction. For an
`A/I`-algebra, the opposite of the bounded full subcategory is the underlying category of
the relative affine prismatic site (Bhatt and Scholze, *Prisms and prismatic cohomology*,
Definition 4.1). Keeping the ambient category allows the construction of prismatic envelopes
before establishing boundedness. When `p` is nilpotent in `R`, every object is bounded.

We construct the structure and Hodge–Tate presheaves, reduction, Frobenius, and restriction
along maps of affine algebras. The chosen base map is part of the data even for a nonperfect
base prism.
-/

public noncomputable section

open CategoryTheory

universe u v w

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]

/-- A prism over `P` with a compatible map from `R` to its reduction. -/
structure Relative (P : Prism p A) (R : Type v) [CommRing R] [Algebra A R] where
  /-- The underlying prism. -/
  D : PrismCat.{w} p
  /-- Its structure map over `P`. -/
  base : P.Hom D.prism
  /-- The map defining the point on the affine scheme. -/
  siteMap : R →+* D ⧸ D.prism.ideal
  /-- Compatibility of the two maps from `A` to the reduction. -/
  comm (a : A) : siteMap (algebraMap A R a) = Ideal.Quotient.mk _ (base a)

namespace Relative

variable {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R]

/-- Morphisms preserve the base map and take lifts of elements of `R` to lifts. -/
instance : Category (Relative.{u, v, w} P R) where
  Hom X Y := { f : X.D.prism.Hom Y.D.prism // f.comp X.base = Y.base ∧
    ∀ (r : R) (x : X.D), X.siteMap r = Ideal.Quotient.mk _ x →
      Y.siteMap r = Ideal.Quotient.mk _ (f x) }
  id X := ⟨Hom.id _, Hom.id_comp _, fun _ _ h ↦ by rw [Hom.id_apply, h]⟩
  comp f g := ⟨g.val.comp f.val, by rw [Hom.comp_assoc, f.property.1, g.property.1],
    fun r x h ↦ by rw [Hom.comp_apply]; exact g.property.2 r _ (f.property.2 r x h)⟩
  id_comp f := Subtype.ext (Hom.comp_id f.val)
  comp_id f := Subtype.ext (Hom.id_comp f.val)
  assoc f g h := Subtype.ext (Hom.comp_assoc h.val g.val f.val).symm

variable {X Y Z : Relative.{u, v, w} P R}

/-- The underlying map of prisms. -/
abbrev hom (f : X ⟶ Y) : X.D.prism.Hom Y.D.prism := f.val

@[simp]
theorem hom_id (X : Relative P R) : hom (𝟙 X) = Hom.id _ := rfl

@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : hom (f ≫ g) = (hom g).comp (hom f) := rfl

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : hom f = hom g) : f = g := Subtype.ext h

@[simp]
theorem hom_comp_base (f : X ⟶ Y) : (hom f).comp X.base = Y.base := f.property.1

@[simp]
theorem hom_base (f : X ⟶ Y) (a : A) : hom f (X.base a) = Y.base a := by
  rw [← Hom.comp_apply, hom_comp_base]

/-- The possible values in `X` of a lift of `r`. -/
abbrev Lifts (X : Relative P R) (r : R) :=
  { x : X.D // X.siteMap r = Ideal.Quotient.mk _ x }

instance (X : Relative P R) (r : R) : Nonempty (X.Lifts r) := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X.siteMap r)
  exact ⟨⟨x, hx.symm⟩⟩

/-- Transport a lift along a morphism of relative prisms. -/
@[expose] def mapLift (f : X ⟶ Y) {r : R} (x : X.Lifts r) : Y.Lifts r :=
  ⟨hom f x.val, f.property.2 _ _ x.property⟩

@[simp]
theorem mapLift_id {r : R} (x : X.Lifts r) : mapLift (𝟙 X) x = x :=
  Subtype.ext (Hom.id_apply _ _)

@[simp]
theorem mapLift_comp (f : X ⟶ Y) (g : Y ⟶ Z) {r : R} (x : X.Lifts r) :
    mapLift (f ≫ g) x = mapLift g (mapLift f x) :=
  Subtype.ext (Hom.comp_apply _ _ _)

variable (P R)

/-- Boundedness as a property of relative prisms. -/
@[expose] def bounded : ObjectProperty (Relative.{u, v, w} P R) := fun X ↦ X.D.prism.IsBounded

/-- The opposite of the underlying category of the bounded relative affine prismatic site. -/
abbrev Bounded := (bounded.{u, v, w} P R).FullSubcategory

/-- Forget the maps from `P` and `R`. -/
@[expose] def forget : Relative.{u, v, w} P R ⥤ PrismCat.{w} p where
  obj X := X.D
  map f := hom f

instance : (forget P R).Faithful where
  map_injective h := hom_ext h

/-- The structure presheaf on affine prisms. -/
@[expose] def structurePresheaf : Relative.{u, v, w} P R ⥤ CommRingCat.{w} :=
  forget P R ⋙ PrismCat.forgetToCommRingCat

/-- The Hodge–Tate structure presheaf. -/
@[expose] def reductionPresheaf : Relative.{u, v, w} P R ⥤ CommRingCat.{w} where
  obj X := CommRingCat.of (X.D ⧸ X.D.prism.ideal)
  map {X Y} f := CommRingCat.ofHom (Ideal.quotientMap Y.D.prism.ideal (hom f).toRingHom
    (Ideal.map_le_iff_le_comap.mp (hom f).map_ideal_le))
  map_id X := by
    ext x
    exact congrArg (Ideal.Quotient.mk _) (Hom.id_apply X.D.prism x)
  map_comp f g := by
    ext x
    exact congrArg (Ideal.Quotient.mk _) (Hom.comp_apply (hom g) (hom f) x)

/-- Reduction modulo the prism ideal. -/
@[expose] def reduction : structurePresheaf.{u, v, w} P R ⟶ reductionPresheaf P R where
  app X := CommRingCat.ofHom (Ideal.Quotient.mk X.D.prism.ideal)
  naturality _ _ _ := rfl

/-- Frobenius on the structure presheaf, natural by compatibility of prism maps with `δ`. -/
@[expose] def frobenius : structurePresheaf.{u, v, w} P R ⟶ structurePresheaf P R where
  app X := CommRingCat.ofHom (DeltaRing.frobenius p X.D)
  naturality _ _ f := CommRingCat.hom_ext (hom f).comp_frobenius.symm

variable {P R}

@[simp]
theorem reductionPresheaf_map_siteMap (f : X ⟶ Y) (r : R) :
    (reductionPresheaf P R).map f (X.siteMap r) = Y.siteMap r := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X.siteMap r)
  rw [← hx, f.property.2 r x hx.symm]
  rfl

/-- Over a ring in which `p` is nilpotent, the whole reduction is killed by a fixed power of
`p`. In particular the boundedness condition imposes no restriction. -/
theorem bounded_of_isNilpotent (X : Relative P R) (hp : IsNilpotent (p : R)) : bounded P R X := by
  obtain ⟨n, hn⟩ := hp
  refine X.D.prism.isBounded_iff_exists_forall_pow_mul_mem.mpr ⟨n, fun _ x _ ↦ ?_⟩
  apply Ideal.mul_mem_right
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_natCast, ← map_natCast X.siteMap,
    ← map_pow, hn, map_zero]

variable (P) {S : Type*} [CommRing S] [Algebra A S]

/-- Restrict a prism over `S` along an `A`-algebra map `R → S`. -/
@[expose] def restrict (f : R →ₐ[A] S) : Relative.{u, _, w} P S ⥤ Relative.{u, v, w} P R where
  obj X := ⟨X.D, X.base, X.siteMap.comp f.toRingHom, fun a ↦ by
    change X.siteMap (f (algebraMap A R a)) = _
    rw [f.commutes, X.comm]⟩
  map g := ⟨g.val, g.property.1, fun r ↦ g.property.2 (f r)⟩

/-- The base prism as a relative object for its own reduction. -/
@[expose] def baseObject : Relative.{u, u, u} P (A ⧸ P.ideal) where
  D := PrismCat.of P
  base := Hom.id P
  siteMap := RingHom.id _
  comm a := by rw [Hom.id_apply]; rfl

/-- The base prism is initial over its own reduction. -/
def baseIsInitial : Limits.IsInitial (baseObject P) :=
  Limits.IsInitial.ofUniqueHom
    (fun X ↦ ⟨X.base, Hom.comp_id _, fun r x h ↦
      (congrArg X.siteMap (show r = Ideal.Quotient.mk P.ideal x from h)).trans (X.comm x)⟩)
    (fun _ f ↦ hom_ext ((Hom.comp_id (hom f)).symm.trans (hom_comp_base f)))

/-- For a bounded base, the same initial object belongs to the bounded site. -/
def boundedBaseIsInitial (h : P.IsBounded) :
    Limits.IsInitial (⟨baseObject P, h⟩ : Bounded P (A ⧸ P.ideal)) :=
  Limits.IsInitial.ofUniqueHom
    (fun X ↦ ObjectProperty.homMk ((baseIsInitial P).to X.obj))
    (fun _ f ↦ ObjectProperty.hom_ext _ ((baseIsInitial P).hom_ext f.hom _))

end Relative

end TauCeti.Prism
