/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Prismatic.Category

/-!
# The reduction of a prism

The *reduction* of a prism `(A, I)` is the ring `A ⧸ I`. A map of prisms `f : (A, I) → (B, J)`
carries `I` into `J`, so it induces a ring homomorphism `A ⧸ I → B ⧸ J`. This makes the reduction a
functor from prisms to commutative rings, with a natural surjection from the functor that forgets
the ideal.

## Main definitions

* `TauCeti.Prism.Hom.reductionMap f`: the ring homomorphism `A ⧸ I → B ⧸ J` induced by `f`.
* `TauCeti.PrismCat.reduction`: the reduction as a functor to commutative rings.
* `TauCeti.PrismCat.toReduction`: the natural transformation given by `A → A ⧸ I`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2.
-/

public section

universe u

open CategoryTheory

namespace TauCeti

namespace Prism.Hom

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {R : Prism p C}

/-- The ring homomorphism `A ⧸ I → B ⧸ J` induced by a map of prisms `(A, I) → (B, J)`. -/
def reductionMap (f : Hom P Q) : A ⧸ P.ideal →+* B ⧸ Q.ideal :=
  Ideal.quotientMap Q.ideal f.toRingHom (Ideal.map_le_iff_le_comap.1 f.map_ideal_le)

@[simp]
theorem reductionMap_mk (f : Hom P Q) (x : A) :
    f.reductionMap (Ideal.Quotient.mk P.ideal x) = Ideal.Quotient.mk Q.ideal (f x) :=
  Ideal.quotientMap_mk

/-- The reduction of a map of prisms is compatible with the quotient maps. -/
theorem reductionMap_comp_mk (f : Hom P Q) :
    f.reductionMap.comp (Ideal.Quotient.mk P.ideal) =
      (Ideal.Quotient.mk Q.ideal).comp f.toRingHom :=
  RingHom.ext f.reductionMap_mk

@[simp]
theorem reductionMap_id (P : Prism p A) : (Hom.id P).reductionMap = RingHom.id (A ⧸ P.ideal) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by simp)

@[simp]
theorem reductionMap_comp (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).reductionMap = g.reductionMap.comp f.reductionMap :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by simp)

end Prism.Hom

namespace PrismCat

variable {p : ℕ} [Fact p.Prime] {X Y Z : PrismCat.{u} p}

/-- The reduction of the identity of a prism is the identity. -/
@[simp]
theorem reductionMap_id (X : PrismCat.{u} p) :
    Prism.Hom.reductionMap (𝟙 X) = RingHom.id (X ⧸ X.prism.ideal) :=
  Prism.Hom.reductionMap_id X.prism

/-- The reduction of a composite is the composite of the reductions. -/
@[simp]
theorem reductionMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Prism.Hom.reductionMap (f ≫ g) = (Prism.Hom.reductionMap g).comp (Prism.Hom.reductionMap f) :=
  Prism.Hom.reductionMap_comp g f

/-- The **reduction** `(A, I) ↦ A ⧸ I`, as a functor from prisms to commutative rings. -/
@[expose] def reduction : PrismCat.{u} p ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (X ⧸ X.prism.ideal)
  map f := CommRingCat.ofHom (Prism.Hom.reductionMap f)

@[simp]
theorem reduction_obj (X : PrismCat.{u} p) :
    reduction.obj X = CommRingCat.of (X ⧸ X.prism.ideal) :=
  (rfl)

@[simp]
theorem reduction_map (f : X ⟶ Y) :
    reduction.map f = CommRingCat.ofHom (Prism.Hom.reductionMap f) :=
  (rfl)

/-- The quotient maps `A → A ⧸ I`, as a natural transformation from the functor that forgets the
ideal of a prism to the reduction. -/
@[expose] def toReduction : forgetToCommRingCat (p := p) ⟶ reduction where
  app X := CommRingCat.ofHom (Ideal.Quotient.mk X.prism.ideal)
  naturality _ _ f := congrArg CommRingCat.ofHom (Prism.Hom.reductionMap_comp_mk f).symm

@[simp]
theorem toReduction_app (X : PrismCat.{u} p) :
    toReduction.app X = CommRingCat.ofHom (Ideal.Quotient.mk X.prism.ideal) :=
  (rfl)

end PrismCat

end TauCeti
