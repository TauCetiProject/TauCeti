/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.RingTheory.Ideal.Prod
public import TauCeti.RingTheory.DeltaRing.Prod
public import TauCeti.RingTheory.Prismatic.Category
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Prod
import TauCeti.RingTheory.PicardGroup.Prod
import TauCeti.RingTheory.Prismatic.Bounded

/-!
# The product of two prisms

For prisms `(A, I)` and `(B, J)` over `p`, the product ring `A × B` with its coordinatewise
`δ`-structure and the ideal `I × J` is a prism `(A × B, I × J)`, and it is the product in the
category of prisms. It is bounded exactly when `(A, I)` and `(B, J)` are, and then it is also the
product in the category of bounded prisms.

The targets of the two projections are different rings. In the category of prisms the projections
are therefore also given as a family of maps to the members of a family of prisms `X` indexed by
`Bool`. Flatness of the projections is in `TauCeti.RingTheory.Prismatic.Flat.Prod`.

## Main definitions

* `TauCeti.Prism.prod P Q`: the product of two prisms.
* `TauCeti.Prism.Hom.fst`, `TauCeti.Prism.Hom.snd`, `TauCeti.Prism.Hom.prod`: the projections and
  the map into a product.
* `TauCeti.PrismCat.prodFan`, `TauCeti.PrismCat.prodFanIsLimit`: the product as a limit cone in the
  category of prisms.
* `TauCeti.PrismCat.prodProj X`: the two projections from the product of `X true` and `X false`.
* `TauCeti.BoundedPrismCat.prod X Y`, `TauCeti.BoundedPrismCat.prodProj X Y`: the product of two
  bounded prisms and its two projections.
* `TauCeti.BoundedPrismCat.prodFan`, `TauCeti.BoundedPrismCat.prodFanIsLimit`: the product as a
  limit cone in the category of bounded prisms.

## Main results

* `TauCeti.Prism.isBounded_prod_iff`: boundedness of a product.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace Prism

open DeltaRing

section Prod

variable {A B : Type*} [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B] (P : Prism p A)
  (Q : Prism p B)

/-- The **product** `(A × B, I × J)` of two prisms `(A, I)` and `(B, J)`. -/
def prod : Prism p (A × B) where
  ideal := P.ideal.prod Q.ideal
  invertible := Ideal.invertible_prod _ _
  isDerivedComplete := (P.isDerivedComplete.idealProd Q.isDerivedComplete).of_le <|
    sup_le ((Ideal.span_singleton_le_iff_mem _).2
      ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self _),
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)⟩)
      (Ideal.prod_mono le_sup_right le_sup_right)
  natCast_mem_sup := by
    have hf : (RingHom.fst A B).comp (frobenius p (A × B)) =
        (frobenius p A).comp (RingHom.fst A B) := isDeltaMap_fst.comp_frobenius
    have hs : (RingHom.snd A B).comp (frobenius p (A × B)) =
        (frobenius p B).comp (RingHom.snd A B) := isDeltaMap_snd.comp_frobenius
    rw [Ideal.ideal_prod_eq (_ ⊔ _), Ideal.map_sup, Ideal.map_sup, Ideal.map_map, Ideal.map_map,
      hf, hs, ← Ideal.map_map, ← Ideal.map_map, Ideal.map_fst_prod, Ideal.map_snd_prod]
    exact ⟨P.natCast_mem_sup, Q.natCast_mem_sup⟩

/-- The ideal of the product of `(A, I)` and `(B, J)` is `I × J`. -/
@[simp]
theorem prod_ideal : (P.prod Q).ideal = P.ideal.prod Q.ideal :=
  (rfl)

variable {P Q}

/-- The product of two prisms is bounded exactly when both prisms are. -/
theorem isBounded_prod_iff : (P.prod Q).IsBounded ↔ P.IsBounded ∧ Q.IsBounded := by
  simp only [isBounded_iff_exists_forall_pow_mul_mem, prod_ideal, Ideal.mem_prod, Prod.forall,
    Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd, Prod.fst_natCast, Prod.snd_natCast]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k, fun m x hx ↦ (hk m x 0 ⟨hx, by simp⟩).1⟩,
    ⟨k, fun m y hy ↦ (hk m 0 y ⟨by simp, hy⟩).2⟩⟩, fun ⟨⟨k, hk⟩, l, hl⟩ ↦ ⟨k + l, ?_⟩⟩
  refine fun m x y h ↦ ⟨?_, ?_⟩
  · rw [add_comm, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hk m x h.1)
  · rw [pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hl m y h.2)

/-- The product of two bounded prisms is bounded. -/
theorem IsBounded.prod (hP : P.IsBounded) (hQ : Q.IsBounded) : (P.prod Q).IsBounded :=
  isBounded_prod_iff.2 ⟨hP, hQ⟩

namespace Hom

variable (P Q)

/-- The projection of a product of prisms to the first factor. -/
def fst : Hom (P.prod Q) P where
  toRingHom := RingHom.fst A B
  isDeltaMap := isDeltaMap_fst
  map_ideal_le := by rw [prod_ideal, Ideal.map_fst_prod]

/-- The projection of a product of prisms to the second factor. -/
def snd : Hom (P.prod Q) Q where
  toRingHom := RingHom.snd A B
  isDeltaMap := isDeltaMap_snd
  map_ideal_le := by rw [prod_ideal, Ideal.map_snd_prod]

@[simp]
theorem fst_toRingHom : (fst P Q).toRingHom = RingHom.fst A B :=
  (rfl)

@[simp]
theorem snd_toRingHom : (snd P Q).toRingHom = RingHom.snd A B :=
  (rfl)

@[simp]
theorem fst_apply (x : A × B) : fst P Q x = x.1 :=
  (rfl)

@[simp]
theorem snd_apply (x : A × B) : snd P Q x = x.2 :=
  (rfl)

variable {P Q} {C : Type*} [CommRing C] [DeltaRing p C] {R : Prism p C}

/-- The map of prisms into a product with given components. -/
protected def prod (f : Hom R P) (g : Hom R Q) : Hom R (P.prod Q) where
  toRingHom := f.toRingHom.prod g.toRingHom
  isDeltaMap := f.isDeltaMap.prod g.isDeltaMap
  map_ideal_le := Ideal.map_le_iff_le_comap.2 fun _ hx ↦ ⟨f.map_mem hx, g.map_mem hx⟩

@[simp]
theorem prod_toRingHom (f : Hom R P) (g : Hom R Q) :
    (f.prod g).toRingHom = f.toRingHom.prod g.toRingHom :=
  (rfl)

@[simp]
theorem prod_apply (f : Hom R P) (g : Hom R Q) (x : C) : f.prod g x = (f x, g x) :=
  (rfl)

@[simp]
theorem fst_comp_prod (f : Hom R P) (g : Hom R Q) : (fst P Q).comp (f.prod g) = f :=
  Hom.ext (by simp)

@[simp]
theorem snd_comp_prod (f : Hom R P) (g : Hom R Q) : (snd P Q).comp (f.prod g) = g :=
  Hom.ext (by simp)

/-- A map of prisms into a product is determined by its two components. -/
theorem prod_ext {f g : Hom R (P.prod Q)} (h₁ : (fst P Q).comp f = (fst P Q).comp g)
    (h₂ : (snd P Q).comp f = (snd P Q).comp g) : f = g := by
  refine Hom.ext (RingHom.ext fun x ↦ Prod.ext ?_ ?_)
  · simpa using congr($h₁ x)
  · simpa using congr($h₂ x)

end Hom

end Prod

end Prism

namespace PrismCat

section Fan

variable (X Y : PrismCat.{u} p)

/-- The binary fan formed by the product of two prisms and its two projections. -/
abbrev prodFan : BinaryFan X Y :=
  BinaryFan.mk (P := of (X.prism.prod Y.prism)) (Prism.Hom.fst X.prism Y.prism)
    (Prism.Hom.snd X.prism Y.prism)

/-- The product of two prisms, with its two projections, is their product in the category of
prisms. -/
def prodFanIsLimit : IsLimit (prodFan X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ Prism.Hom.prod f g) (fun f g ↦ Prism.Hom.fst_comp_prod f g)
    (fun f g ↦ Prism.Hom.snd_comp_prod f g) fun f g _ h₁ h₂ ↦
      Prism.Hom.prod_ext (h₁.trans (Prism.Hom.fst_comp_prod f g).symm)
        (h₂.trans (Prism.Hom.snd_comp_prod f g).symm)

/-- The lift into the product of two prisms is the map of prisms with the two given components. -/
@[simp]
theorem prodFanIsLimit_lift (s : BinaryFan X Y) :
    (prodFanIsLimit X Y).lift s = Prism.Hom.prod s.fst s.snd :=
  (rfl)

end Fan

variable (X : Bool → PrismCat.{u} p)

/-- The two projections out of the product of the prisms `X true` and `X false`, as a family indexed
by `Bool`. -/
abbrev prodProj : ∀ b, of ((X true).prism.prod (X false).prism) ⟶ X b
  | true => Prism.Hom.fst (X true).prism (X false).prism
  | false => Prism.Hom.snd (X true).prism (X false).prism

end PrismCat

namespace BoundedPrismCat

variable (X Y : BoundedPrismCat.{u} p)

/-- The product `(A × B, I × J)` of two bounded prisms. -/
abbrev prod : BoundedPrismCat.{u} p :=
  of (X.obj.prism.prod Y.obj.prism) (Prism.IsBounded.prod X.property Y.property)

/-- The two projections out of a product of bounded prisms, as a family indexed by `Bool`. They are
the projections `TauCeti.PrismCat.prodProj` of the underlying prisms, which are jointly faithfully
flat by `TauCeti.PrismCat.jointlyFaithfullyFlat_prodProj`. -/
abbrev prodProj (b : Bool) : X.prod Y ⟶ cond b X Y :=
  ObjectProperty.homMk (PrismCat.prodProj (fun b ↦ (cond b X Y).obj) b)

/-- The binary fan formed by the product of two bounded prisms and its two projections. -/
abbrev prodFan : BinaryFan X Y :=
  BinaryFan.mk (P := X.prod Y) (X.prodProj Y true) (X.prodProj Y false)

/-- The product of two bounded prisms, with its two projections, is their product in the category of
bounded prisms. -/
def prodFanIsLimit : IsLimit (prodFan X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ ObjectProperty.homMk (Prism.Hom.prod f.hom g.hom))
    (fun f g ↦ ObjectProperty.hom_ext _ (Prism.Hom.fst_comp_prod f.hom g.hom))
    (fun f g ↦ ObjectProperty.hom_ext _ (Prism.Hom.snd_comp_prod f.hom g.hom))
    fun f g _ h₁ h₂ ↦ ObjectProperty.hom_ext _ <| Prism.Hom.prod_ext
      (congr($(h₁).hom).trans (Prism.Hom.fst_comp_prod f.hom g.hom).symm)
      (congr($(h₂).hom).trans (Prism.Hom.snd_comp_prod f.hom g.hom).symm)

/-- The map of prisms underlying the lift into the product of two bounded prisms is the one with the
two given components. -/
@[simp]
theorem prodFanIsLimit_lift_hom (s : BinaryFan X Y) :
    ((prodFanIsLimit X Y).lift s).hom = Prism.Hom.prod s.fst.hom s.snd.hom :=
  (rfl)

end BoundedPrismCat

end TauCeti
