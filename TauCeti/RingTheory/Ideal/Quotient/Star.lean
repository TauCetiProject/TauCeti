/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Star on ideal quotients

A two-sided ideal stable under star gives a star ring quotient. The quotient inherits
conjugate scalar multiplication when the original ring is a star algebra, and a star-algebra
equivalence mapping one star-stable ideal onto another descends to a star-algebra equivalence of
the quotients. This allows star-stable trace radicals to be divided out and compared before
introducing any norm.

In any commutative star ring `R`, the involution induces a ring equivalence
`R ⧸ Ideal.span {a} ≃+* R ⧸ Ideal.span {star a}` for any element `a`
(`Ideal.quotientSpanStarEquiv`), so the two quotients and their function spaces have equal
cardinality (`Ideal.natCard_quotient_span_star`, `Ideal.natCard_fun_quotient_span_star`). This
transfers residue counts between `a` and `star a` without requiring `(a)` to be star-stable.
-/

public section

namespace Ideal

variable {A : Type*}

/-- An ideal is star-stable if it contains the adjoint of each of its elements. -/
class IsStar [Semiring A] [Star A] (I : Ideal A) : Prop where
  /-- Closure under the involution. -/
  star_mem : ∀ {a : A}, a ∈ I → star a ∈ I

section Membership

variable [Semiring A] [InvolutiveStar A] (I : Ideal A) [I.IsStar]

/-- Membership in a star-stable ideal is unchanged by the involution. -/
@[simp]
theorem star_mem_iff {a : A} : star a ∈ I ↔ a ∈ I :=
  ⟨fun h ↦ by simpa using IsStar.star_mem h, IsStar.star_mem⟩

end Membership

namespace Quotient

variable [Ring A] [StarRing A] (I : Ideal A) [I.IsTwoSided] [I.IsStar]

instance instStar : Star (A ⧸ I) where
  star := QuotientAddGroup.lift I.toAddSubgroup
    ((Ideal.Quotient.mk I).toAddMonoidHom.comp (starAddEquiv : A ≃+ A).toAddMonoidHom)
    (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (IsStar.star_mem ha))

/-- Taking adjoints commutes with passing to the quotient. -/
@[simp]
theorem star_mk (a : A) : star (mk I a) = mk I (star a) := (rfl)

instance instStarRing : StarRing (A ⧸ I) where
  star_involutive x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    simp
  star_mul x y := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    simp only [← map_mul, star_mk, star_mul]
  star_add x y := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    simp only [← map_add, star_mk, star_add]

instance {R : Type*} [CommSemiring R] [StarRing R] [Algebra R A] [StarModule R A] :
    StarModule R (A ⧸ I) where
  star_smul r x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    calc
      star (r • mk I a) = star (mk I (r • a)) := by
        rw [← mkₐ_eq_mk R, map_smul]
      _ = mk I (star r • star a) := by rw [star_mk, star_smul]
      _ = star r • star (mk I a) := by
        rw [star_mk, ← mkₐ_eq_mk R, map_smul]

end Quotient

section Equiv

variable {R B : Type*} [CommSemiring R] [Ring A] [StarRing A] [Algebra R A]
  [Ring B] [StarRing B] [Algebra R B]
  (I : Ideal A) [I.IsTwoSided] [I.IsStar] (J : Ideal B) [J.IsTwoSided] [J.IsStar]

/-- A ring homomorphism preserving adjoints induces an adjoint-preserving map on quotients
by star-stable ideals. -/
theorem quotientMap_star (f : A →+* B) (hIJ : I ≤ J.comap f)
    (hf : ∀ a, f (star a) = star (f a)) (x : A ⧸ I) :
    quotientMap J f hIJ (star x) = star (quotientMap J f hIJ x) := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
  simp only [Quotient.star_mk, quotientMap_mk, hf]

/-- An algebra map preserving adjoints descends to an adjoint-preserving map on quotients
by star-stable ideals. -/
theorem quotientMapₐ_star (f : A →ₐ[R] B) (hIJ : I ≤ J.comap f)
    (hf : ∀ a, f (star a) = star (f a)) (x : A ⧸ I) :
    quotientMapₐ J f hIJ (star x) = star (quotientMapₐ J f hIJ x) := by
  have h : (quotientMapₐ J f hIJ : A ⧸ I →+* B ⧸ J) = quotientMap J (f : A →+* B) hIJ := by
    refine Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
    rw [RingHom.comp_apply, AlgHom.coe_toRingHom, quotient_map_mkₐ, Quotient.mkₐ_eq_mk,
      RingHom.comp_apply, quotientMap_mk, AlgHom.coe_toRingHom]
  rw [← AlgHom.coe_toRingHom, h]
  exact quotientMap_star I J (f : A →+* B) hIJ
    (by simpa only [AlgHom.coe_toRingHom] using hf) x

/-- The star-algebra equivalence `(A ⧸ I) ≃⋆ₐ[R] B ⧸ J` induced by `f : A ≃⋆ₐ[R] B` when
`J = I.map f`. -/
def quotientEquivStarAlg (f : A ≃⋆ₐ[R] B) (hIJ : J = I.map (f : A →+* B)) :
    (A ⧸ I) ≃⋆ₐ[R] B ⧸ J :=
  StarAlgEquiv.ofAlgEquiv (quotientEquivAlg I J f.toAlgEquiv hIJ) fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    calc
      quotientEquivAlg I J f.toAlgEquiv hIJ (star (Ideal.Quotient.mk I a))
          = Ideal.Quotient.mk J (f (star a)) := rfl
      _ = Ideal.Quotient.mk J (star (f a)) := by rw [map_star]
      _ = star (quotientEquivAlg I J f.toAlgEquiv hIJ (Ideal.Quotient.mk I a)) := rfl

/-- `quotientEquivStarAlg` acts on a quotient class by applying `f` to any representative. -/
@[simp]
theorem quotientEquivStarAlg_mk (f : A ≃⋆ₐ[R] B) (hIJ : J = I.map (f : A →+* B)) (a : A) :
    quotientEquivStarAlg I J f hIJ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (f a) :=
  (rfl)

/-- Forgetting the star structure on `quotientEquivStarAlg` recovers `quotientEquivAlg`. -/
@[simp]
theorem toAlgEquiv_quotientEquivStarAlg (f : A ≃⋆ₐ[R] B) (hIJ : J = I.map (f : A →+* B)) :
    (quotientEquivStarAlg I J f hIJ).toAlgEquiv = quotientEquivAlg I J f.toAlgEquiv hIJ :=
  (rfl)

/-- Evaluation of `quotientEquivStarAlg` agrees with `quotientEquivAlg`. -/
theorem quotientEquivStarAlg_apply (f : A ≃⋆ₐ[R] B) (hIJ : J = I.map (f : A →+* B)) (x : A ⧸ I) :
    quotientEquivStarAlg I J f hIJ x = quotientEquivAlg I J f.toAlgEquiv hIJ x :=
  (rfl)

/-- The inverse of `quotientEquivStarAlg` is `quotientEquivStarAlg` for `f.symm`. -/
@[simp]
theorem quotientEquivStarAlg_symm (f : A ≃⋆ₐ[R] B) (hIJ : J = I.map (f : A →+* B)) :
    (quotientEquivStarAlg I J f hIJ).symm = quotientEquivStarAlg J I f.symm
      (by
        have hid : (f.symm : B →+* A).comp (f : A →+* B) = RingHom.id A := by ext; simp
        rw [hIJ, map_map, hid, map_id]) :=
  (rfl)

end Equiv

section SpanStar

variable {R : Type*} [CommRing R] [StarRing R]

/-- The ring equivalence `R ⧸ Ideal.span {a} ≃+* R ⧸ Ideal.span {star a}` induced by
`starRingAut`. -/
def quotientSpanStarEquiv (a : R) : R ⧸ Ideal.span {a} ≃+* R ⧸ Ideal.span {star a} :=
  quotientEquiv (Ideal.span {a}) (Ideal.span {star a}) starRingAut <| by
    simp [Ideal.map_span]

/-- `quotientSpanStarEquiv` sends the class of `x` to the class of `star x`. -/
@[simp]
theorem quotientSpanStarEquiv_mk (a x : R) :
    quotientSpanStarEquiv a (Ideal.Quotient.mk (Ideal.span {a}) x) =
      Ideal.Quotient.mk (Ideal.span {star a}) (star x) := by
  rw [quotientSpanStarEquiv, Ideal.quotientEquiv_mk, starRingAut_apply]

/-- The inverse of `quotientSpanStarEquiv` sends the class of `x` to the class of `star x`. -/
@[simp]
theorem quotientSpanStarEquiv_symm_mk (a x : R) :
    (quotientSpanStarEquiv a).symm (Ideal.Quotient.mk (Ideal.span {star a}) x) =
      Ideal.Quotient.mk (Ideal.span {a}) (star x) := by
  have hsymm : (starRingAut (R := R)).symm x = star x :=
    (RingEquiv.symm_apply_eq starRingAut).mpr (by rw [starRingAut_apply, star_star])
  rw [quotientSpanStarEquiv, Ideal.quotientEquiv_symm_mk, hsymm]

/-- The quotients `R ⧸ Ideal.span {star a}` and `R ⧸ Ideal.span {a}` have the same cardinality. -/
@[simp]
theorem natCard_quotient_span_star (a : R) :
    Nat.card (R ⧸ Ideal.span {star a}) = Nat.card (R ⧸ Ideal.span {a}) :=
  (Nat.card_congr (quotientSpanStarEquiv a).toEquiv).symm

/-- For any index type `ι`, the function spaces `ι → R ⧸ Ideal.span {star a}` and
`ι → R ⧸ Ideal.span {a}` have the same cardinality. -/
@[simp]
theorem natCard_fun_quotient_span_star (ι : Type*) (a : R) :
    Nat.card (ι → R ⧸ Ideal.span {star a}) = Nat.card (ι → R ⧸ Ideal.span {a}) :=
  (Nat.card_congr (Equiv.piCongrRight fun _ ↦ (quotientSpanStarEquiv a).toEquiv)).symm

end SpanStar

end Ideal
