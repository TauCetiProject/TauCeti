/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Primitive idempotents along a homomorphism of rings

Let `F : A →+* B` be a homomorphism of commutative rings, where `A` embeds in a commutative Artinian
ring; for instance `A` is a subring of a commutative finite-dimensional algebra. Then every
primitive idempotent `c` of `B` lies below `F e` for exactly one primitive idempotent `e` of `A`. So
the primitive idempotents of `B` are partitioned according to those of `A`, although `F e` may be a
sum of several primitive idempotents, or `0`.

If `F` is the projection onto a direct factor `A e` of a ring `A`, not necessarily commutative, then
`F` restricts to a bijection from the primitive idempotents of `A` below `e` onto those of `B`.

## Main results

* `TauCeti.exists_isPrimitiveIdempotent_map_mul_ne_zero`: for a nonzero element `z` of
  `B` there is a primitive idempotent `e` of `A` with `F e * z ≠ 0`.
* `IsIdempotentElem.exists_isPrimitiveIdempotent_mul_eq_self`: below every nonzero idempotent
  there is a primitive one.
* `TauCeti.IsPrimitiveIdempotent.existsUnique_map_mul_eq_self`: a primitive idempotent of `B` lies
  below the image of exactly one primitive idempotent of `A`.
* `TauCeti.bijOn_isPrimitiveIdempotent_of_surjective`: the primitive idempotents of a direct
  factor.
-/

public section

namespace TauCeti

variable {A B C : Type*} [CommRing A] [CommRing B]

section Artinian

variable [CommRing C] [IsArtinianRing C] {ι : A →+* C}

/-- **Primitive idempotents detect nonzero elements.** Let `A` be a commutative ring embedding in a
commutative Artinian ring, `F : A →+* B` a homomorphism of commutative rings and `z` a nonzero
element of `B`. Then `F e * z ≠ 0` for some primitive idempotent `e` of `A`. -/
theorem exists_isPrimitiveIdempotent_map_mul_ne_zero (hι : Function.Injective ι) (F : A →+* B)
    {z : B} (h0 : z ≠ 0) : ∃ e : A, IsPrimitiveIdempotent e ∧ F e * z ≠ 0 := by
  -- Modulo a maximal ideal `P` containing the annihilator of `z`, idempotents are `0` or `1`.
  obtain ⟨P, hP, hzP⟩ := Ideal.exists_le_maximal _ (mt (Ideal.torsionOf_eq_top_iff B z).1 h0)
  obtain ⟨e, he, he1⟩ := exists_isPrimitiveIdempotent_map_eq_one hι
    ((Ideal.Quotient.mk P).comp F) fun a ha ↦ IsIdempotentElem.iff_eq_zero_or_one.1 (ha.map _)
  refine ⟨e, he, fun h ↦ zero_ne_one (α := B ⧸ P) ?_⟩
  rw [← he1, RingHom.comp_apply, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
  exact hzP ((Ideal.mem_torsionOf_iff z (F e)).2 h)

/-- **Below every nonzero idempotent there is a primitive one**, in a commutative ring embedding in
a commutative Artinian ring. -/
theorem _root_.IsIdempotentElem.exists_isPrimitiveIdempotent_mul_eq_self
    (hι : Function.Injective ι) {z : A} (hz : IsIdempotentElem z) (h0 : z ≠ 0) :
    ∃ e : A, IsPrimitiveIdempotent e ∧ z * e = e := by
  obtain ⟨e, he, hne⟩ := exists_isPrimitiveIdempotent_map_mul_ne_zero hι (RingHom.id A) h0
  rw [RingHom.id_apply] at hne
  exact ⟨e, he, (mul_comm z e).trans
    ((he.mul_eq_zero_or_eq_of_commute hz (Commute.all _ _)).resolve_left hne)⟩

/-- **A primitive idempotent lies below the image of exactly one primitive idempotent.** Let
`F : A →+* B` be a homomorphism of commutative rings, where `A` embeds in a commutative Artinian
ring. For every primitive idempotent `c` of `B` there is exactly one primitive idempotent `e` of `A`
with `F e * c = c`. -/
theorem IsPrimitiveIdempotent.existsUnique_map_mul_eq_self (hι : Function.Injective ι)
    (F : A →+* B) {c : B} (hc : IsPrimitiveIdempotent c) :
    ∃! e : A, IsPrimitiveIdempotent e ∧ F e * c = c := by
  obtain ⟨e, he, hne⟩ := exists_isPrimitiveIdempotent_map_mul_ne_zero hι F hc.ne_zero
  have hec : F e * c = c := (mul_comm _ _).trans
    ((hc.mul_eq_zero_or_eq_of_commute (he.isIdempotentElem.map F)
      (Commute.all _ _)).resolve_left (mul_comm (F e) c ▸ hne))
  refine ⟨e, ⟨he, hec⟩, fun e' ⟨he', hec'⟩ ↦ he'.eq_of_commute_of_mul_ne_zero he
    (Commute.all _ _) fun h ↦ hc.ne_zero ?_⟩
  rw [← hec', ← hec, ← mul_assoc, ← map_mul, h, map_zero, zero_mul]

end Artinian

/-- **The primitive idempotents of a direct factor.** Let `F : A →+* B` be a surjective homomorphism
of rings and `e` an idempotent of `A` such that `F x = 0` exactly when `x * e = 0`. Then `F`
restricts to a bijection from the primitive idempotents `b` of `A` with `b * e = b` onto the
primitive idempotents of `B`. -/
theorem bijOn_isPrimitiveIdempotent_of_surjective {A B : Type*} [Ring A] [Ring B] {F : A →+* B}
    (hF : Function.Surjective F) {e : A} (he : IsIdempotentElem e)
    (hker : ∀ x, F x = 0 ↔ x * e = 0) :
    Set.BijOn F {b | IsPrimitiveIdempotent b ∧ b * e = b} {c | IsPrimitiveIdempotent c} := by
  -- `F` is injective on `A e`, and every idempotent of `B` lifts to an idempotent of `A e`.
  have hinj {x y : A} (hx : x * e = x) (hy : y * e = y) (h : F x = F y) : x = y := by
    rw [← sub_eq_zero, ← map_sub, hker, sub_mul, hx, hy] at h
    exact sub_eq_zero.1 h
  have hFe : F e = 1 := by
    rw [← sub_eq_zero, ← map_one F, ← map_sub, hker, sub_mul, he.eq, one_mul, sub_self]
  have hlift (c : B) (hc : IsIdempotentElem c) :
      ∃ x, IsIdempotentElem x ∧ x * e = x ∧ F x = c := by
    obtain ⟨y, rfl⟩ := hF c
    have hy : y * e * e = y * e := by rw [mul_assoc, he.eq]
    have hFy : F (y * e) = F y := by rw [map_mul, hFe, mul_one]
    refine ⟨y * e, hinj ?_ hy ?_, hy, hFy⟩
    · rw [mul_assoc, hy]
    · rw [map_mul, hFy, hc.eq]
  -- So `F` is a bijection between the idempotents of the corners of `b` and `F b`, if `b * e = b`.
  have key {b : A} (hb : IsIdempotentElem b) (hbe : b * e = b) :
      IsPrimitiveIdempotent (F b) ↔ IsPrimitiveIdempotent b := by
    have hue {u : A} (hub : u * b = u) : u * e = u := by rw [← hub, mul_assoc, hbe]
    refine isPrimitiveIdempotent_map_iff_of_bijOn_corner F hb
      ⟨fun u ⟨hu, hbu, hub⟩ ↦ ⟨hu.map F, by rw [← map_mul, hbu], by rw [← map_mul, hub]⟩,
        fun u hu v hv ↦ hinj (hue hu.2.2) (hue hv.2.2), fun t ⟨ht, hbt, htb⟩ ↦ ?_⟩
    obtain ⟨x, hx, hxe, rfl⟩ := hlift t ht
    exact ⟨x, ⟨hx, hinj (by rw [mul_assoc, hxe]) hxe (by rw [map_mul, hbt]),
      hinj (by rw [mul_assoc, hbe]) hxe (by rw [map_mul, htb])⟩, rfl⟩
  refine ⟨fun b ⟨hb, hbe⟩ ↦ (key hb.isIdempotentElem hbe).2 hb,
    fun b hb b' hb' h ↦ hinj hb.2 hb'.2 h, fun c hc ↦ ?_⟩
  obtain ⟨x, hx, hxe, rfl⟩ := hlift c hc.isIdempotentElem
  exact ⟨x, ⟨(key hx hxe).1 hc, hxe⟩, rfl⟩

end TauCeti
