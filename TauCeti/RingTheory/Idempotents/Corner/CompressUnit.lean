/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Invertible
public import TauCeti.RingTheory.Idempotents.Hom

/-!
# Idempotents whose compressions to each other's corners are units

Let `e` and `f` be idempotents of a semiring `A`. The compression `e f e` of `f` lies in the corner
ring `eAe`, whose identity is `e`. Suppose it is a unit there, with inverse `w`, so that
`e f e w = e = w e f e` and `w = e w e`. Then `(e f) (f w) = e`: right multiplication by `f` maps
the left ideal `Ae` into `Af`, and right multiplication by `w` is a retraction of it. The other
composite `(f w) (e f) = f w f` satisfies

`(f w f) (f e f) = f (w e f e) f = f e f`.

So if the compression `f e f` of `e` is also a unit, of the corner `fAf`, cancelling it gives
`f w f = f`. Right multiplication by `f` is then an isomorphism of left `A`-modules `Ae ≃ Af`,
with inverse right multiplication by `w`. Every element of `A` commuting with `e` and `f`
commutes with `w`, so both maps commute with right multiplication by such an element.

Both unit hypotheses are needed. In the matrix ring `A = M₂(k)` over a field `k`, with `e` a
diagonal matrix unit and `f = 1`, the compression `e f e = e` is the identity of `eAe`, but
`f e f = e` is not a unit of `A`, and `Ae` is not isomorphic to `A`.

The two unit conditions pass along a chain. Let `g` be a third element with `e f g = e g` and
`g f e = g e`. The elements `e f` and `f w` give an isomorphism of corner rings `fAf ≃+* eAe`,
`d ↦ e f d f w`, and `e g e` is the product of the image of `f g f` with `e f e`. So `e g e` is a
unit of `eAe` as soon as `f g f` is a unit of `fAf`.

This alone does not make `Ae` and `Ag` isomorphic: with `e = f` a diagonal matrix unit of
`M₂(k)` and `g = 1`, every hypothesis above holds. Suppose moreover that `g` is idempotent and
that the compression `g f g` of `f` is a unit of the corner `gAg`. Then `Af ≃ Ag` is defined,
and the statement above for the reversed chain `g`, `f`, `e`, whose two equations are the same
`g f e = g e` and `e f g = e g`, shows that `g e g` is a unit of `gAg`. So `Ae ≃ Ag` is defined
too, and it is the composite of `Ae ≃ Af` and `Af ≃ Ag`.

The identities and the unit statements in the corners use no identity of `A`, and are stated for
a non-unital semiring. The left ideals `Ae` and `Af` are taken in a semiring.

The motivating case is the group algebra `A` of a finite group of Lie type, with `e` and `f` the
averaging idempotents of the unipotent radicals of two parabolic subgroups with the same Levi
complement `L`. The elements of `L` normalize both radicals, so they commute with `e` and `f`.
The theorem of Howlett–Lehrer and Dipper–Du is that right multiplication by `f` is then an
isomorphism `Ae ≃ Af`, so that Harish-Chandra induction from `L` does not depend on the parabolic
subgroup.

## Main results

* `IsIdempotentElem.mul_mul_val_ringInverse_compress`,
  `IsIdempotentElem.val_ringInverse_compress_mul_mul`: if `e f e` is a unit of `eAe` with inverse
  `w`, then `e f w = e` and `w f e = e`.
* `IsIdempotentElem.mul_val_ringInverse_compress_mul`: if moreover `f e f` is a unit of `fAf`, then
  `f w f = f`.
* `IsIdempotentElem.commute_val_ringInverse_compress`: an element commuting with `e` and with `x`
  commutes with the inverse of `e x e` in `eAe`.
* `IsIdempotentElem.isUnit_compress_of_mul_mul_eq`: unit compressions pass along a chain
  `e`, `f`, `g` with `e f g = e g` and `g f e = g e`.
* `IsIdempotentElem.spanSingletonLinearEquivOfIsUnitCompress`: the isomorphism `Ae ≃ₗ[A] Af`
  given by right multiplication by `f`, when `e f e` and `f e f` are units of their corners.
* `IsIdempotentElem.spanSingletonLinearEquivOfIsUnitCompress_trans`: these isomorphisms compose
  along a chain of idempotents with `e f g = e g`, when all three are defined.

## References

* R. B. Howlett and G. I. Lehrer, *On Harish-Chandra induction and restriction for modules of
  Levi subgroups*, J. Algebra **165** (1994), 172–183.
* R. Dipper and J. Du, *Harish-Chandra vertices*, J. reine angew. Math. **437** (1993), 101–130.
* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), Theorem 10.1.
-/

public section

namespace IsIdempotentElem

open TauCeti

section NonUnitalSemiring

variable {A : Type*} [NonUnitalSemiring A] {e f : A}

/-- If the compression `e f e` is a unit of the corner `eAe`, with inverse `w` there, then
`e f w = e`. -/
theorem mul_mul_val_ringInverse_compress (he : IsIdempotentElem e) (hu : IsUnit (he.compress f)) :
    e * f * (Ring.inverse (he.compress f)).val = e := by
  simpa [mul_assoc] using congrArg Subtype.val (Ring.mul_inverse_cancel (he.compress f) hu)

/-- If the compression `e f e` is a unit of the corner `eAe`, with inverse `w` there, then
`w f e = e`. -/
theorem val_ringInverse_compress_mul_mul (he : IsIdempotentElem e) (hu : IsUnit (he.compress f)) :
    (Ring.inverse (he.compress f)).val * f * e = e := by
  simpa [← mul_assoc] using congrArg Subtype.val (Ring.inverse_mul_cancel (he.compress f) hu)

/-- If the compressions `e f e` and `f e f` are units of the corners `eAe` and `fAf`, and `w` is
the inverse of `e f e` in `eAe`, then `f w f = f`: the compression of `w` to `fAf` is its
identity. -/
theorem mul_val_ringInverse_compress_mul (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : IsUnit (he.compress f)) (hfe : IsUnit (hf.compress e)) :
    f * (Ring.inverse (he.compress f)).val * f = f :=
  calc f * (Ring.inverse (he.compress f)).val * f
    _ = f * (Ring.inverse (he.compress f)).val *
        (f * e * (Ring.inverse (hf.compress e)).val) := by
      rw [hf.mul_mul_val_ringInverse_compress hfe]
    _ = f * ((Ring.inverse (he.compress f)).val * f * e) *
        (Ring.inverse (hf.compress e)).val := by
      simp only [mul_assoc]
    _ = f * e * (Ring.inverse (hf.compress e)).val := by
      rw [he.val_ringInverse_compress_mul_mul hef]
    _ = f := hf.mul_mul_val_ringInverse_compress hfe

/-- If the compression `e f e` is a unit of the corner `eAe`, with inverse `w` there, then
`(e f) (f w) = e`: right multiplication by `f w` undoes right multiplication by `e f` on `Ae`. -/
theorem mul_mul_mul_val_ringInverse_compress (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hu : IsUnit (he.compress f)) : e * f * (f * (Ring.inverse (he.compress f)).val) = e := by
  rw [← mul_assoc, mul_assoc e, hf.eq, he.mul_mul_val_ringInverse_compress hu]

/-- If the compressions `e f e` and `f e f` are units of the corners `eAe` and `fAf`, and `w` is
the inverse of `e f e` in `eAe`, then `(f w) (e f) = f`. -/
theorem mul_val_ringInverse_compress_mul_mul (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : IsUnit (he.compress f)) (hfe : IsUnit (hf.compress e)) :
    f * (Ring.inverse (he.compress f)).val * (e * f) = f := by
  rw [← mul_assoc, mul_assoc f, he.corner_val_mul, he.mul_val_ringInverse_compress_mul hf hef hfe]

/-- An element commuting with `e` and with `x` commutes with the inverse of the compression
`e x e` in the corner `eAe`. -/
theorem commute_val_ringInverse_compress (he : IsIdempotentElem e) {c x : A} (hce : Commute c e)
    (hcx : Commute c x) : Commute c (Ring.inverse (he.compress x)).val := by
  -- The compressions of `c` and `x` commute in the corner, hence so do that of `c` and the inverse.
  have hex : Commute e (he.compress x).val :=
    (he.mul_corner_val _).trans (he.corner_val_mul _).symm
  have hcx' : Commute c (he.compress x).val := by
    rw [val_compress]
    exact (hce.mul_right hcx).mul_right hce
  have hc : Commute (he.compress c) (he.compress x) := Subtype.ext <| by
    rw [Corner.val_mul, Corner.val_mul, he.val_compress_of_commute hce.symm]
    exact (hex.mul_left hcx').eq
  have h := congrArg Subtype.val hc.ringInverse_right.eq
  rw [Corner.val_mul, Corner.val_mul, he.val_compress_of_commute hce.symm] at h
  generalize Ring.inverse (he.compress x) = w at h ⊢
  calc c * w.val = e * c * w.val := by rw [hce.symm.eq, mul_assoc, he.mul_corner_val]
    _ = w.val * (e * c) := h
    _ = w.val * c := by rw [← mul_assoc, he.corner_val_mul]

/-- **Unit compressions along a chain.** Let `e` and `f` be idempotents whose compressions
`e f e` and `f e f` are units of the corners `eAe` and `fAf`, and let `g` be an element with
`e f g = e g` and `g f e = g e`. If the compression `f g f` is a unit of `fAf`, then the
compression `e g e` is a unit of `eAe`. -/
theorem isUnit_compress_of_mul_mul_eq {g : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : IsUnit (he.compress f)) (hfe : IsUnit (hf.compress e)) (hfg : IsUnit (hf.compress g))
    (h₁ : e * f * g = e * g) (h₂ : g * f * e = g * e) : IsUnit (he.compress g) := by
  -- `e g e` is the image of `f g f` under the isomorphism of corners `fAf ≃+* eAe` given by
  -- `e f` and `f w`, times `e f e`.
  have key : hf.cornerRingEquivOfMulEq he (he.mul_val_ringInverse_compress_mul_mul hf hef hfe)
      (he.mul_mul_mul_val_ringInverse_compress hf hef) (hf.compress g) * he.compress f =
        he.compress g :=
    Subtype.ext <| by
      rw [Corner.val_mul, val_cornerRingEquivOfMulEq_apply, val_compress, val_compress,
        val_compress]
      calc e * f * (f * g * f) * (f * (Ring.inverse (he.compress f)).val) * (e * f * e)
        _ = e * f * (f * g * f) * (f * ((Ring.inverse (he.compress f)).val * e * f * e)) := by
          simp only [mul_assoc]
        _ = e * f * (f * g * f) * (f * e) := by
          rw [he.corner_val_mul, he.val_ringInverse_compress_mul_mul hef]
        _ = e * (f * f) * g * (f * f) * e := by simp only [mul_assoc]
        _ = e * f * g * f * e := by rw [hf.eq]
        _ = e * (g * f * e) := by rw [h₁]; simp only [mul_assoc]
        _ = e * g * e := by rw [h₂, mul_assoc]
  rw [← key]
  exact (hfg.map _).mul hef

end NonUnitalSemiring

section Semiring

variable {A : Type*} [Semiring A] {e f : A}

/-- **Idempotents with unit compressions have isomorphic left ideals.** If the compressions
`e f e` and `f e f` of two idempotents are units of the corners `eAe` and `fAf`, then right
multiplication by `f` is an isomorphism of left ideals `Ae ≃ₗ[A] Af`. Its inverse is right
multiplication by the inverse of `e f e` in `eAe`. -/
noncomputable def spanSingletonLinearEquivOfIsUnitCompress (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : IsUnit (he.compress f)) (hfe : IsUnit (hf.compress e)) :
    (Ideal.span {e} : Ideal A) ≃ₗ[A] (Ideal.span {f} : Ideal A) :=
  he.spanSingletonLinearEquivOfMulEq hf (a := e * f)
    (b := f * (Ring.inverse (he.compress f)).val)
    (he.mul_mul_mul_val_ringInverse_compress hf hef)
    (he.mul_val_ringInverse_compress_mul_mul hf hef hfe)

@[simp]
theorem coe_spanSingletonLinearEquivOfIsUnitCompress_apply (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : IsUnit (he.compress f)) (hfe : IsUnit (hf.compress e))
    (x : (Ideal.span {e} : Ideal A)) :
    (he.spanSingletonLinearEquivOfIsUnitCompress hf hef hfe x : A) = (x : A) * f := by
  rw [spanSingletonLinearEquivOfIsUnitCompress, coe_spanSingletonLinearEquivOfMulEq_apply,
    ← mul_assoc, (mem_span_singleton_iff_mul_eq_self he).1 x.property]

@[simp]
theorem coe_spanSingletonLinearEquivOfIsUnitCompress_symm_apply (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : IsUnit (he.compress f)) (hfe : IsUnit (hf.compress e))
    (y : (Ideal.span {f} : Ideal A)) :
    ((he.spanSingletonLinearEquivOfIsUnitCompress hf hef hfe).symm y : A) =
      (y : A) * (Ring.inverse (he.compress f)).val := by
  rw [spanSingletonLinearEquivOfIsUnitCompress, symm_spanSingletonLinearEquivOfMulEq,
    coe_spanSingletonLinearEquivOfMulEq_apply, ← mul_assoc,
    (mem_span_singleton_iff_mul_eq_self hf).1 y.property]

/-- **The isomorphisms of left ideals compose along a chain.** Let `e`, `f` and `g` be
idempotents with `e f g = e g`, each pair of which has unit compressions to each other's corners.
Then the isomorphism `Ae ≃ₗ[A] Af` followed by the isomorphism `Af ≃ₗ[A] Ag` is the isomorphism
`Ae ≃ₗ[A] Ag`. -/
theorem spanSingletonLinearEquivOfIsUnitCompress_trans {g : A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hg : IsIdempotentElem g) (hef : IsUnit (he.compress f))
    (hfe : IsUnit (hf.compress e)) (hfg : IsUnit (hf.compress g)) (hgf : IsUnit (hg.compress f))
    (heg : IsUnit (he.compress g)) (hge : IsUnit (hg.compress e)) (h : e * f * g = e * g) :
    (he.spanSingletonLinearEquivOfIsUnitCompress hf hef hfe).trans
        (hf.spanSingletonLinearEquivOfIsUnitCompress hg hfg hgf) =
      he.spanSingletonLinearEquivOfIsUnitCompress hg heg hge :=
  LinearEquiv.ext fun x => Subtype.ext <| by
    rw [LinearEquiv.trans_apply, coe_spanSingletonLinearEquivOfIsUnitCompress_apply,
      coe_spanSingletonLinearEquivOfIsUnitCompress_apply,
      coe_spanSingletonLinearEquivOfIsUnitCompress_apply,
      ← (mem_span_singleton_iff_mul_eq_self he).1 x.property, mul_assoc, mul_assoc, ← mul_assoc e,
      h, mul_assoc]

end Semiring

end IsIdempotentElem
