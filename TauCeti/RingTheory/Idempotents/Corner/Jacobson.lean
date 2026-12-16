/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Quotient.Basic
public import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# The Jacobson radical of a corner ring

Let `e` be an idempotent of a ring `A` and `eAe` its corner ring (`IsIdempotentElem.Corner`), with
unit `e`. This file proves that the Jacobson radical of the corner is the corner of the Jacobson
radical:

`J(eAe) = eJ(A)e = J(A) ∩ eAe`.

The proof goes through units. An element `x` of the corner is a unit of `eAe` exactly when
`1 - e + x` is a unit of `A` (`IsIdempotentElem.isUnit_corner_iff`): the map `x ↦ 1 - e + x` is
multiplicative, because the cross terms `(1 - e) * x` and `x * (1 - e)` vanish, and an inverse
`w` of `1 - e + x` in `A` cuts down to the inverse `ewe` of `x` in the corner. With the
elementwise descriptions of the radical (`TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left`
and its right-handed form) and the swap `1 + ab ↦ 1 + ba` (`TauCeti.isUnit_one_add_mul_comm`),
this compares the radicals.

Combined with the quotient calculation of `TauCeti.RingTheory.Idempotents.Quotient.Basic`, the
radical quotient of the corner is the corner of the radical quotient,
`eAe ⧸ J(eAe) ≃ ē (A ⧸ J(A)) ē` (`IsIdempotentElem.cornerQuotientJacobsonEquiv`). This is how
the semisimple part of a corner ring is read off from that of the ambient ring, for instance to
recognise a corner ring as basic.

## Main definitions

* `IsIdempotentElem.cornerQuotientJacobsonEquiv`: the radical quotient of the corner `eAe` is the
  corner of the radical quotient of `A`.

## Main results

* `IsIdempotentElem.isUnit_corner_iff`: `x` is a unit of `eAe` if and only if `1 - e + x` is a
  unit of `A`.
* `IsIdempotentElem.isUnit_compress_iff_of_commute`: for `c` commuting with `e`, the compression
  `ece` is a unit of `eAe` if and only if `1 - e + ce` is a unit of `A`.
* `IsIdempotentElem.exists_mul_mul_eq_of_isUnit_compress`: for `v` commuting with `e`, if `eve`
  is a unit of `eAe` then `v z e = e` for some `z`.
* `IsIdempotentElem.mem_jacobson_corner_iff`: an element of `eAe` lies in its Jacobson radical
  if and only if it lies in the Jacobson radical of `A`.
* `IsIdempotentElem.jacobson_corner`: `J(eAe) = eJ(A)e`, as ideals of the corner.
* `IsIdempotentElem.cornerIdeal_eq_bot_iff`: for a two-sided ideal `I`, the corner `eIe` vanishes
  exactly when `(AeA) I (AeA) = 0`.
* `IsIdempotentElem.jacobson_corner_eq_bot_iff`: `J(eAe) = 0` if and only if `(AeA) J(A) (AeA) = 0`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, Springer (2001),
  §21.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I*, CUP (2006), Section I.6.
-/

public section

namespace IsIdempotentElem

variable {A : Type*} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- **Units of a corner ring.** An element `x` of the corner `eAe` is a unit there exactly when
`1 - e + x` is a unit of `A`. -/
theorem isUnit_corner_iff {x : he.Corner} : IsUnit x ↔ IsUnit (1 - e + x.val) := by
  constructor
  · -- `x ↦ 1 - e + x` is a monoid homomorphism `eAe → A`: the cross terms vanish.
    let φ : he.Corner →* A :=
      { toFun y := 1 - e + y.val
        map_one' := by simp
        map_mul' y z := by
          have h : (1 - e + y.val) * (1 - e + z.val) =
              1 - e - e + e * e + (z.val - e * z.val) + (y.val - y.val * e) + y.val * z.val := by
            noncomm_ring
          rw [h, he.eq, he.mul_corner_val, he.corner_val_mul, Corner.val_mul]
          abel }
    exact fun h => h.map φ
  · rintro h
    obtain ⟨w, hw₁, hw₂⟩ := isUnit_iff_exists.mp h
    have hl : e * (1 - e + x.val) = x.val := by
      rw [mul_add, mul_sub, mul_one, he.eq, sub_self, zero_add, he.mul_corner_val]
    have hr : (1 - e + x.val) * e = x.val := by
      rw [add_mul, sub_mul, one_mul, he.eq, sub_self, zero_add, he.corner_val_mul]
    have h₁ : x.val * w = e := by rw [← hl, mul_assoc, hw₁, mul_one]
    have h₂ : w * x.val = e := by rw [← hr, ← mul_assoc, hw₂, one_mul]
    -- The inverse of `x` in the corner is `e * w * e`.
    have h₃ : x.val * (e * w * e) = e := by
      rw [← mul_assoc, ← mul_assoc, he.corner_val_mul, h₁, he.eq]
    have h₄ : e * w * e * x.val = e := by
      rw [mul_assoc, he.mul_corner_val, mul_assoc, h₂, he.eq]
    exact isUnit_iff_exists.mpr ⟨he.compress w,
      Subtype.ext (by rwa [Corner.val_mul, val_compress, Corner.val_one]),
      Subtype.ext (by rwa [Corner.val_mul, val_compress, Corner.val_one])⟩

/-- **Corner units of a commuting element.** If `c` commutes with `e`, the compression `ece` of
`c` is a unit of the corner `eAe` exactly when `1 - e + ce` is a unit of `A`. -/
theorem isUnit_compress_iff_of_commute {c : A} (hc : Commute e c) :
    IsUnit (he.compress c) ↔ IsUnit (1 - e + c * e) := by
  rw [he.isUnit_corner_iff, val_compress, hc.eq, mul_assoc, he.eq]

/-- **A commuting element that is a corner unit is invertible against `e`.** If `v` commutes with
`e` and its compression `eve` is a unit of the corner `eAe`, then `v z e = e` for some `z`. -/
theorem exists_mul_mul_eq_of_isUnit_compress {v : A} (hv : Commute e v)
    (h : IsUnit (he.compress v)) : ∃ z, v * z * e = e := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(u⁻¹ : he.Cornerˣ).val.val, ?_⟩
  have h := congrArg Subtype.val u.mul_inv
  rw [hu, Corner.val_mul, val_compress, Corner.val_one] at h
  have h1 := he.mul_corner_val (u⁻¹ : he.Cornerˣ).val
  calc v * (u⁻¹ : he.Cornerˣ).val.val * e = v * (u⁻¹ : he.Cornerˣ).val.val := by
        rw [mul_assoc, he.corner_val_mul]
    _ = e * v * e * (u⁻¹ : he.Cornerˣ).val.val := by
        rw [mul_assoc (e * v), h1, hv.eq, mul_assoc, h1]
    _ = e := h

/-- `1 - e + (1 + y)` is `1 + y` for an element `y` of the corner. -/
private theorem one_sub_add_val_one_add (y : he.Corner) :
    1 - e + (1 + y : he.Corner).val = 1 + y.val := by
  rw [Corner.val_add, Corner.val_one]
  abel

/-- **The Jacobson radical of a corner ring is cut out by the ambient radical.** An element of
the corner `eAe` lies in `Ring.jacobson eAe` exactly when it lies in `Ring.jacobson A`. -/
@[simp]
theorem mem_jacobson_corner_iff {x : he.Corner} :
    x ∈ Ring.jacobson he.Corner ↔ x.val ∈ Ring.jacobson A := by
  constructor
  · intro hx
    refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun a => ?_
    -- `1 + x * (e * a * e)` is a unit of the corner; read it in `A` and swap the factors.
    have hu : IsUnit (1 + x.val * (e * a * e)) := by
      have := he.isUnit_corner_iff.mp
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hx (he.compress a))
      rwa [he.one_sub_add_val_one_add, Corner.val_mul, val_compress] at this
    have hxa : x.val * (e * a * e) = x.val * (a * e) := by
      rw [mul_assoc e a e, ← mul_assoc, he.corner_val_mul]
    rwa [hxa, TauCeti.isUnit_one_add_mul_comm, mul_assoc, he.mul_corner_val] at hu
  · intro hx
    refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y => ?_
    have hu : IsUnit (1 + y.val * x.val) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx y.val
    rw [he.isUnit_corner_iff, he.one_sub_add_val_one_add]
    exact hu

/-- **`J(eAe) = eJ(A)e`.** The Jacobson radical of the corner ring `eAe` is the restriction to the
corner of the Jacobson radical of `A`. -/
theorem jacobson_corner : Ring.jacobson he.Corner = he.cornerIdeal (Ring.jacobson A) := by
  ext x
  rw [mem_jacobson_corner_iff, mem_cornerIdeal]

/-- For a two-sided ideal `I` and `J = AeA`, the corner ideal `eIe` vanishes exactly when
`J I J = 0`. -/
theorem cornerIdeal_eq_bot_iff (I : Ideal A) [I.IsTwoSided] :
    he.cornerIdeal I = ⊥ ↔
      (TwoSidedIdeal.span {e}).asIdeal * I * (TwoSidedIdeal.span {e}).asIdeal = ⊥ := by
  rw [← le_bot_iff, ← le_bot_iff, Ideal.mul_le]
  constructor
  · intro h w hw z hz
    -- The two outer factors are additively generated by the products a * e * b.
    have vanish (f : A →+ A) {x : A} (hx : x ∈ (TwoSidedIdeal.span {e}).asIdeal)
        (hf : ∀ a b, f (a * e * b) = 0) : f x = 0 := by
      refine AddMonoidHom.mem_ker.mp ((TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff
        (s := {e}) (H := f.ker)).mpr ?_ (TwoSidedIdeal.mem_asIdeal.mp hx))
      intro a x hx b
      rw [Set.mem_singleton_iff.mp hx]
      exact AddMonoidHom.mem_ker.mpr (hf a b)
    rw [Ideal.mem_bot]
    refine Submodule.mul_induction_on hw (fun x hx y hy ↦ ?_) ?_
    · refine vanish (AddMonoidHom.mulLeft (x * y)) hz fun c d ↦ ?_
      rw [AddMonoidHom.coe_mulLeft, mul_assoc]
      refine vanish (AddMonoidHom.mulRight (y * (c * e * d))) hx fun a b ↦ ?_
      have hmem : he.compress (b * y * c) ∈ he.cornerIdeal I := by
        rw [mem_cornerIdeal, val_compress]
        exact I.mul_mem_right e (I.mul_mem_left e (I.mul_mem_right c (I.mul_mem_left b hy)))
      have hzero : he.compress (b * y * c) = 0 := Ideal.mem_bot.mp (h hmem)
      rw [AddMonoidHom.mulRight_apply]
      calc
        a * e * b * (y * (c * e * d)) = a * (he.compress (b * y * c)).val * d := by
          simp only [val_compress, mul_assoc]
        _ = 0 := by rw [hzero, Corner.val_zero, mul_zero, zero_mul]
    · intro x y hx hy
      rw [add_mul, hx, hy, add_zero]
  · intro h x hx
    have he' : e ∈ (TwoSidedIdeal.span {e}).asIdeal :=
      TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_singleton e))
    have hzero := h _ (Ideal.mul_mem_mul he' ((he.mem_cornerIdeal _ _).mp hx)) _ he'
    rw [he.mul_corner_val, he.corner_val_mul] at hzero
    exact Ideal.mem_bot.mpr (Subtype.ext (Ideal.mem_bot.mp hzero))

/-- The radical of `eAe` vanishes exactly when `J (rad A) J = 0` for `J = AeA`. -/
theorem jacobson_corner_eq_bot_iff :
    Ring.jacobson he.Corner = ⊥ ↔
      (TwoSidedIdeal.span {e}).asIdeal * Ring.jacobson A *
        (TwoSidedIdeal.span {e}).asIdeal = ⊥ := by
  rw [he.jacobson_corner, he.cornerIdeal_eq_bot_iff]

/-- **The radical quotient of a corner ring is the corner of the radical quotient**:
`eAe ⧸ J(eAe) ≃ ē (A ⧸ J(A)) ē`, where `ē` is the image of `e`. -/
noncomputable def cornerQuotientJacobsonEquiv :
    (he.Corner ⧸ Ring.jacobson he.Corner) ≃+*
      (he.map (Ideal.Quotient.mk (Ring.jacobson A))).Corner :=
  (Ideal.quotEquivOfEq he.jacobson_corner).trans (he.cornerQuotientEquiv (Ring.jacobson A))

@[simp]
theorem cornerQuotientJacobsonEquiv_mk (x : he.Corner) :
    he.cornerQuotientJacobsonEquiv (Ideal.Quotient.mk _ x) =
      he.cornerQuotientHom (Ring.jacobson A) x := by
  simp [cornerQuotientJacobsonEquiv]

end IsIdempotentElem
