/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

/-!
# Extending a ring homomorphism to the fractions with integral image

Let `f : A → B` and `i : A → C` be homomorphisms of commutative rings, with `i` injective, and let
`S` be a submonoid of `A` whose image under `f` consists of non-zero-divisors. An element `c` of
`C` is a fraction with denominator in `S` if `i s * c = i a` for some `s ∈ S` and `a ∈ A`. Its
expected image `f a / f s` is an element of `B` exactly when `f s` divides `f a`. The elements for
which this happens form a subring `f.regularFractions i S` of `C` containing the image of `A`, and
`c ↦ f a / f s` is a ring homomorphism from it to `B` extending `f`. It does not depend on the
presentation of `c` as a fraction.

The point is that `f s` need not be a unit, so `f` need not extend to the localization `S⁻¹ A`:
the singularities may cancel in particular fractions. The motivating case is the specialization at
`q = 1` of rational functions such as `(q - 1) / (q ^ n - 1)`.

## Main definitions

* `RingHom.regularFractions`: the subring of fractions with integral image.
* `RingHom.regularFractionsMap`: the extension of `f` to this subring.

## Main results

* `RingHom.regularFractionsMap_eq_iff`: the value of the extension, from any presentation as a
  fraction.
* `RingHom.regularFractionsMap_map`: the extension restricts to `f`.
* `RingHom.regularFractionsMap_unique`: it is the only ring homomorphism restricting to `f`.
-/

public section

open scoped nonZeroDivisors

namespace RingHom

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (i : A →+* C)
  (S : Submonoid A)

/-- The subring of `C` of the fractions with denominator in `S` and integral image under `f`: the
elements `c` with `i s * c = i a` for some `s ∈ S` and `a ∈ A` such that `f s` divides `f a`. -/
def regularFractions : Subring C where
  carrier := {c | ∃ s ∈ S, ∃ a, i s * c = i a ∧ f s ∣ f a}
  mul_mem' := by
    rintro c d ⟨s, hs, a, hc, ha⟩ ⟨t, ht, b, hd, hb⟩
    refine ⟨s * t, mul_mem hs ht, a * b, ?_, by simpa using mul_dvd_mul ha hb⟩
    rw [map_mul, map_mul, ← hc, ← hd]
    ring
  one_mem' := ⟨1, one_mem S, 1, by simp, by simp⟩
  add_mem' := by
    rintro c d ⟨s, hs, a, hc, ha⟩ ⟨t, ht, b, hd, hb⟩
    refine ⟨s * t, mul_mem hs ht, a * t + s * b, ?_, ?_⟩
    · rw [map_mul, map_add, map_mul, map_mul, ← hc, ← hd]
      ring
    · simpa using dvd_add (mul_dvd_mul_right ha (f t)) (mul_dvd_mul_left (f s) hb)
  zero_mem' := ⟨1, one_mem S, 0, by simp, by simp⟩
  neg_mem' := by
    rintro c ⟨s, hs, a, hc, ha⟩
    exact ⟨s, hs, -a, by simp [hc], by simpa only [map_neg, dvd_neg] using ha⟩

variable {f i S}

/-- Membership in the regular fractions, unfolded: some presentation of `c` as a fraction `a / s`
with `s ∈ S` has `f s ∣ f a`. -/
theorem mem_regularFractions {c : C} :
    c ∈ f.regularFractions i S ↔ ∃ s ∈ S, ∃ a, i s * c = i a ∧ f s ∣ f a := (Iff.rfl)

variable (f i S) in
/-- The image of `A` in `C` consists of regular fractions. -/
theorem map_mem_regularFractions (a : A) : i a ∈ f.regularFractions i S :=
  mem_regularFractions.2 ⟨1, one_mem S, a, by simp, by simp⟩

/-- A regular fraction `c` has an image `x` in `B` that satisfies `f t * x = f b` for every
presentation `i t * c = i b`, so that `x` does not depend on the presentation. -/
private theorem exists_forall_map_mul_eq (hi : Function.Injective i) (hS : S ≤ B⁰.comap f)
    (c : f.regularFractions i S) : ∃ x : B, ∀ t b : A, i t * c = i b → f t * x = f b := by
  obtain ⟨s, hs, a, hc, x, hx⟩ := mem_regularFractions.1 c.property
  refine ⟨x, fun t b hc' ↦ ?_⟩
  have h : t * a = s * b := hi <| by
    rw [map_mul, map_mul, ← hc, ← hc']
    ring
  rw [← mul_cancel_left_mem_nonZeroDivisors (hS hs), mul_left_comm, ← hx, ← map_mul, h, map_mul]

/-- The extension of a ring homomorphism `f : A → B` to the subring of regular fractions of `C`,
sending `c` with `i s * c = i a` to the quotient `f a / f s` in `B`. Here `i : A → C` is injective
and `f` maps the denominators in `S` to non-zero-divisors. -/
noncomputable def regularFractionsMap (hi : Function.Injective i) (hS : S ≤ B⁰.comap f) :
    f.regularFractions i S →+* B :=
  have key c := (exists_forall_map_mul_eq hi hS c).choose_spec
  { toFun c := (exists_forall_map_mul_eq hi hS c).choose
    map_one' := by simpa using key 1 1 1 (by simp)
    map_zero' := by simpa using key 0 1 0 (by simp)
    map_mul' c d := by
      obtain ⟨s, hs, a, hc, -⟩ := mem_regularFractions.1 c.property
      obtain ⟨t, ht, b, hd, -⟩ := mem_regularFractions.1 d.property
      rw [← mul_cancel_left_mem_nonZeroDivisors (hS (mul_mem hs ht)), key (c * d) (s * t) (a * b),
        map_mul, map_mul, ← key c s a hc, ← key d t b hd]
      · ring
      · rw [map_mul, map_mul, ← hc, ← hd, Subring.coe_mul]
        ring
    map_add' c d := by
      obtain ⟨s, hs, a, hc, -⟩ := mem_regularFractions.1 c.property
      obtain ⟨t, ht, b, hd, -⟩ := mem_regularFractions.1 d.property
      rw [← mul_cancel_left_mem_nonZeroDivisors (hS (mul_mem hs ht)),
        key (c + d) (s * t) (a * t + s * b), map_mul, map_add, map_mul, map_mul, ← key c s a hc,
        ← key d t b hd]
      · ring
      · rw [map_mul, map_add, map_mul, map_mul, ← hc, ← hd, Subring.coe_add]
        ring }

/-- The defining property of the extension `F`: if `i s * c = i a`, then `f s * F c = f a`. The
denominator `s` need not lie in `S`. -/
theorem map_mul_regularFractionsMap (hi : Function.Injective i) (hS : S ≤ B⁰.comap f)
    {c : f.regularFractions i S} {s a : A} (h : i s * c = i a) :
    f s * regularFractionsMap hi hS c = f a :=
  (exists_forall_map_mul_eq hi hS c).choose_spec s a h

/-- The value of the extension at a fraction `i s * c = i a` with `s ∈ S` is the unique `b` such
that `f s * b = f a`. -/
theorem regularFractionsMap_eq_iff (hi : Function.Injective i) (hS : S ≤ B⁰.comap f)
    {c : f.regularFractions i S} {s a : A} (hs : s ∈ S) (h : i s * c = i a) {b : B} :
    regularFractionsMap hi hS c = b ↔ f s * b = f a := by
  rw [← map_mul_regularFractionsMap hi hS h, mul_cancel_left_mem_nonZeroDivisors (hS hs), eq_comm]

/-- The extension to the regular fractions restricts to `f` on `A`. -/
@[simp] theorem regularFractionsMap_map (hi : Function.Injective i) (hS : S ≤ B⁰.comap f) (a : A) :
    regularFractionsMap hi hS ⟨i a, f.map_mem_regularFractions i S a⟩ = f a := by
  simpa using map_mul_regularFractionsMap hi hS
    (c := ⟨i a, f.map_mem_regularFractions i S a⟩) (s := 1) (a := a) (by simp)

/-- The extension to the regular fractions is the only ring homomorphism that restricts to `f` on
`A`. -/
theorem regularFractionsMap_unique (hi : Function.Injective i) (hS : S ≤ B⁰.comap f)
    {g : f.regularFractions i S →+* B}
    (hg : ∀ a, g ⟨i a, f.map_mem_regularFractions i S a⟩ = f a) :
    g = regularFractionsMap hi hS := by
  ext c
  obtain ⟨s, hs, a, hc, -⟩ := mem_regularFractions.1 c.property
  refine ((regularFractionsMap_eq_iff hi hS hs hc).2 ?_).symm
  rw [← hg s, ← hg a, ← map_mul]
  exact congrArg g (Subtype.ext (by simpa only [Subring.coe_mul] using hc))

end RingHom
