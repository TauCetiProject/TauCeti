/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# The relative norm of a fractional ideal

Let `B / A` be a finite extension of Dedekind domains, torsion-free as an `A`-module, with
fraction fields `L` and `K`. Mathlib's relative ideal norm `Ideal.relNorm A : Ideal B →*₀ Ideal A`
is multiplicative, so it extends uniquely to the fractional ideals, which form a group with zero:
a fractional ideal `I` of `B` is a quotient `J / (a)` of an integral ideal `J` by a principal
integral ideal `(a)`, `a ≠ 0`, and its relative norm is `N(J) / N((a))`. The quotient does not
depend on the presentation of `I`, because two presentations `J / (a) = J' / (a')` satisfy
`(a') J = (a) J'` in `B`, and `Ideal.relNorm` is multiplicative.

This file defines the relative norm `FractionalIdeal.relNorm A K` from fractional ideals of `B` in
`L` to fractional ideals of `A` in `K`, and proves that it extends `Ideal.relNorm`, is transitive
in towers, preserves the absolute norm, and sends the principal fractional ideal of `x ∈ L` to the
principal fractional ideal of the field norm `N_{L/K}(x)`. These are the finite-place half of the
norm of hermitian line bundles along an extension of number fields.

The construction follows Mathlib's `FractionalIdeal.absNorm` (in
`Mathlib.RingTheory.FractionalIdeal.Norm`): the value on `I` is the norm of `I.num` divided by the
norm of `I.den`, and independence of the presentation is the analogue of
`FractionalIdeal.absNorm_div_norm_eq_absNorm_div_norm`.

## Main definitions

* `FractionalIdeal.relNorm A K`: the relative norm `FractionalIdeal B⁰ L →*₀ FractionalIdeal A⁰ K`.

## Main results

* `FractionalIdeal.relNorm_apply`: the defining formula `N(I) = N(I.num) / N((I.den))`.
* `FractionalIdeal.relNorm_eq_div`: `N(I) = N(J) / N((a))` whenever `(a) I = J`.
* `FractionalIdeal.relNorm_coeIdeal`: the relative norm extends `Ideal.relNorm`.
* `FractionalIdeal.relNorm_spanSingleton`: `N((x)) = (N_{L/K} x)`.
* `FractionalIdeal.relNorm_relNorm`: transitivity in a tower `C / B / A`.
* `FractionalIdeal.absNorm_relNorm`: the relative norm preserves the absolute norm.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer (1999), Ch. III, §1,
  Definition 1.5 (the norm of a fractional ideal, there defined prime by prime).
-/

public noncomputable section

open scoped nonZeroDivisors

namespace FractionalIdeal

variable (A K : Type*) [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K]
variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]

/-- The relative norm of a nonzero principal integral ideal is a nonzero fractional ideal. -/
theorem coeIdeal_relNorm_span_singleton_ne_zero {a : B} (ha : a ≠ 0) :
    (Ideal.relNorm A (Ideal.span {a}) : FractionalIdeal A⁰ K) ≠ 0 := by
  rw [Ne, coeIdeal_eq_zero, Ideal.relNorm_eq_bot_iff, Ideal.span_singleton_eq_bot]
  exact ha

/-- Two presentations `(a) I = J` and `(a') I = J'` of a fractional ideal `I` give the same
quotient `N(J) / N((a)) = N(J') / N((a'))` of relative norms. -/
private theorem coeIdeal_relNorm_div_eq {I : FractionalIdeal B⁰ L} {a a' : B} {J J' : Ideal B}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (h : spanSingleton B⁰ (algebraMap B L a) * I = J)
    (h' : spanSingleton B⁰ (algebraMap B L a') * I = J') :
    (Ideal.relNorm A J : FractionalIdeal A⁰ K) / (Ideal.relNorm A (Ideal.span {a})) =
      (Ideal.relNorm A J' : FractionalIdeal A⁰ K) / (Ideal.relNorm A (Ideal.span {a'})) := by
  -- Both `(a') J` and `(a) J'` are `(a) (a') I`, so they agree as integral ideals.
  have hJ : J * Ideal.span {a'} = J' * Ideal.span {a} := by
    refine (coeIdeal_inj (K := L)).mp ?_
    rw [coeIdeal_mul, coeIdeal_mul, coeIdeal_span_singleton, coeIdeal_span_singleton, ← h, ← h']
    ring
  rw [div_eq_div_iff (coeIdeal_relNorm_span_singleton_ne_zero A K ha)
    (coeIdeal_relNorm_span_singleton_ne_zero A K ha'), ← coeIdeal_mul, ← coeIdeal_mul, ← map_mul,
    ← map_mul, hJ]

/-- The **relative norm** of a fractional ideal, extending `Ideal.relNorm A` multiplicatively:
the fractional ideal `I = J / (a)` of `B`, with `J` integral and `a ≠ 0`, has relative norm
`N(J) / N((a))`. It is computed here from the presentation `(I.den) I = I.num`, and
`FractionalIdeal.relNorm_eq_div` computes it from any other. -/
def relNorm : FractionalIdeal B⁰ L →*₀ FractionalIdeal A⁰ K where
  toFun I := (Ideal.relNorm A I.num : FractionalIdeal A⁰ K) /
    (Ideal.relNorm A (Ideal.span {(I.den : B)}))
  map_zero' := by
    rw [num_zero_eq (IsFractionRing.injective B L), Submodule.zero_eq_bot, Ideal.relNorm_bot,
      coeIdeal_bot, zero_div]
  map_one' := by
    rw [coeIdeal_relNorm_div_eq A K (nonZeroDivisors.coe_ne_zero _) one_ne_zero
      (den_mul_self_eq_num' B⁰ L 1) (by rw [map_one, map_one, mul_one, coeIdeal_top]),
      Ideal.span_singleton_one, Ideal.relNorm_top, coeIdeal_top, div_one]
  map_mul' I J := by
    have h : spanSingleton B⁰ (algebraMap B L ((I.den : B) * J.den)) * (I * J) =
        ((I.num * J.num : Ideal B) : FractionalIdeal B⁰ L) := by
      rw [coeIdeal_mul, ← den_mul_self_eq_num' B⁰ L I, ← den_mul_self_eq_num' B⁰ L J, map_mul,
        map_mul]
      ring
    rw [coeIdeal_relNorm_div_eq A K (nonZeroDivisors.coe_ne_zero _)
      (mul_ne_zero (nonZeroDivisors.coe_ne_zero _) (nonZeroDivisors.coe_ne_zero _))
      (den_mul_self_eq_num' B⁰ L (I * J)) h, ← Ideal.span_singleton_mul_span_singleton, map_mul,
      map_mul, coeIdeal_mul, coeIdeal_mul, mul_div_mul_comm]

variable {A K}

/-- The defining formula of the relative norm of a fractional ideal: `N(I) = N(I.num) / N((I.den))`,
from the presentation `(I.den) I = I.num`. -/
theorem relNorm_apply (I : FractionalIdeal B⁰ L) :
    relNorm A K I = (Ideal.relNorm A I.num : FractionalIdeal A⁰ K) /
      (Ideal.relNorm A (Ideal.span {(I.den : B)})) := by
  rfl

/-- The relative norm of a fractional ideal from any presentation `(a) I = J` with `J` integral
and `a ≠ 0`: it is `N(J) / N((a))`. -/
theorem relNorm_eq_div {I : FractionalIdeal B⁰ L} {a : B} (ha : a ≠ 0) {J : Ideal B}
    (h : spanSingleton B⁰ (algebraMap B L a) * I = J) :
    relNorm A K I =
      (Ideal.relNorm A J : FractionalIdeal A⁰ K) / (Ideal.relNorm A (Ideal.span {a})) := by
  rw [relNorm_apply]
  exact coeIdeal_relNorm_div_eq A K (nonZeroDivisors.coe_ne_zero _) ha
    (den_mul_self_eq_num' B⁰ L I) h

/-- The relative norm of a fractional ideal extends the relative norm of integral ideals. -/
@[simp]
theorem relNorm_coeIdeal (J : Ideal B) :
    relNorm A K (J : FractionalIdeal B⁰ L) = Ideal.relNorm A J := by
  rw [relNorm_eq_div one_ne_zero (by rw [map_one, map_one, one_mul]),
    Ideal.span_singleton_one, Ideal.relNorm_top, coeIdeal_top, div_one]

section spanSingleton

variable [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
  [FiniteDimensional K L]

/-- The relative norm of the principal fractional ideal `(x)` is the principal fractional ideal of
the field norm `N_{L/K}(x)`. -/
@[simp]
theorem relNorm_spanSingleton (x : L) :
    relNorm A K (spanSingleton B⁰ x) = spanSingleton A⁰ (Algebra.norm K x) := by
  have : IsIntegralClosure B A L := .of_isIntegrallyClosed B A L
  -- Write `x = b / a` with `a, b ∈ B` and `a ≠ 0`, so that `(a) (x) = (b)`.
  obtain ⟨b, a, ha₀, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have ha : a ≠ 0 := nonZeroDivisors.ne_zero ha₀
  have ha' : algebraMap B L a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha₀
  rw [relNorm_eq_div ha (J := Ideal.span {b}) (by
      rw [← map_mul, mul_div_cancel₀ _ ha', coeIdeal_span_singleton]),
    Ideal.relNorm_singleton, Ideal.relNorm_singleton, coeIdeal_span_singleton,
    coeIdeal_span_singleton, Algebra.algebraMap_intNorm (L := L),
    Algebra.algebraMap_intNorm (L := L), map_div' (Algebra.norm K) (Algebra.norm_inv (K := K)),
    spanSingleton_div_spanSingleton K]

end spanSingleton

/-- **Transitivity of the relative norm** of fractional ideals in a tower of Dedekind domains
`C / B / A`. -/
theorem relNorm_relNorm {C M : Type*} [CommRing C] [IsDedekindDomain C] [Field M] [Algebra C M]
    [IsFractionRing C M] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Module.Finite B C]
    [Module.Finite A C] [Module.IsTorsionFree B C] [Module.IsTorsionFree A C]
    (I : FractionalIdeal C⁰ M) :
    relNorm A K (relNorm B L I) = relNorm A K I := by
  -- Both sides are `N(I.num) / N((I.den))`, by `Ideal.relNorm_relNorm` on the two integral ideals.
  rw [relNorm_apply (A := B) (K := L), map_div₀, relNorm_coeIdeal, relNorm_coeIdeal,
    Ideal.relNorm_relNorm, Ideal.relNorm_relNorm, relNorm_apply]

/-- **The relative norm preserves the absolute norm** of a fractional ideal. -/
theorem absNorm_relNorm [Module.Free ℤ A] [Module.Finite ℤ A] [Module.Free ℤ B]
    [Module.Finite ℤ B] (I : FractionalIdeal B⁰ L) :
    absNorm (relNorm A K I) = absNorm I := by
  have : Ring.HasFiniteQuotients B := .of_module_finite ℤ B
  have hden : (Ideal.absNorm (Ideal.span {(I.den : B)}) : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.coe_ne_zero I.den
  -- Taking absolute norms in `(I.den) I = I.num` computes `absNorm I`.
  have hI := congrArg absNorm (den_mul_self_eq_num' B⁰ L I)
  rw [map_mul, ← coeIdeal_span_singleton, coeIdeal_absNorm, coeIdeal_absNorm] at hI
  rw [relNorm_apply, map_div₀, coeIdeal_absNorm, coeIdeal_absNorm, Ideal.absNorm_relNorm,
    Ideal.absNorm_relNorm, ← hI, mul_div_cancel_left₀ _ hden]

end FractionalIdeal
