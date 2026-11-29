/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.Quotient
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder

/-!
# The element `ζ - 1` up to units

Let `p` be a prime and `ζ` a primitive `p ^ (k + 1)`-th root of unity in a domain `A`.
Evaluating the cyclotomic polynomial `Φ_{p ^ (k + 1)} = ∏ (X - η)`, the product over the primitive
`p ^ (k + 1)`-th roots `η`, at `1` gives `p = ∏ (1 - η)`, and each `1 - η` is associated to
`ζ - 1`. Hence `p` is associated to `(ζ - 1) ^ φ(p ^ (k + 1))`, and `ζ - 1` is a unit exactly
when `p` is; in a domain of characteristic zero integral over `ℤ`, such as a ring of integers, it
is therefore not a unit. When `ζ` has order `p` the exponent is `p - 1`, and every valuation of
`A` takes the value `v(ζ - 1) ^ (p - 1)` at `p`, which is how the valuation normalised by
`v(p) = 1` is read off from one normalised by `v(ζ - 1) = 1`. The same identity holds for an
element `ζ` with `ζ ^ p = 1` of an arbitrary commutative ring and a valuation `v` with
`v(ζ - 1) ≠ 0`, since `v` factors through the domain `A ⧸ supp v`.

Mathlib proves the prime-level case for the ring of integers of a `p`-th cyclotomic field
(`IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime`); here it is proved at prime-power
level in an arbitrary domain, by the same argument.

Away from the order of the root of unity the picture is the opposite: if `ζ ≠ 1` satisfies
`ζ ^ n = 1` and `n` is a unit of `A`, then `ζ - 1` divides `n` (Mathlib's
`sub_one_dvd_natCast_of_pow_eq_one`) and so is itself a unit. For a character `χ` of order prime to
`p` with values in a `p`-adic integer ring, this makes `1 - χ(φ)⁻¹` a unit whenever `χ(φ) ≠ 1`.
Invertibility of `n` is needed: `1 - (-1) = 2` is not a unit of `ℤ_[2]`.

## Main results

* `IsPrimitiveRoot.associated_sub_one_pow_totient_prime_pow`: for a primitive `p ^ (k + 1)`-th
  root of unity, `(ζ - 1) ^ φ(p ^ (k + 1))` is associated to `p`.
* `IsPrimitiveRoot.isUnit_sub_one_iff_isUnit_natCast`: for a primitive `p ^ (k + 1)`-th root of
  unity, `ζ - 1` is a unit exactly when `p` is.
* `IsPrimitiveRoot.not_isUnit_sub_one`: for a primitive `p ^ (k + 1)`-th root of unity in a
  domain of characteristic zero integral over `ℤ`, `ζ - 1` is not a unit.
* `IsPrimitiveRoot.associated_sub_one_pow_prime`: `(ζ - 1) ^ (p - 1)` is associated to `p`.
* `IsPrimitiveRoot.of_pow_eq_one_of_valuation_sub_one_ne_zero`: for a prime `p`, an element `ζ`
  with `ζ ^ p = 1` and `v(ζ - 1) ≠ 0` for a valuation `v` is a primitive `p`-th root of unity.
* `IsPrimitiveRoot.valuation_natCast_eq_valuation_sub_one_pow`: a valuation `v ≤ 1` on `A`
  satisfies `v(p) = v(ζ - 1) ^ (p - 1)`.
* `TauCeti.valuation_natCast_eq_valuation_sub_one_pow_of_pow_eq_one`: for `ζ ^ p = 1` in a
  commutative ring and a valuation `v` with `v(ζ - 1) ≠ 0`, `v(p) = v(ζ - 1) ^ (p - 1)`.
* `TauCeti.valuation_natCast_eq_exp_of_pow_eq_one`: if moreover `v` has values in `ℤᵐ⁰` and
  `v(ζ - 1) = exp(-1)`, then `v(p) = exp(-(p - 1))`.
* `TauCeti.isUnit_sub_one_of_pow_eq_one`, `TauCeti.isUnit_one_sub_of_pow_eq_one`: `ζ - 1` and
  `1 - ζ` are units for a root of unity `ζ ≠ 1` of invertible order.
-/

public section

open Polynomial in
/-- If `ζ` is a primitive `p ^ (k + 1)`-th root of unity in a domain `A` and `p` is prime, then
`(ζ - 1) ^ φ(p ^ (k + 1))` is associated to `p`. -/
theorem IsPrimitiveRoot.associated_sub_one_pow_totient_prime_pow {A : Type*} [CommRing A]
    [IsDomain A] {p k : ℕ} [hp : Fact p.Prime] {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    Associated ((ζ - 1) ^ (p ^ (k + 1)).totient) (p : A) := by
  rw [← eval_one_cyclotomic_prime_pow (R := A) (p := p) k,
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [← hζ.card_primitiveRoots, ← Finset.prod_const]
  refine Associated.prod _ _ _ fun η hη ↦ ?_
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨i, -, hi, rfl⟩ := hζ.isPrimitiveRoot_iff.mp (isPrimitiveRoot_of_mem_primitiveRoots hη)
  simpa using (hζ.associated_sub_one_pow_sub_one_of_coprime hi).neg_right

/-- If `ζ` is a primitive `p ^ (k + 1)`-th root of unity in a domain `A` and `p` is prime, then
`ζ - 1` is a unit exactly when `p` is. -/
theorem IsPrimitiveRoot.isUnit_sub_one_iff_isUnit_natCast {A : Type*} [CommRing A] [IsDomain A]
    {p k : ℕ} [hp : Fact p.Prime] {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    IsUnit (ζ - 1) ↔ IsUnit (p : A) := by
  rw [← hζ.associated_sub_one_pow_totient_prime_pow.isUnit_iff,
    isUnit_pow_iff (Nat.totient_pos.2 (pow_pos hp.out.pos _)).ne']

/-- If `ζ` is a primitive `p ^ (k + 1)`-th root of unity in a domain `A` of characteristic zero
that is integral over `ℤ`, such as the ring of integers of a field of characteristic zero, and `p`
is prime, then `ζ - 1` is not a unit, because `p` is not a unit of `ℤ`. -/
theorem IsPrimitiveRoot.not_isUnit_sub_one {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsIntegral ℤ A] {p k : ℕ} [hp : Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) : ¬IsUnit (ζ - 1) := by
  -- `ℤ → A` is injective and integral, so it reflects units.
  rw [hζ.isUnit_sub_one_iff_isUnit_natCast, ← map_natCast (algebraMap ℤ A), isUnit_map_iff,
    Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast]
  exact hp.out.ne_one

/-- If `ζ` is a primitive `p`-th root of unity in a domain `A` and `p` is prime, then
`(ζ - 1) ^ (p - 1)` is associated to `p`. -/
theorem IsPrimitiveRoot.associated_sub_one_pow_prime {A : Type*} [CommRing A] [IsDomain A]
    {p : ℕ} [hp : Fact p.Prime] {ζ : A} (hζ : IsPrimitiveRoot ζ p) :
    Associated ((ζ - 1) ^ (p - 1)) (p : A) := by
  have hζ' : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa using hζ
  simpa [Nat.totient_prime hp.out] using hζ'.associated_sub_one_pow_totient_prime_pow

/-- For a prime `p`, an element `ζ` of a commutative ring with `ζ ^ p = 1` and `v(ζ - 1) ≠ 0`
for a valuation `v` is not `1`, so it is a primitive `p`-th root of unity. -/
theorem IsPrimitiveRoot.of_pow_eq_one_of_valuation_sub_one_ne_zero {A Γ₀ : Type*} [CommRing A]
    [LinearOrderedCommMonoidWithZero Γ₀] {p : ℕ} [Fact p.Prime] {ζ : A} (v : Valuation A Γ₀)
    (h : ζ ^ p = 1) (hv : v (ζ - 1) ≠ 0) : IsPrimitiveRoot ζ p :=
  of_pow_eq_one_of_ne_one h fun h1 ↦ hv (by rw [h1, sub_self, map_zero])

/-- If `ζ` is a primitive `p`-th root of unity in a domain `A` and `p` is prime, then every
valuation `v` of `A` bounded by `1` satisfies `v(p) = v(ζ - 1) ^ (p - 1)`. -/
theorem IsPrimitiveRoot.valuation_natCast_eq_valuation_sub_one_pow {A : Type*} [CommRing A]
    [IsDomain A] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ} [Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ p) (v : Valuation A Γ₀) (hv : ∀ a, v a ≤ 1) :
    v (p : A) = v (ζ - 1) ^ (p - 1) := by
  obtain ⟨u, hu⟩ := hζ.associated_sub_one_pow_prime
  have hu1 : v (u : A) = 1 := by
    refine le_antisymm (hv _) ?_
    calc (1 : Γ₀) = v (u : A) * v (u⁻¹ : Aˣ) := by rw [← map_mul, Units.mul_inv, map_one]
      _ ≤ v (u : A) := mul_le_of_le_one_right' (hv _)
  rw [← hu, map_mul, hu1, mul_one, map_pow]

namespace TauCeti

/-- For a prime `p`, if `ζ ^ p = 1` in a commutative ring `A` and a valuation `v` does not vanish
at `ζ - 1`, then `v(p) = v(ζ - 1) ^ (p - 1)`. Neither a domain nor a bound `v ≤ 1` is needed: `v`
factors through the domain `A ⧸ supp v`, and the image of `ζ` is a primitive `p`-th root of unity
in the subring of that domain where the valuation is at most `1`. -/
theorem valuation_natCast_eq_valuation_sub_one_pow_of_pow_eq_one {A Γ₀ : Type*} [CommRing A]
    [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ} [hp : Fact p.Prime] {ζ : A}
    (v : Valuation A Γ₀) (h : ζ ^ p = 1) (hv : v (ζ - 1) ≠ 0) :
    v (p : A) = v (ζ - 1) ^ (p - 1) := by
  have : Nontrivial Γ₀ := ⟨⟨_, _, hv⟩⟩
  set w := v.onQuot le_rfl
  have hw (a : A) : w (Ideal.Quotient.mk v.supp a) = v a := rfl
  -- `v ζ = 1`, since `v ζ ^ p = 1`, so the image `η` of `ζ` lies in the subring `w.integer`.
  have hζ : Ideal.Quotient.mk v.supp ζ ∈ w.integer := by
    rw [Valuation.mem_integer_iff, hw, ← pow_le_one_iff hp.out.ne_zero, ← map_pow, h, map_one]
  set η : w.integer := ⟨_, hζ⟩
  set u := w.comap w.integer.subtype
  have hu1 : u (η - 1) = v (ζ - 1) := by
    change w (Ideal.Quotient.mk v.supp ζ - 1) = _
    rw [← map_one (Ideal.Quotient.mk v.supp), ← map_sub, hw]
  have hup : u (p : w.integer) = v (p : A) := by
    change w ((p : w.integer) : A ⧸ v.supp) = _
    rw [Subring.coe_natCast, ← map_natCast (Ideal.Quotient.mk v.supp), hw]
  have hη : IsPrimitiveRoot η p :=
    IsPrimitiveRoot.of_pow_eq_one_of_valuation_sub_one_ne_zero u
      (Subtype.ext (by simp [η, ← map_pow, h])) (hu1 ▸ hv)
  -- In the domain `w.integer`, `p` is `(η - 1) ^ (p - 1)` times a unit, which has valuation `1`.
  obtain ⟨c, hc⟩ := hη.associated_sub_one_pow_prime
  have hc1 : u (c : w.integer) = 1 := by
    refine le_antisymm (c : w.integer).property ?_
    calc (1 : Γ₀) = u (c : w.integer) * u (c⁻¹ : (w.integer)ˣ) := by
          rw [← map_mul, Units.mul_inv, map_one]
      _ ≤ u (c : w.integer) := mul_le_of_le_one_right' (c⁻¹ : (w.integer)ˣ).val.property
  rw [← hup, ← hu1, ← hc, map_mul, hc1, mul_one, map_pow]

open scoped WithZero in
/-- For a prime `p`, if `ζ ^ p = 1` in a commutative ring `A` and a valuation `v` with values in
`ℤᵐ⁰` gives `ζ - 1` the value `exp(-1)`, then `v(p) = exp(-(p - 1))`: `p` has additive valuation
`p - 1`. -/
theorem valuation_natCast_eq_exp_of_pow_eq_one {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    {ζ : A} (v : Valuation A ℤᵐ⁰) (h : ζ ^ p = 1) (hv : v (ζ - 1) = WithZero.exp (-1)) :
    v (p : A) = WithZero.exp (-((p - 1 : ℕ) : ℤ)) := by
  rw [valuation_natCast_eq_valuation_sub_one_pow_of_pow_eq_one v h (hv ▸ WithZero.exp_ne_zero),
    hv, ← WithZero.exp_nsmul, smul_neg, nsmul_one]

/-- **`ζ - 1` is a unit for a root of unity `ζ ≠ 1` of invertible order**: in a domain `A`, if
`ζ ^ n = 1`, `ζ ≠ 1` and `n` is a unit of `A`, then `ζ - 1` is a unit, since it divides `n`. -/
theorem isUnit_sub_one_of_pow_eq_one {A : Type*} [CommRing A] [IsDomain A] {ζ : A} {n : ℕ}
    (hζ : ζ ^ n = 1) (hζ1 : ζ ≠ 1) (hn : IsUnit (n : A)) : IsUnit (ζ - 1) :=
  isUnit_of_dvd_unit (sub_one_dvd_natCast_of_pow_eq_one hζ hζ1) hn

/-- **`1 - ζ` is a unit for a root of unity `ζ ≠ 1` of invertible order**: in a domain `A`, if
`ζ ^ n = 1`, `ζ ≠ 1` and `n` is a unit of `A`, then `1 - ζ` is a unit. -/
theorem isUnit_one_sub_of_pow_eq_one {A : Type*} [CommRing A] [IsDomain A] {ζ : A} {n : ℕ}
    (hζ : ζ ^ n = 1) (hζ1 : ζ ≠ 1) (hn : IsUnit (n : A)) : IsUnit (1 - ζ) := by
  simpa using (isUnit_sub_one_of_pow_eq_one hζ hζ1 hn).neg

end TauCeti
