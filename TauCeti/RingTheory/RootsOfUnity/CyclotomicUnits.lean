/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.Valuation.Quotient
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder

/-!
# The element `ζ - 1` up to units

Let `p` be a prime and `ζ` a primitive `p ^ (k + 1)`-th root of unity in a domain `A`.
Evaluating the cyclotomic polynomial `Φ_{p ^ (k + 1)} = ∏ (X - η)`, the product over the primitive
`p ^ (k + 1)`-th roots `η`, at `1` gives `p = ∏ (1 - η)`, and each `1 - η` is associated to
`ζ - 1`. Hence `p` is associated to `(ζ - 1) ^ φ(p ^ (k + 1))`. That `ζ - 1` divides `p` and is a
unit exactly when `p` is holds more generally at any root of `Φ_{p ^ (k + 1)}` in a commutative
ring (`Polynomial.sub_one_dvd_natCast_of_isRoot_cyclotomic`,
`Polynomial.isUnit_sub_one_iff_of_isRoot_cyclotomic`); in a domain of characteristic zero
integral over `ℤ`, such as a ring of integers, `ζ - 1` is therefore not a unit. When `ζ` has order
`p` the exponent is `p - 1`, and every valuation of `A` takes the value `v(ζ - 1) ^ (p - 1)` at
`p`, which is how the valuation normalised by `v(p) = 1` is read off from one normalised by
`v(ζ - 1) = 1`. The same identity holds for an element `ζ` with `ζ ^ p = 1` of an arbitrary
commutative ring and a valuation `v` with `v(ζ - 1) ≠ 0`, since `v` factors through the domain
`A ⧸ supp v`.

Mathlib proves the prime-level case for the ring of integers of a `p`-th cyclotomic field
(`IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime`); here it is proved at prime-power
level in an arbitrary domain, by the same argument.

In a field, two conjugates of `1 - ζ` differ by an integral factor: for a primitive `n`-th root of
unity `ζ` and `ξ = ζ ^ a`, the quotient `(1 - ξ) / (1 - ζ)` is integral. For `n > 1` it is the
geometric sum `∑_{i < a} ζ ^ i`, and exchanging the roles of `ζ` and a primitive `ξ` makes the
quotient a unit of the integral closure. For `n = 1` both roots are `1` and the quotient is `0`,
which is integral but not a unit.

Away from the order of the root of unity the picture is the opposite: if `ζ ≠ 1` satisfies
`ζ ^ n = 1` and `n` is a unit of `A`, then `ζ - 1` divides `n` (Mathlib's
`sub_one_dvd_natCast_of_pow_eq_one`) and so is itself a unit. For a character `χ` of order prime to
`p` with values in a `p`-adic integer ring, this makes `1 - χ(φ)⁻¹` a unit whenever `χ(φ) ≠ 1`.
Invertibility of `n` is needed: `1 - (-1) = 2` is not a unit of `ℤ_[2]`.

## Main results

* `IsPrimitiveRoot.associated_sub_one_pow_totient_prime_pow`: for a primitive `p ^ (k + 1)`-th
  root of unity, `(ζ - 1) ^ φ(p ^ (k + 1))` is associated to `p`.
* `IsPrimitiveRoot.not_isUnit_sub_one`: for a primitive `p ^ (k + 1)`-th root of unity in a
  domain of characteristic zero integral over `ℤ`, `ζ - 1` is not a unit.
* `IsPrimitiveRoot.associated_sub_one_pow_prime`: `(ζ - 1) ^ (p - 1)` is associated to `p`.
* `IsPrimitiveRoot.isIntegral_one_sub_div_one_sub`: for a primitive `n`-th root of unity `ζ` in a
  field and `ξ ^ n = 1`, the quotient `(1 - ξ) / (1 - ζ)` is integral.
* `IsPrimitiveRoot.of_pow_eq_one_of_valuation_sub_one_ne_zero`: for a prime `p`, an element `ζ`
  with `ζ ^ p = 1` and `v(ζ - 1) ≠ 0` for a valuation `v` is a primitive `p`-th root of unity.
* `IsPrimitiveRoot.valuation_natCast_eq_valuation_sub_one_pow`: a valuation `v ≤ 1` on `A`
  satisfies `v(p) = v(ζ - 1) ^ (p - 1)`.
* `Valuation.map_natCast_eq_map_sub_one_pow_of_pow_eq_one`: for `ζ ^ p = 1` in a
  commutative ring and a valuation `v` with `v(ζ - 1) ≠ 0`, `v(p) = v(ζ - 1) ^ (p - 1)`.
* `Valuation.map_natCast_eq_exp_of_pow_eq_one`: if moreover `v` has values in `ℤᵐ⁰` and
  `v(ζ - 1) = exp(-1)`, then `v(p) = exp(-(p - 1))`.
* `Valuation.map_sub_one_lt_one_of_pow_eq_one`: if `ℓ` is prime, `v ℓ < 1` and `z ^ ℓ = 1`, then
  `v (z - 1) < 1`.
* `TauCeti.isUnit_sub_one_of_pow_eq_one`, `TauCeti.isUnit_one_sub_of_pow_eq_one`: `ζ - 1` and
  `1 - ζ` are units for a root of unity `ζ ≠ 1` of invertible order.
* `TauCeti.isUnit_sub_of_pow_eq_one`: distinct roots of unity of invertible order differ by a unit;
  `TauCeti.pairwise_isUnit_sub_primitiveRoots` is the case of the primitive `n`-th roots of unity.
* `RingHom.isUnit_geom_sum_of_isLocalHom`: pulling back `IsPrimitiveRoot.geom_sum_isUnit`
  along a local ring homomorphism.
* `RingHom.mul_pow_sub_one_dvd_pow_sub_one_of_isLocalHom`,
  `RingHom.mul_apply_ofAdd_sub_one_dvd_apply_ofAdd_one_sub_one`: coprime and `ℚ≥0`-indexed
  cyclotomic divisibility pulled back along a local ring homomorphism.

## Provenance

* `RingHom.isUnit_geom_sum_of_isLocalHom`,
  `RingHom.mul_pow_sub_one_dvd_pow_sub_one_of_isLocalHom`, and
  `RingHom.mul_apply_ofAdd_sub_one_dvd_apply_ofAdd_one_sub_one` are adapted and generalized from
  `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
  (`New.Variety.CrysPeriodAlgebra.p_mul_teichmuller_sub_one_dvd`).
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

/-- For a primitive `p ^ (k + 1)`-th root of unity in a domain with `p` prime,
`(1 - ζ) ^ φ(p ^ (k + 1))` is associated to `p`. -/
theorem IsPrimitiveRoot.associated_one_sub_pow_totient_prime_pow {A : Type*} [CommRing A]
    [IsDomain A] {p k : ℕ} [Fact p.Prime] {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    Associated ((1 - ζ) ^ (p ^ (k + 1)).totient) (p : A) := by
  rw [← neg_sub]
  exact (Associated.refl _).neg_left.pow_pow.trans hζ.associated_sub_one_pow_totient_prime_pow

/-- If `ζ` is a primitive `p ^ (k + 1)`-th root of unity in a domain `A` of characteristic zero
that is integral over `ℤ`, such as the ring of integers of a field of characteristic zero, and `p`
is prime, then `ζ - 1` is not a unit, because `p` is not a unit of `ℤ`. -/
theorem IsPrimitiveRoot.not_isUnit_sub_one {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsIntegral ℤ A] {p k : ℕ} [hp : Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) : ¬IsUnit (ζ - 1) := by
  -- `ℤ → A` is injective and integral, so it reflects units.
  rw [Polynomial.isUnit_sub_one_iff_of_isRoot_cyclotomic
      (hζ.isRoot_cyclotomic (pow_pos hp.out.pos _)), ← map_natCast (algebraMap ℤ A),
    isUnit_map_iff, Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast]
  exact hp.out.ne_one

/-- If `ζ` is a primitive `p`-th root of unity in a domain `A` and `p` is prime, then
`(ζ - 1) ^ (p - 1)` is associated to `p`. -/
theorem IsPrimitiveRoot.associated_sub_one_pow_prime {A : Type*} [CommRing A] [IsDomain A]
    {p : ℕ} [hp : Fact p.Prime] {ζ : A} (hζ : IsPrimitiveRoot ζ p) :
    Associated ((ζ - 1) ^ (p - 1)) (p : A) := by
  have hζ' : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa using hζ
  simpa [Nat.totient_prime hp.out] using hζ'.associated_sub_one_pow_totient_prime_pow

/-- For a primitive `p`-th root of unity in a domain with `p` prime, the descent
element `1 - ζ` raised to the power `p - 1` is associated to `p`. -/
theorem IsPrimitiveRoot.associated_one_sub_pow_prime {A : Type*} [CommRing A] [IsDomain A]
    {p : ℕ} [hp : Fact p.Prime] {ζ : A} (hζ : IsPrimitiveRoot ζ p) :
    Associated ((1 - ζ) ^ (p - 1)) (p : A) := by
  have hζ' : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa using hζ
  simpa [Nat.totient_prime hp.out] using hζ'.associated_one_sub_pow_totient_prime_pow

/-- Under a ring homomorphism, the power formula for `1 - ζ` holds with a unit
coming from the source, even when the target is noncommutative. -/
theorem IsPrimitiveRoot.exists_one_sub_map_pow_eq_mul {A B F : Type*} [CommRing A] [IsDomain A]
    [Ring B] [FunLike F A B] [RingHomClass F A B] {p : ℕ} [Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ p) (φ : F) :
    ∃ u : Aˣ, (1 - φ ζ) ^ (p - 1) = ↑p * φ u := by
  obtain ⟨u, hu⟩ := hζ.associated_one_sub_pow_prime.symm
  refine ⟨u, ?_⟩
  simpa only [map_mul, map_natCast, map_pow, map_sub, map_one] using congrArg φ hu.symm

/-- If `ζ` is a primitive `n`-th root of unity in a field `K` and `ξ ^ n = 1`, then the cyclotomic
quotient `(1 - ξ) / (1 - ζ)` is integral over any ring `R`. For `n > 1`, writing `ξ = ζ ^ a`, it is
the geometric sum `∑_{i < a} ζ ^ i`, and applied in both directions to two primitive `n`-th roots of
unity it shows that their quotient is a unit of the integral closure of `R` in `K`. For `n = 1`
the quotient is `0 / 0 = 0`. -/
theorem IsPrimitiveRoot.isIntegral_one_sub_div_one_sub {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] {ζ ξ : K} {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n) (hξ : ξ ^ n = 1) :
    IsIntegral R ((1 - ξ) / (1 - ζ)) := by
  obtain ⟨a, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  rcases eq_or_ne ζ 1 with rfl | h1
  · simpa using isIntegral_zero
  rw [← neg_div_neg_eq, neg_sub, neg_sub, ← geom_sum_eq h1]
  exact IsIntegral.sum _ fun i _ ↦ (hζ.isIntegral (NeZero.pos n)).pow i

/-- For a prime `p`, an element `ζ` of a commutative ring with `ζ ^ p = 1` and `v(ζ - 1) ≠ 0`
for a valuation `v` is a primitive `p`-th root of unity. -/
theorem IsPrimitiveRoot.of_pow_eq_one_of_valuation_sub_one_ne_zero {A Γ₀ : Type*} [CommRing A]
    [LinearOrderedCommMonoidWithZero Γ₀] {p : ℕ} [Fact p.Prime] {ζ : A} (v : Valuation A Γ₀)
    (h : ζ ^ p = 1) (hv : v (ζ - 1) ≠ 0) : IsPrimitiveRoot ζ p :=
  of_pow_eq_one_of_ne_one h fun h1 ↦ hv (by rw [h1, sub_self, map_zero])

/-- If `ζ` is a primitive `p`-th root of unity in a domain `A` and `p` is prime, then every
valuation `v` of `A` bounded by `1` satisfies `v(p) = v(ζ - 1) ^ (p - 1)`. -/
theorem IsPrimitiveRoot.valuation_natCast_eq_valuation_sub_one_pow {A : Type*} [CommRing A]
    [IsDomain A] {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀] {p : ℕ} [Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ p) (v : Valuation A Γ₀) (hv : ∀ a, v a ≤ 1) :
    v (p : A) = v (ζ - 1) ^ (p - 1) := by
  obtain ⟨u, hu⟩ := hζ.associated_sub_one_pow_prime
  have hu1 : v (u : A) = 1 := by
    refine le_antisymm (hv _) ?_
    calc (1 : Γ₀) = v (u : A) * v (u⁻¹ : Aˣ) := by rw [← map_mul, Units.mul_inv, map_one]
      _ ≤ v (u : A) := mul_le_of_le_one_right' (hv _)
  rw [← hu, map_mul, hu1, mul_one, map_pow]

namespace Valuation

/-- For a prime `p`, if `ζ ^ p = 1` in a commutative ring `A` and a valuation `v` does not vanish
at `ζ - 1`, then `v(p) = v(ζ - 1) ^ (p - 1)`. -/
theorem map_natCast_eq_map_sub_one_pow_of_pow_eq_one {A Γ₀ : Type*} [CommRing A]
    [LinearOrderedCommMonoidWithZero Γ₀] {p : ℕ} [hp : Fact p.Prime] {ζ : A}
    (v : Valuation A Γ₀) (h : ζ ^ p = 1) (hv : v (ζ - 1) ≠ 0) :
    v (p : A) = v (ζ - 1) ^ (p - 1) := by
  have : Nontrivial Γ₀ := ⟨⟨_, _, hv⟩⟩
  set w := v.onQuot le_rfl
  have hw (a : A) : w (Ideal.Quotient.mk v.supp a) = v a := by
    rw [← Valuation.comap_apply, Valuation.onQuot_comap_eq]
  -- `v ζ = 1`, since `v ζ ^ p = 1`, so `w ≤ 1` on the subring `O` generated by the image of `ζ`.
  have hζ : w (Ideal.Quotient.mk v.supp ζ) ≤ 1 := by
    rw [hw, ← pow_le_one_iff hp.out.ne_zero, ← map_pow, h, map_one]
  set O := Subring.closure {Ideal.Quotient.mk v.supp ζ}
  have hle (x : A ⧸ v.supp) (hx : x ∈ O) : w x ≤ 1 := by
    induction hx using Subring.closure_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | zero => simp
    | one => simp
    | add x y _ _ hx hy => exact (w.map_add x y).trans (max_le hx hy)
    | neg x _ hx => rwa [Valuation.map_neg]
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one hx hy
  set η : O := ⟨_, Subring.subset_closure rfl⟩ with hη
  set u := w.comap O.subtype
  have hu (x : O) : u x = w x := by rw [Valuation.comap_apply, Subring.coe_subtype]
  have hu1 : u (η - 1) = v (ζ - 1) := by
    rw [hu, AddSubgroupClass.coe_sub, OneMemClass.coe_one, hη,
      ← _root_.map_one (Ideal.Quotient.mk v.supp), ← _root_.map_sub, hw]
  have hup : u (p : O) = v (p : A) := by
    rw [hu, Subring.coe_natCast, ← _root_.map_natCast (Ideal.Quotient.mk v.supp), hw]
  have hηp : IsPrimitiveRoot η p :=
    IsPrimitiveRoot.of_pow_eq_one_of_valuation_sub_one_ne_zero u
      (Subtype.ext (by simp [η, ← _root_.map_pow, h])) (hu1 ▸ hv)
  rw [← hup, ← hu1, hηp.valuation_natCast_eq_valuation_sub_one_pow u
    fun x ↦ hu x ▸ hle _ x.property]

open scoped WithZero in
/-- For a prime `p`, if `ζ ^ p = 1` in a commutative ring `A` and a valuation `v` with values in
`ℤᵐ⁰` gives `ζ - 1` the value `exp(-1)`, then `v(p) = exp(-(p - 1))`: `p` has additive valuation
`p - 1`. -/
theorem map_natCast_eq_exp_of_pow_eq_one {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    {ζ : A} (v : Valuation A ℤᵐ⁰) (h : ζ ^ p = 1) (hv : v (ζ - 1) = WithZero.exp (-1)) :
    v (p : A) = WithZero.exp (-((p - 1 : ℕ) : ℤ)) := by
  rw [map_natCast_eq_map_sub_one_pow_of_pow_eq_one v h (hv ▸ WithZero.exp_ne_zero),
    hv, ← WithZero.exp_nsmul, smul_neg, nsmul_one]

/-- A root of unity `z` of prime order `ℓ` is congruent to `1` modulo the maximal ideal of `v`
when `v ℓ < 1`, since `v ℓ = v (z - 1) ^ (ℓ - 1)` unless `v (z - 1) = 0`. -/
theorem map_sub_one_lt_one_of_pow_eq_one {A Γ₀ : Type*} [CommRing A]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation A Γ₀) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hvℓ : v ℓ < 1) {z : A} (hz : z ^ ℓ = 1) : v (z - 1) < 1 := by
  have := Fact.mk hℓ
  rcases eq_or_ne (v (z - 1)) 0 with h | h
  · exact h ▸ zero_le.trans_lt hvℓ
  · rw [v.map_natCast_eq_map_sub_one_pow_of_pow_eq_one hz h] at hvℓ
    exact (pow_lt_one_iff_of_nonneg zero_le (by have := hℓ.two_le; omega)).1 hvℓ

end Valuation

namespace TauCeti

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

/-- **Distinct roots of unity of invertible order differ by a unit**: in a domain `A`, if
`ζ ^ n = 1`, `ω ^ n = 1`, `ζ ≠ ω` and `n` is a unit of `A`, then `ζ - ω` is a unit. -/
theorem isUnit_sub_of_pow_eq_one {A : Type*} [CommRing A] [IsDomain A] {ζ ω : A} {n : ℕ}
    (hζ : ζ ^ n = 1) (hω : ω ^ n = 1) (h : ζ ≠ ω) (hn : IsUnit (n : A)) : IsUnit (ζ - ω) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  -- `ω ^ (n - 1)` is the inverse of `ω`, and `ζ * ω ^ (n - 1) ≠ 1` is an `n`-th root of unity.
  have hinv : ω ^ (n - 1) * ω = 1 := by rw [pow_sub_one_mul hn0, hω]
  have hpow : (ζ * ω ^ (n - 1)) ^ n = 1 := by
    rw [mul_pow, hζ, one_mul, pow_right_comm, hω, one_pow]
  have hne : ζ * ω ^ (n - 1) ≠ 1 := fun h' ↦ h (by linear_combination ω * h' - ζ * hinv)
  have hsub : ζ - ω = (ζ * ω ^ (n - 1) - 1) * ω := by linear_combination -ζ * hinv
  exact hsub ▸ (isUnit_sub_one_of_pow_eq_one hpow hne hn).mul (.of_pow_eq_one hω hn0)

/-- If `n` is a unit of the domain `A`, the pairwise differences of the primitive `n`-th roots of
unity of `A` are units. -/
theorem pairwise_isUnit_sub_primitiveRoots {A : Type*} [CommRing A] [IsDomain A] {n : ℕ}
    (hn : IsUnit (n : A)) :
    Pairwise fun ξ η : primitiveRoots n A ↦ IsUnit (ξ - η : A) := fun ξ η h ↦
  isUnit_sub_of_pow_eq_one (isPrimitiveRoot_of_mem_primitiveRoots ξ.property).pow_eq_one
    (isPrimitiveRoot_of_mem_primitiveRoots η.property).pow_eq_one (Subtype.coe_ne_coe.2 h) hn

end TauCeti

namespace RingHom

section LocalHom

variable {A R Q : Type*} [CommRing A] [IsDomain A] [Semiring Q]

/-- If a local ring homomorphism `π : R →+* Q` satisfies `π x = q ζ` for a primitive `l`-th root
of unity `ζ` (`1 < l`) in a domain `A` and `m` is coprime to `l`, then `∑ i < m, x ^ i` is a unit
in `R`. -/
theorem isUnit_geom_sum_of_isLocalHom [Semiring R] (π : R →+* Q) [IsLocalHom π]
    (q : A →+* Q) {x : R} {ζ : A} {m l : ℕ} (hπx : π x = q ζ) (hζ : IsPrimitiveRoot ζ l)
    (hl : 1 < l) (hcop : m.Coprime l) :
    IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
  refine isUnit_of_map_unit π _ ?_
  simpa only [map_sum, map_pow, hπx] using (hζ.geom_sum_isUnit hl hcop).map q

/-- If a local homomorphism `π : R →+* Q` satisfies `π x = q ζ` for a primitive `l`-th root of
unity `ζ` (`1 < l`) in a domain `A`, `m` is coprime to `l`, and `c ∣ ∑ i < l, x ^ i`, then
`c * (x ^ m - 1) ∣ x ^ l - 1`. -/
theorem mul_pow_sub_one_dvd_pow_sub_one_of_isLocalHom [CommRing R] (π : R →+* Q) [IsLocalHom π]
    (q : A →+* Q) {c x : R} {ζ : A} {m l : ℕ} (hπx : π x = q ζ) (hζ : IsPrimitiveRoot ζ l)
    (hl : 1 < l) (hcop : m.Coprime l) (hc : c ∣ ∑ i ∈ Finset.range l, x ^ i) :
    c * (x ^ m - 1) ∣ x ^ l - 1 :=
  TauCeti.mul_pow_sub_one_dvd_pow_sub_one hc
    (π.isUnit_geom_sum_of_isLocalHom q hπx hζ hl hcop)

/-- Rational-exponent cyclotomic divisibility: for `r : Multiplicative ℚ≥0 →* R` and a non-integer
`a : ℚ≥0` (`1 < a.den`), if `π (r (1 / a.den)) = q ζ` for a primitive `a.den`-th root of unity `ζ`
in a domain `A` and `c ∣ ∑ i < a.den, r (1 / a.den) ^ i`, then `c * (r a - 1) ∣ r 1 - 1`. -/
theorem mul_apply_ofAdd_sub_one_dvd_apply_ofAdd_one_sub_one [CommRing R] (π : R →+* Q)
    [IsLocalHom π] (q : A →+* Q) (r : Multiplicative ℚ≥0 →* R) {c : R} {ζ : A} {a : ℚ≥0}
    (ha : 1 < a.den)
    (hπx : π (r (.ofAdd (a.den : ℚ≥0)⁻¹)) = q ζ) (hζ : IsPrimitiveRoot ζ a.den)
    (hc : c ∣ ∑ i ∈ Finset.range a.den, r (.ofAdd (a.den : ℚ≥0)⁻¹) ^ i) :
    c * (r (.ofAdd a) - 1) ∣ r (.ofAdd 1) - 1 := by
  have hnum : r (.ofAdd (a.den : ℚ≥0)⁻¹) ^ a.num = r (.ofAdd a) := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← div_eq_mul_inv, NNRat.num_div_den]
  have hden : r (.ofAdd (a.den : ℚ≥0)⁻¹) ^ a.den = r (.ofAdd 1) := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr a.den_pos.ne')]
  rw [← hnum, ← hden]
  exact π.mul_pow_sub_one_dvd_pow_sub_one_of_isLocalHom q hπx hζ ha a.coprime_num_den hc

end LocalHom

end RingHom
