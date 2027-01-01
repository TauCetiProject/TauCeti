/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Multiplicity
import Mathlib.Data.Nat.Prime.Int
import TauCeti.GroupTheory.MonoidLocalization.Away
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# Units of localizations away from primes and products of primes

In a commutative semiring, the units of the localization away from a regular prime element `p`
are precisely the products `u * p ^ k` with `u ∈ Rˣ` and `k ∈ ℤ`. More generally, when `f` is
regular and associated to a finite product `∏ i ∈ s, p i` of primes (not necessarily distinct), an
element `x` of `Localization.Away f` is a unit if and only if clearing a power `f ^ n` yields
`u * ∏ i ∈ s, p i ^ k i` for some unit `u ∈ Rˣ` and exponents `k : ι → ℕ`.

In particular, for a regular prime `p`, an element not divisible by `p` is already a unit if it
becomes a unit after inverting `p`, allowing invertibility off a regular prime divisor to descend
to the original ring. In a domain, two elements with the same finite multiplicity of a prime `p`
are associated as soon as they become associated after inverting `p`: the only new units are
powers of `p`, which comparing multiplicities rules out.

A prime element becomes a unit in the localization away from any element `x` exactly when it
divides `x`. The same criterion holds for a prime element of a ring `B` in a localization of an
integral extension of `B` away from an element of `B`.

## Main results

* `Prime.isUnit_of_isUnit_away_of_not_dvd`: inverting a regular prime only turns its multiples into
  new units.
* `IsLocalization.Away.isUnit_iff_exists_mul_pow_eq_finsetProd`: unit criterion in a localization
  away from a regular element associated to a finite product of primes.
* `IsLocalization.Away.algebraMap_isUnit_iff_dvd_of_prime`: a prime becomes a unit in the
  localization away from `x` exactly when it divides `x`.
* `IsLocalization.Away.algebraMap_isUnit_iff_dvd_of_prime_of_isIntegral`: the criterion for a prime
  of `B` in a localization of an integral extension of `B`.
* `IsLocalization.Away.isUnit_natCast_iff_dvd_of_prime_of_isIntegral`: the case `B = ℤ`, for a prime
  number.
* `IsLocalization.Away.exists_unit_mul_zpow_of_prime` and
  `IsLocalization.Away.isUnit_iff_exists_unit_mul_zpow_of_prime`: the units of a localization away
  from a regular prime `p` are the `u * p ^ k` with `u ∈ Rˣ` and `k ∈ ℤ`.
* `Prime.associated_iff_associated_algebraMap_and_emultiplicity_eq`: in a domain, `f` and `g` are
  associated exactly when they are associated after inverting a prime `p` and have the same
  multiplicity of `p`, provided that multiplicity is finite.
* `IsLocalization.Away.exists_ne_zero_forall_exists_algebra_isUnit`: a nonzero element of a
  localization of `A` away from `r` becomes a unit in every `A`-algebra in which a suitable nonzero
  element of `A` is a unit.
-/

public section

namespace Prime

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  {p x : R} [IsLocalization.Away p S]

/-- Inverting a regular prime element can only make its multiples into new units. -/
theorem isUnit_of_isUnit_away_of_not_dvd (hp : Prime p) (hreg : IsLeftRegular p)
    (hx : IsUnit (algebraMap R S x)) (hpx : ¬p ∣ x) : IsUnit x :=
  hp.isUnit_of_isUnit_awayMap_of_not_dvd hreg
    (IsLocalization.toLocalizationMap (Submonoid.powers p) S) hx hpx

end Prime

namespace IsLocalization.Away

variable {ι R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- In a localization away from a regular element `f` associated to a finite product `∏ i ∈ s, p i`
of primes, an element `x` is a unit if and only if multiplying by some power `f ^ n` produces
`u * ∏ i ∈ s, p i ^ k i` for a unit `u ∈ Rˣ` and exponents `k : ι → ℕ`. -/
theorem isUnit_iff_exists_mul_pow_eq_finsetProd (f : R) [IsLocalization.Away f S]
    {s : Finset ι} {p : ι → R} (hp : ∀ i ∈ s, Prime (p i))
    (hf : Associated f (∏ i ∈ s, p i)) (hreg : IsLeftRegular f) {x : S} :
    IsUnit x ↔ ∃ (u : Rˣ) (k : ι → ℕ) (n : ℕ),
      x * algebraMap R S (f ^ n) = algebraMap R S (u * ∏ i ∈ s, p i ^ k i) :=
  Submonoid.LocalizationMap.AwayMap.isUnit_iff_exists_mul_pow_eq_finsetProd
    (IsLocalization.toLocalizationMap (Submonoid.powers f) S) hp hf hreg

/-- Every unit of a localization away from a regular prime element `p` is the image of a unit of
`R` multiplied by an integer power of `p`. -/
theorem exists_unit_mul_zpow_of_prime (p : R) [IsLocalization.Away p S] (hp : Prime p)
    (hreg : IsLeftRegular p) (x : Sˣ) :
    ∃ (u : Rˣ) (k : ℤ),
      x = Units.map (algebraMap R S).toMonoidHom u *
        (algebraMap_isUnit (S := S) p).unit ^ k :=
  Submonoid.LocalizationMap.AwayMap.exists_unit_mul_zpow_of_prime
    (IsLocalization.toLocalizationMap (Submonoid.powers p) S) hp hreg x

/-- An element of a localization away from a regular prime `p` is a unit if and only if it is the
image of a unit of `R` multiplied by an integer power of `p`. -/
theorem isUnit_iff_exists_unit_mul_zpow_of_prime (p : R) [IsLocalization.Away p S] (hp : Prime p)
    (hreg : IsLeftRegular p) {x : S} :
    IsUnit x ↔ ∃ (u : Rˣ) (k : ℤ),
      x = algebraMap R S u * ((algebraMap_isUnit (S := S) p).unit ^ k : Sˣ) :=
  Submonoid.LocalizationMap.AwayMap.isUnit_iff_exists_unit_mul_zpow_of_prime
    (IsLocalization.toLocalizationMap (Submonoid.powers p) S) hp hreg

/-- In a localization away from `x`, a prime `p` becomes a unit exactly when it divides `x`. -/
theorem algebraMap_isUnit_iff_dvd_of_prime (x : R) [IsLocalization.Away x S] {p : R}
    (hp : Prime p) : IsUnit (algebraMap R S p) ↔ p ∣ x := by
  rw [algebraMap_isUnit_iff x]
  exact ⟨fun ⟨_, h⟩ ↦ hp.dvd_of_dvd_pow h, fun h ↦ ⟨1, by rwa [pow_one]⟩⟩

/-- Let `R` be the localization of an integral extension `A` of `B` away from `d ∈ B`. A prime
element `p` of `B` is a unit in `R` exactly when it divides `d`. -/
theorem algebraMap_isUnit_iff_dvd_of_prime_of_isIntegral {B A : Type*} [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] [FaithfulSMul B A] {p : B} (d : B) (R : Type*)
    [CommRing R] [Algebra A R] [IsLocalization.Away (algebraMap B A d) R] (hp : Prime p) :
    IsUnit (algebraMap A R (algebraMap B A p)) ↔ p ∣ d := by
  rw [algebraMap_isUnit_iff (algebraMap B A d)]
  exact ⟨fun ⟨_, hn⟩ ↦ hp.dvd_of_algebraMap_dvd_algebraMap_pow hn,
    fun h ↦ ⟨1, by simpa only [pow_one] using map_dvd (algebraMap B A) h⟩⟩

/-- Let `R` be the localization of an integral extension `A` of `ℤ` away from the integer `d`. A
prime number `p` is a unit in `R` exactly when it divides `d`. -/
theorem isUnit_natCast_iff_dvd_of_prime_of_isIntegral (A : Type*) [CommRing A]
    [Algebra.IsIntegral ℤ A] [FaithfulSMul ℤ A] (d : ℤ) (R : Type*) [CommRing R] [Algebra A R]
    [IsLocalization.Away (algebraMap ℤ A d) R] {p : ℕ} (hp : p.Prime) :
    IsUnit (p : R) ↔ (p : ℤ) ∣ d := by
  simpa only [map_natCast] using
    algebraMap_isUnit_iff_dvd_of_prime_of_isIntegral (A := A) d R (Nat.prime_iff_prime_int.mp hp)

end IsLocalization.Away

namespace Prime

variable {R : Type*} [CommSemiring R] [IsDomain R] {p : R}

/-- In a domain, two elements are associated exactly when they become associated after inverting
a prime `p` and have the same multiplicity of `p`, provided that multiplicity is finite. The
finiteness is needed: in a domain where some nonzero `f` is divisible by every power of `p`, the
elements `f` and `p * f` have the same infinite multiplicity and are associated after inverting
`p`, but `p` is not a unit. -/
theorem associated_iff_associated_algebraMap_and_emultiplicity_eq (hp : Prime p)
    (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization.Away p S] {f g : R}
    (hf : FiniteMultiplicity p f) :
    Associated f g ↔ Associated (algebraMap R S f) (algebraMap R S g) ∧
      emultiplicity p f = emultiplicity p g := by
  refine ⟨fun h ↦ ⟨h.map (algebraMap R S), emultiplicity_eq_of_associated_right h⟩,
    fun ⟨⟨x, hx⟩, hfg⟩ ↦ ?_⟩
  obtain ⟨u, k, rfl⟩ := IsLocalization.Away.exists_unit_mul_zpow_of_prime p hp
    (IsRegular.of_ne_zero hp.ne_zero).left x
  -- Write `k = a - b` and clear the denominator `p ^ b`, which gives `f * u * p ^ a = g * p ^ b`.
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, k = a - b := ⟨k.toNat, (-k).toNat, by omega⟩
  set q := (IsLocalization.Away.algebraMap_isUnit (S := S) p).unit
  have hq : (q ^ ((a : ℤ) - b) : Sˣ) * q ^ b = q ^ a := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, inv_mul_cancel_right]
  have hq' := congrArg Units.val hq
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, q, IsUnit.unit_spec] at hq'
  have key : f * u * p ^ a = g * p ^ b := by
    have heq : algebraMap R S (f * u * p ^ a) = algebraMap R S (g * p ^ b) := by
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, ← hq', ← hx]
      simp [q, mul_assoc, mul_comm, mul_left_comm]
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq p heq
    exact mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) hn
  -- Comparing multiplicities of `p` on both sides forces `a = b`.
  have hab : a = b := by
    have := congrArg (emultiplicity p) key
    rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_mul hp,
      emultiplicity_of_unit_right hp.not_isUnit, emultiplicity_pow_self_of_prime hp,
      emultiplicity_pow_self_of_prime hp, add_zero, ← hfg, hf.emultiplicity_eq_multiplicity] at this
    exact_mod_cast ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top _) this
  subst hab
  exact ⟨u, mul_right_cancel₀ (pow_ne_zero a hp.ne_zero) key⟩

end Prime

/-- **Spreading out from a principal localization.** Let `S` be a localization of `A` away from `r`
and let `s` be a nonzero element of `S`. There is a nonzero element `a` of `A` such that every
commutative `A`-algebra `B` in which `a` is a unit is an algebra over `S`, compatibly with the
structure over `A`, and `s` is a unit in `B`. -/
theorem IsLocalization.Away.exists_ne_zero_forall_exists_algebra_isUnit {A S : Type*} [CommRing A]
    [CommRing S] [Algebra A S] (r : A) [IsLocalization.Away r S] {s : S} (hs : s ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ (B : Type*) [CommRing B] [Algebra A B], IsUnit (algebraMap A B a) →
      ∃ _ : Algebra S B, IsScalarTower A S B ∧ IsUnit (algebraMap S B s) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r s
  have hr : IsUnit (algebraMap A S r) := IsLocalization.Away.algebraMap_isUnit r
  refine ⟨r * a, fun h ↦ hs ?_, fun B _ _ hB ↦ ?_⟩
  · have h' : algebraMap A S r * (s * algebraMap A S r ^ n) = 0 := by
      rw [ha, ← map_mul, h, map_zero]
    exact (hr.pow n).mul_left_eq_zero.mp (hr.mul_right_eq_zero.mp h')
  rw [map_mul, IsUnit.mul_iff] at hB
  let _ : Algebra S B := (IsLocalization.Away.lift r hB.1).toAlgebra
  have : IsScalarTower A S B :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq r hB.1 x).symm
  refine ⟨inferInstance, inferInstance, isUnit_of_mul_isUnit_left (y := algebraMap S B
    (algebraMap A S r ^ n)) ?_⟩
  rw [← map_mul, ha, ← IsScalarTower.algebraMap_apply]
  exact hB.2
