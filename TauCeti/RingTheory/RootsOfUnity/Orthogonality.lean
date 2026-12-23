/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.IntegralDomain
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Orthogonality of the characters of `ℤ ⧸ m`

For a primitive `m`-th root of unity `ζ`, the maps `a ↦ (ζ ^ e) ^ a` are the characters of
`ℤ ⧸ m`. This file records their orthogonality: summing `(ζ ^ e) ^ a` over `a < m` gives `m` when
`m ∣ e` and `0` otherwise, for natural and for integral exponents `e`, and the analogous
statements for products over several variables.

It also records the same orthogonality for a finite cyclic group `A`: a linear character `ω` of
`A` taking a primitive `|A|`-th root of unity at a generator `a` exists as soon as the coefficients
have enough roots of unity, and the powers `ω^i` are then the characters of `A`.

## Main results

* `IsPrimitiveRoot.sum_pow_pow_eq`: in a commutative semiring with cancellation of nonzero
  factors, `∑ a : Fin m, (ζ ^ e) ^ a` is `m` if `m ∣ e`, and zero otherwise;
  `IsPrimitiveRoot.sum_range_pow_pow_eq` is the same sum over `Finset.range m`.
* `IsPrimitiveRoot.sum_units_zpow_pow_eq`: the integral-exponent version for a unit in the same
  semiring.
* `IsPrimitiveRoot.sum_map_units_zpow_mul_eq`: integral-exponent orthogonality after mapping the
  unit to another semiring.
* `IsPrimitiveRoot.sum_zpow_pow_eq`: the same for an integral exponent `e`, in a semifield.
* `IsPrimitiveRoot.sum_nthRootsFinset_inv_pow_mul_pow_eq`: orthogonality of the power characters
  on the `n`-th roots of unity in a field.
* `IsPrimitiveRoot.sum_prod_pow_pow_eq`: the version in several variables, summing
  `∏ᵢ (ζ ^ eᵢ) ^ jᵢ` over `j : ι → Fin m`.
* `IsPrimitiveRoot.sum_prod_pow_mul_inv_pow_eq`: in a semifield, for multi-indices `α, β` with
  entries below `m`, summing `∏ᵢ (ζ ^ βᵢ * ζ⁻¹ ^ αᵢ) ^ jᵢ` over `j : ι → Fin m` gives `m ^ card ι`
  when `β = α` and zero otherwise.
* `IsCyclic.exists_forall_mem_zpowers_isPrimitiveRoot`: a finite cyclic group `A` has a generator
  `a` and a linear character `ω` with `ω a` a primitive `|A|`-th root of unity.
* `IsPrimitiveRoot.sum_monoidHom_pow_eq_zero`: for such `ω`, `∑ₓ ω(x)^j = 0` when `|A| ∤ j`.
* `IsPrimitiveRoot.sum_range_monoidHom_pow_eq_ite`: for such `ω`, `∑_{i < |A|} ω(x)^i` is `|A|`
  at `x = 1` and zero elsewhere.
-/

public section

namespace IsPrimitiveRoot

variable {R : Type*} [CommSemiring R] [IsCancelMulZero R]

/-- **Orthogonality of characters.** In a commutative semiring in which nonzero factors cancel,
the sum of the powers `(ζ ^ e) ^ a` over `a < m` of a primitive `m`-th root of unity `ζ` is `m` if
`m` divides `e`, and zero otherwise. -/
theorem sum_pow_pow_eq {ζ : R} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if m ∣ e then (m : R) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ (ζ ^ e) ^ a)]
  split_ifs with h
  · simp [(hζ.pow_eq_one_iff_dvd e).mpr h]
  · have hw : ζ ^ e ≠ 1 := fun h' ↦ h ((hζ.pow_eq_one_iff_dvd e).mp h')
    obtain _ | k := m
    · simp
    -- Multiplying by `ζ ^ e` permutes the terms cyclically, so it fixes the sum.
    have hw1 : (ζ ^ e) ^ (k + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    by_contra hs
    refine hw (mul_right_cancel₀ hs ?_)
    rw [one_mul, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ', ← pow_succ', hw1,
      pow_zero]
    simp only [← pow_succ']

/-- **Orthogonality of characters** over `Finset.range`: the sum of the powers `(ζ ^ e) ^ a` over
`a < m` of a primitive `m`-th root of unity `ζ` is `m` if `m` divides `e`, and zero otherwise. -/
theorem sum_range_pow_pow_eq {ζ : R} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    ∑ a ∈ Finset.range m, (ζ ^ e) ^ a = if m ∣ e then (m : R) else 0 := by
  rw [← hζ.sum_pow_pow_eq e, Fin.sum_univ_eq_sum_range (fun a ↦ (ζ ^ e) ^ a)]

/-- For a unit whose image is a primitive `m`-th root of unity, the sum of the powers of its
integer power `e` over the first `m` exponents is `m` if `m` divides `e` and zero otherwise. -/
theorem sum_units_zpow_pow_eq {ζ : Rˣ} {m : ℕ} (hζ : IsPrimitiveRoot (ζ : R) m) (e : ℤ) :
    ∑ a : Fin m, (↑(ζ ^ e) : R) ^ (a : ℕ) = if (m : ℤ) ∣ e then (m : R) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : NeZero m := ⟨hm.ne'⟩
  rw [zpow_eq_zpow_emod' e (coe_units_iff.mp hζ).pow_eq_one, ← ZMod.val_intCast, zpow_natCast,
    Units.val_pow_eq_pow_val, hζ.sum_pow_pow_eq]
  simp only [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The signed character sum of the image of a primitive root under a semiring homomorphism
is the modulus if the exponent is zero modulo it, and zero otherwise. -/
theorem sum_map_units_zpow_mul_eq {S : Type*} [Semiring S] {ζ : Rˣ} {m : ℕ}
    (hζ : IsPrimitiveRoot (ζ : R) m) (f : R →+* S) (e : ℤ) :
    (∑ j ∈ Finset.range m, (↑((Units.map f.toMonoidHom ζ) ^ (e * (j : ℤ))) : S)) =
      if (e : ZMod m) = 0 then (m : S) else 0 := by
  have hc (k : ℤ) : f (↑(ζ ^ k) : R) = (↑((Units.map f.toMonoidHom ζ) ^ k) : S) := by
    rw [← map_zpow]
    exact (Units.coe_map f.toMonoidHom _).symm
  have h := hζ.sum_units_zpow_pow_eq e
  rw [Fin.sum_univ_eq_sum_range] at h
  simp_rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (ζ ^ e), ← zpow_mul,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  simpa only [map_sum, hc, apply_ite, map_natCast, map_zero] using congrArg f h

/-- **Orthogonality of characters, for an integral exponent.** In a semifield, the sum of the
powers `(ζ ^ e) ^ a` over `a < m` of a primitive `m`-th root of unity `ζ` is `m` if `m` divides the
integer `e`, and zero otherwise. -/
theorem sum_zpow_pow_eq {K : Type*} [Semifield K] {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ℤ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if (m : ℤ) ∣ e then (m : K) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hu : IsPrimitiveRoot (↑(Units.mk0 ζ (hζ.ne_zero hm.ne')) : K) m := by
    simpa only [Units.val_mk0] using hζ
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using hu.sum_units_zpow_pow_eq e

open Finset Polynomial in
/-- For `r, k < n`, the sum of `η⁻¹ ^ r * η ^ k` over the `n`-th roots of unity in a field
containing a primitive `n`-th root is `n` if `k = r` and zero otherwise. -/
theorem sum_nthRootsFinset_inv_pow_mul_pow_eq {F : Type*} [Field F] {ζ : F} {n r k : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hr : r < n) (hk : k < n) :
    ∑ η ∈ nthRootsFinset n (1 : F), η⁻¹ ^ r * η ^ k = if k = r then (n : F) else 0 := by
  have reindex := congrArg Multiplicative.toAdd (hζ.prod_nthRootsFinset_eq_prod_range
    fun η ↦ Multiplicative.ofAdd (η⁻¹ ^ r * η ^ k))
  simp only [toAdd_prod, toAdd_ofAdd] at reindex
  have hdvd : (n : ℤ) ∣ (k : ℤ) - r ↔ k = r :=
    ⟨fun h ↦ (Nat.modEq_iff_dvd.2 h).symm.eq_of_lt_of_lt hk hr, fun h ↦ by simp [h]⟩
  have hsum := hζ.sum_zpow_pow_eq ((k : ℤ) - r)
  simp only [hdvd] at hsum
  rw [reindex, ← hsum, Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [zpow_sub₀ (hζ.ne_zero (Nat.zero_lt_of_lt hr).ne'), zpow_natCast, mul_pow,
    div_eq_inv_mul, inv_pow, pow_right_comm ζ j]

/-- **Orthogonality of characters in several variables.** In a commutative semiring in which
nonzero factors cancel, the sum of `∏ᵢ (ζ ^ eᵢ) ^ jᵢ` over `j ∈ {0, …, m - 1} ^ ι`, for a primitive
`m`-th root of unity `ζ`, is the product over `i` of `m` if `m` divides `eᵢ`, and zero otherwise. -/
theorem sum_prod_pow_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {ζ : R} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ι → ℕ) :
    ∑ j : ι → Fin m, ∏ i, (ζ ^ e i) ^ (j i : ℕ) = ∏ i, if m ∣ e i then (m : R) else 0 := by
  simp only [← hζ.sum_pow_pow_eq, Fintype.prod_sum]

/-- **Orthogonality of characters on `{0, …, m - 1} ^ ι`.** In a semifield, for a primitive `m`-th
root of unity `ζ` and multi-indices `α, β : ι → ℕ` with all entries strictly less than `m`, summing
`∏ i, (ζ ^ β i * (ζ⁻¹) ^ α i) ^ (j i : ℕ)` over `j : ι → Fin m` equals `m ^ card ι` when `β = α`
and `0` otherwise. -/
theorem sum_prod_pow_mul_inv_pow_eq {K : Type*} [Semifield K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) {α β : ι → ℕ}
    (hα : ∀ i, α i < m) (hβ : ∀ i, β i < m) :
    ∑ j : ι → Fin m, ∏ i, (ζ ^ β i * (ζ⁻¹) ^ α i) ^ (j i : ℕ) =
      if β = α then (m : K) ^ Fintype.card ι else 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simp [Subsingleton.elim β α]
    · exact absurd (hα i) (Nat.not_lt_zero _)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0
  have hpow (i : ι) : ζ ^ β i * (ζ⁻¹) ^ α i = ζ ^ ((β i : ℤ) - α i) := by
    rw [zpow_sub₀ hζ0, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  simp_rw [hpow]
  rw [← Fintype.prod_sum (fun i (t : Fin m) ↦ (ζ ^ ((β i : ℤ) - α i)) ^ (t : ℕ))]
  simp_rw [hζ.sum_zpow_pow_eq]
  have hdvd (i : ι) : ((m : ℤ) ∣ (β i : ℤ) - α i) ↔ β i = α i :=
    ⟨fun h ↦ (Nat.modEq_iff_dvd.2 h).symm.eq_of_lt_of_lt (hβ i) (hα i), fun h ↦ by simp [h]⟩
  simp_rw [hdvd]
  split_ifs with hβα
  · simp [hβα]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβα
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end IsPrimitiveRoot

/-- **A faithful linear character of a finite cyclic group.** A finite cyclic group `A` has a
generator `a` and a homomorphism `ω : A →* Mˣ` taking a primitive `|A|`-th root of unity at `a`,
as soon as `M` has enough `|A|`-th roots of unity. -/
theorem IsCyclic.exists_forall_mem_zpowers_isPrimitiveRoot (A M : Type*) [Group A] [IsCyclic A]
    [Finite A] [CommMonoid M] [HasEnoughRootsOfUnity M (Nat.card A)] :
    ∃ (a : A) (ω : A →* Mˣ),
      (∀ x, x ∈ Subgroup.zpowers a) ∧ IsPrimitiveRoot (ω a : M) (Nat.card A) := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot M (Nat.card A)
  have hu := hζ.isUnit Nat.card_pos.ne'
  have hord : orderOf hu.unit ∣ orderOf a := by
    rw [← (hζ.isUnit_unit Nat.card_pos.ne').eq_orderOf, orderOf_eq_card_of_forall_mem_zpowers ha]
  refine ⟨a, monoidHomOfForallMemZpowers ha hord, ha, ?_⟩
  rwa [monoidHomOfForallMemZpowers_apply_gen, hu.unit_spec]

namespace IsPrimitiveRoot

variable {A : Type*} [Group A]

/-- **Orthogonality for a linear character of a finite group taking a primitive root.** If a
linear character `ω` of `A` with values in a domain takes a primitive `|A|`-th root of unity at
some element, then the power sums `∑ₓ ω(x)^j` vanish when `|A| ∤ j`. -/
theorem sum_monoidHom_pow_eq_zero {R : Type*} [CommRing R] [IsDomain R] [Fintype A] {a : A}
    {ω : A →* Rˣ} (hω : IsPrimitiveRoot (ω a : R) (Nat.card A)) {j : ℕ}
    (hj : ¬ Nat.card A ∣ j) : ∑ x, (ω x : R) ^ j = 0 := by
  have hne : (Units.coeHom R).comp (ω ^ j) ≠ 1 := fun h1 => hj <| hω.dvd_of_pow_eq_one j <| by
    simpa using DFunLike.congr_fun h1 a
  simpa using sum_hom_units_eq_zero _ hne

/-- **Orthogonality for a linear character of a finite cyclic group taking a primitive root.** If
a linear character `ω` of `A` takes a primitive `|A|`-th root of unity at a generator `a`, then
`∑_{i < |A|} ω(x)^i` is `|A|` at `x = 1` and zero elsewhere. -/
theorem sum_range_monoidHom_pow_eq_ite {R : Type*} [CommSemiring R] [IsCancelMulZero R]
    [Finite A] [DecidableEq A] {a : A} {ω : A →* Rˣ} (hω : IsPrimitiveRoot (ω a : R) (Nat.card A))
    (ha : ∀ x, x ∈ Subgroup.zpowers a) (x : A) :
    ∑ i ∈ Finset.range (Nat.card A), (ω x : R) ^ i = if x = 1 then (Nat.card A : R) else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, a ^ j = x := mem_powers_iff_mem_zpowers.2 (ha x)
  rw [map_pow, Units.val_pow_eq_pow_val, hω.sum_range_pow_pow_eq]
  simp only [← orderOf_dvd_iff_pow_eq_one, orderOf_eq_card_of_forall_mem_zpowers ha]

end IsPrimitiveRoot
