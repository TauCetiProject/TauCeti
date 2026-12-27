/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Cyclotomic polynomials over a ring in which `n` is invertible

Over a field, Mathlib characterises the roots of the cyclotomic polynomial `Φ_n` as the primitive
`n`th roots of unity (`Polynomial.isRoot_cyclotomic_iff`). This file proves the analogue over an
arbitrary commutative ring `R` in which `n` is invertible, where "primitive" has to be read
pointwise on `Spec R`.

Write `X ^ n - 1 = Φ_n * Ψ_n` with `Ψ_n = ∏_{d ∣ n, d < n} Φ_d`
(Mathlib's `Polynomial.eq_cyclotomic_iff`). When `n` is a unit, `X ^ n - 1` is separable,
so `Φ_n` is separable and coprime to `Ψ_n`. Consequently, for `ζ ∈ R`, the following are
equivalent:

* `Φ_n(ζ) = 0`;
* `ζ ^ n = 1` and `ζ ^ d - 1` is a unit for every proper divisor `d` of `n`
  (`Polynomial.isRoot_cyclotomic_iff_isUnit_pow_sub_one`), and then `ζ ^ a - 1` is a unit for every
  `a` that `n` does not divide (`Polynomial.isUnit_pow_sub_one_of_isRoot_cyclotomic`);
* `ζ ^ n = 1` and the image of `ζ` in `R ⧸ p` is a primitive `n`th root of unity for every prime
  ideal `p` (`Polynomial.isRoot_cyclotomic_iff_forall_isPrimitiveRoot`); more generally, the image
  of a root of `Φ_n` under any ring homomorphism into a domain in which `n ≠ 0` is a primitive
  `n`th root of unity (`Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic`). In particular,
  when `R` is nontrivial, every root of `Φ_n` in `R` is itself a primitive `n`th root of unity
  (`Polynomial.isPrimitiveRoot_of_isRoot_cyclotomic`). So two ring maps from a domain into such a
  domain act on the `n`th roots of unity by powers of each other
  (`IsPrimitiveRoot.exists_pow_eq_map_of_pow_eq_one`).

The condition `ζ ^ n = 1` cannot be dropped from the last item: over `ℚ[ε]/(ε²)` the element
`1 + ε` is a primitive first root of unity modulo the only prime ideal, but is not a root of
`Φ_1 = X - 1`.

Finally, `R[X]/(Φ_n)` is finite and free over `R`, of rank `φ(n)` when `R` is nontrivial
(`Polynomial.finrank_adjoinRoot_cyclotomic`), and it is étale over `R` when `n` is a unit
(`Polynomial.etale_adjoinRoot_cyclotomic`).
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- If `n` is invertible in `R`, then the cyclotomic polynomial `Φ_n` is separable over `R`. -/
theorem separable_cyclotomic_of_isUnit (hn : IsUnit (n : R)) : (cyclotomic n R).Separable := by
  have h := separable_X_pow_sub_C_unit (1 : Rˣ) hn
  rw [Units.val_one, C_1] at h
  exact h.of_dvd (cyclotomic.dvd_X_pow_sub_one n R)

/-- If `n` is invertible in `R`, then `Φ_n` is coprime to the product of the `Φ_d` over the
proper divisors `d` of `n`. -/
theorem isCoprime_cyclotomic_prod_properDivisors (hn : IsUnit (n : R)) :
    IsCoprime (cyclotomic n R) (∏ d ∈ n.properDivisors, cyclotomic d R) := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · simpa using isCoprime_one_left
  have h := separable_X_pow_sub_C_unit (1 : Rˣ) hn
  rw [Units.val_one, C_1,
    ← (eq_cyclotomic_iff (Nat.pos_of_ne_zero hn₀) (cyclotomic n R)).mp rfl] at h
  exact h.isCoprime

/-- An `n`th root of unity `ζ` for which every `ζ ^ d - 1`, with `d` a proper divisor of `n`, is
a unit is a root of the cyclotomic polynomial `Φ_n`. -/
theorem isRoot_cyclotomic_of_isUnit_pow_sub_one (hn : n ≠ 0) {ζ : R} (h₁ : ζ ^ n = 1)
    (h : ∀ d ∈ n.properDivisors, IsUnit (ζ ^ d - 1)) : (cyclotomic n R).IsRoot ζ := by
  have hu : IsUnit ((∏ d ∈ n.properDivisors, cyclotomic d R).eval ζ) := by
    rw [eval_prod, IsUnit.prod_iff]
    intro d hd
    refine isUnit_of_dvd_unit ?_ (h d hd)
    simpa using eval_dvd (x := ζ) (cyclotomic.dvd_X_pow_sub_one d R)
  have h₀ := congr(eval ζ $((eq_cyclotomic_iff (Nat.pos_of_ne_zero hn) (cyclotomic n R)).mp rfl))
  exact hu.mul_left_eq_zero.mp (by simpa [h₁] using h₀)

/-- **Roots of `Φ_n` when `n` is invertible.** If `n` is a unit in `R`, then `ζ` is a root of
`Φ_n` if and only if `ζ ^ n = 1` and `ζ ^ d - 1` is a unit for every proper divisor `d` of
`n`. -/
theorem isRoot_cyclotomic_iff_isUnit_pow_sub_one (hn : IsUnit (n : R)) {ζ : R} :
    (cyclotomic n R).IsRoot ζ ↔ ζ ^ n = 1 ∧ ∀ d ∈ n.properDivisors, IsUnit (ζ ^ d - 1) := by
  nontriviality R
  have hn₀ : n ≠ 0 := by
    rintro rfl
    simp at hn
  refine ⟨fun hζ ↦ ⟨?_, fun d hd ↦ ?_⟩, fun h ↦ isRoot_cyclotomic_of_isUnit_pow_sub_one hn₀ h.1 h.2⟩
  · have h₀ :=
      congr(eval ζ $((eq_cyclotomic_iff (Nat.pos_of_ne_zero hn₀) (cyclotomic n R)).mp rfl))
    simpa [hζ.eq_zero, sub_eq_zero] using h₀.symm
  · -- `Ψ_n(ζ)` is a unit by coprimality, and `ζ ^ d - 1` divides it.
    obtain ⟨a, b, hab⟩ := isCoprime_cyclotomic_prod_properDivisors hn
    have hu : IsUnit ((∏ d ∈ n.properDivisors, cyclotomic d R).eval ζ) := by
      refine IsUnit.of_mul_eq_one_right (b.eval ζ) ?_
      simpa [hζ.eq_zero] using congr(eval ζ $hab)
    refine isUnit_of_dvd_unit ?_ hu
    have hd' := Nat.mem_properDivisors.mp hd
    simpa using eval_dvd (x := ζ)
      (X_pow_sub_one_dvd_prod_cyclotomic R (Nat.pos_of_ne_zero hn₀) hd'.1 hd'.2.ne)

/-- If `n` is a unit in `R` and `ζ` is a root of `Φ_n`, then `ζ ^ a - 1` is a unit for every `a`
that `n` does not divide. -/
theorem isUnit_pow_sub_one_of_isRoot_cyclotomic (hn : IsUnit (n : R)) {ζ : R}
    (hζ : (cyclotomic n R).IsRoot ζ) {a : ℕ} (h : ¬n ∣ a) : IsUnit (ζ ^ a - 1) := by
  nontriviality R
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  obtain ⟨h₁, hu⟩ := (isRoot_cyclotomic_iff_isUnit_pow_sub_one hn).mp hζ
  have hlt : a.gcd n < n := (Nat.gcd_le_right a hn₀).lt_of_ne (mt Nat.gcd_eq_right_iff_dvd.mp h)
  -- `ζ ^ gcd a n` is a power of `ζ ^ a`, so `ζ ^ a - 1` divides the unit `ζ ^ gcd a n - 1`.
  obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_gcd hlt
  refine isUnit_of_dvd_unit ?_ (hu _ (Nat.mem_properDivisors.mpr ⟨Nat.gcd_dvd_right a n, hlt⟩))
  rw [← hk, ← pow_eq_pow_mod _ h₁, pow_mul]
  exact sub_one_dvd_pow_sub_one _ k

/-- If `ζ : R` is a root of `Φ_n` and `ψ : R →+* S` maps into an integral domain `S` in which
`(n : S) ≠ 0`, then `ψ ζ` is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_map_of_isRoot_cyclotomic {S : Type*} [CommRing S] [IsDomain S]
    [NeZero (n : S)] {ζ : R} (hζ : (cyclotomic n R).IsRoot ζ) (ψ : R →+* S) :
    IsPrimitiveRoot (ψ ζ) n := by
  rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n ψ]
  exact hζ.map (f := ψ)

/-- **Ring maps act on roots of unity by powers.** If `ω` is a primitive `n`-th root of unity in a
domain `R` and `φ`, `κ` are ring maps to a domain `S` in which `(n : S) ≠ 0`, there are `k` and `l`
with `κ c = φ c ^ k` and `(φ c ^ k) ^ l = φ c` for every `c` with `c ^ n = 1`. -/
theorem _root_.IsPrimitiveRoot.exists_pow_eq_map_of_pow_eq_one [IsDomain R] {S : Type*}
    [CommRing S] [IsDomain S] [NeZero (n : S)] {ω : R} (hω : IsPrimitiveRoot ω n)
    (φ κ : R →+* S) :
    ∃ k l : ℕ, ∀ c : R, c ^ n = 1 → κ c = φ c ^ k ∧ (φ c ^ k) ^ l = φ c := by
  have : NeZero n := NeZero.of_neZero_natCast S
  have hroot := hω.isRoot_cyclotomic (NeZero.pos n)
  have hφ := isPrimitiveRoot_map_of_isRoot_cyclotomic hroot φ
  have hκ := isPrimitiveRoot_map_of_isRoot_cyclotomic hroot κ
  -- `φ ω` and `κ ω` are primitive, so each is a power of the other
  obtain ⟨k, -, hk⟩ := hφ.eq_pow_of_pow_eq_one hκ.pow_eq_one
  obtain ⟨l, -, hl⟩ := hκ.eq_pow_of_pow_eq_one hφ.pow_eq_one
  refine ⟨k, l, fun c hc ↦ ?_⟩
  -- `c` is a power of `ω`
  obtain ⟨a, -, rfl⟩ := hω.eq_pow_of_pow_eq_one hc
  simp only [map_pow]
  constructor
  · rw [← hk, pow_right_comm]
  · rw [pow_right_comm (φ ω) a k, hk, pow_right_comm, hl]

/-- **Roots of `Φ_n` are the fibrewise primitive roots of unity.** If `n` is a unit in `R`, then
`ζ` is a root of `Φ_n` if and only if `ζ ^ n = 1` and the image of `ζ` in `R ⧸ p` is a primitive
`n`th root of unity for every prime ideal `p` of `R`. -/
theorem isRoot_cyclotomic_iff_forall_isPrimitiveRoot (hn : IsUnit (n : R)) {ζ : R} :
    (cyclotomic n R).IsRoot ζ ↔
      ζ ^ n = 1 ∧ ∀ p : Ideal R, p.IsPrime → IsPrimitiveRoot (Ideal.Quotient.mk p ζ) n := by
  rw [isRoot_cyclotomic_iff_isUnit_pow_sub_one hn]
  refine and_congr_right fun h₁ ↦ ⟨fun h p hp ↦ ?_, fun h d hd ↦ ?_⟩
  · have : NeZero (n : R ⧸ p) := ⟨by simpa using (hn.map (Ideal.Quotient.mk p)).ne_zero⟩
    exact isPrimitiveRoot_map_of_isRoot_cyclotomic
      ((isRoot_cyclotomic_iff_isUnit_pow_sub_one hn).mpr ⟨h₁, h⟩) _
  · -- Otherwise `ζ ^ d = 1` modulo some maximal ideal, contradicting primitivity there.
    by_contra hu
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
    have hd' := Nat.mem_properDivisors.mp hd
    have hdvd := ((h m hm.isPrime).pow_eq_one_iff_dvd d).mp
      (by simpa [sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    exact absurd (Nat.le_of_dvd (Nat.pos_of_mem_properDivisors hd) hdvd) (not_le.mpr hd'.2)

/-- If `n` is invertible in the nontrivial ring `R`, then every root of `Φ_n` in `R` is a
primitive `n`th root of unity. -/
theorem isPrimitiveRoot_of_isRoot_cyclotomic [Nontrivial R] (hn : IsUnit (n : R)) {ζ : R}
    (hζ : (cyclotomic n R).IsRoot ζ) : IsPrimitiveRoot ζ n := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  obtain ⟨h₁, h⟩ := (isRoot_cyclotomic_iff_forall_isPrimitiveRoot hn).mp hζ
  -- An exponent killing `ζ` kills its image modulo `m`, which is a primitive `n`th root of unity.
  exact ⟨h₁, fun l hl ↦ (h m hm.isPrime).dvd_of_pow_eq_one l (by rw [← map_pow, hl, map_one])⟩

instance : Module.Free R (AdjoinRoot (cyclotomic n R)) :=
  (cyclotomic.monic n R).free_adjoinRoot

instance : Module.Finite R (AdjoinRoot (cyclotomic n R)) :=
  (cyclotomic.monic n R).finite_adjoinRoot

/-- `R[X]/(Φ_n)` has rank `φ(n)` over a nontrivial ring `R`. -/
theorem finrank_adjoinRoot_cyclotomic [Nontrivial R] :
    Module.finrank R (AdjoinRoot (cyclotomic n R)) = n.totient := by
  rw [(AdjoinRoot.powerBasis' (cyclotomic.monic n R)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_cyclotomic]

/-- If `n` is invertible in `R`, then `R[X]/(Φ_n)` is étale over `R`. -/
theorem etale_adjoinRoot_cyclotomic (hn : IsUnit (n : R)) :
    Algebra.Etale R (AdjoinRoot (cyclotomic n R)) :=
  have := (cyclotomic.monic n R).isStandardEtale_adjoinRoot (separable_cyclotomic_of_isUnit hn)
  inferInstance

end Polynomial
