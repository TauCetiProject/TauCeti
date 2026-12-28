/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import TauCeti.RingTheory.Etale.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Data.Nat.Cast.Prime
import TauCeti.RingTheory.Polynomial.Cyclotomic.CompNegX

/-!
# Separability and roots of cyclotomic polynomials over a commutative ring

Over a field, Mathlib characterises the roots of the cyclotomic polynomial `Φ_n` as the primitive
`n`th roots of unity (`Polynomial.isRoot_cyclotomic_iff`). This file proves the analogue over an
arbitrary commutative ring `R` in which `n` is invertible, where "primitive" has to be read
pointwise on `Spec R`. It also determines, whether or not `n` is invertible in `R`, when `Φ_n` is
separable over `R`.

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

Invertibility of `n` is not necessary for the separability of `Φ_n`, as `Φ_2 = X + 1` shows. For
`n ≠ 0`, the polynomial `Φ_n` is separable over `R` exactly when every prime `p` dividing `n` is
invertible in `R`, except that `2` need not be if `4 ∤ n` (`Polynomial.separable_cyclotomic_iff`).
The same condition characterises the invertibility of `Φ_n′(ζ)` at a single root `ζ ∈ R` of `Φ_n`
(`Polynomial.IsRoot.isUnit_eval_derivative_cyclotomic_iff`). If no prime is invertible in `R`, for
instance for `R = ℤ`, it says that `n ≤ 2` (`Polynomial.separable_cyclotomic_iff_le_two`,
`Polynomial.IsRoot.isUnit_eval_derivative_cyclotomic_iff_le_two`).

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

/-- The cyclotomic polynomial `Φ_n` is separable over `R` if every prime `p` dividing `n` is
invertible in `R`, except that `2` need not be if `4` does not divide `n`: for odd `m > 1`,
`Φ_{2m}` is `Φ_m(-X)`. -/
theorem separable_cyclotomic_of_forall_isUnit
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (p ≠ 2 ∨ 4 ∣ n) → IsUnit (p : R)) :
    (cyclotomic n R).Separable := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases h2 : 2 ∣ n ∧ ¬4 ∣ n
  · obtain ⟨⟨m, rfl⟩, h4⟩ := h2
    have hodd : ¬2 ∣ m := by omega
    have hm : IsUnit (m : R) := TauCeti.isUnit_natCast_of_forall_prime_dvd (by omega)
      fun p hp hpm ↦ h p hp (hpm.mul_left 2) (.inl fun h ↦ hodd (h ▸ hpm))
    obtain rfl | h1 : m = 1 ∨ 1 < m := by omega
    · simpa using separable_X_add_C (1 : R)
    rw [cyclotomic_two_mul_of_odd (Nat.odd_iff.2 (by omega)) h1, separable_def, derivative_comp,
      derivative_neg, derivative_X, neg_one_mul]
    have hcop := ((separable_def _).1 (separable_cyclotomic_of_isUnit hm)).map (compRingHom (-X))
    rw [coe_compRingHom_apply, coe_compRingHom_apply] at hcop
    exact hcop.neg_right
  · refine separable_cyclotomic_of_isUnit <|
      TauCeti.isUnit_natCast_of_forall_prime_dvd hn fun p hp hpn ↦ h p hp hpn ?_
    by_contra! hc
    exact h2 ⟨hc.1 ▸ hpn, hc.2⟩

/-- If the prime `p` divides `n`, with `4 ∣ n` if `p = 2`, and is not a unit of `R`, then modulo a
maximal ideal containing `p` the polynomial `Φ_n` is a proper power of a cyclotomic polynomial. -/
private theorem exists_isMaximal_cyclotomic_eq_pow {p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hpn : p ∣ n) (h4 : p ≠ 2 ∨ 4 ∣ n) (hu : ¬IsUnit (p : R)) :
    ∃ (I : Ideal R) (m e : ℕ), I.IsMaximal ∧ m ≠ 0 ∧ 2 ≤ e ∧
      cyclotomic n (R ⧸ I) = cyclotomic m (R ⧸ I) ^ e := by
  obtain ⟨I, hI, hpI⟩ := exists_max_ideal_of_mem_nonunits hu
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hpI
  have := Fact.mk hp
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  cases k with
  | zero => exact absurd (by simpa using hpn) hm
  | succ k =>
    refine ⟨I, m, _, hI, right_ne_zero_of_mul hn, ?_, cyclotomic_mul_prime_pow_eq _ hm k.succ_pos⟩
    rw [Nat.add_sub_cancel, pow_succ, ← Nat.mul_sub_one]
    have h2 := hp.two_le
    obtain rfl | hp2 := eq_or_ne p 2
    · simpa using Nat.le_self_pow (show k ≠ 0 by rintro rfl; omega) 2
    · exact (show 2 ≤ p - 1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos k))

/-- **Separability of `Φ_n` over a ring.** For `n ≠ 0`, the cyclotomic polynomial `Φ_n` is separable
over `R` if and only if every prime `p` dividing `n` is invertible in `R`, except that `2` need not
be if `4` does not divide `n`. -/
theorem separable_cyclotomic_iff (hn : n ≠ 0) :
    (cyclotomic n R).Separable ↔
      ∀ p : ℕ, p.Prime → p ∣ n → (p ≠ 2 ∨ 4 ∣ n) → IsUnit (p : R) := by
  refine ⟨fun h p hp hpn h4 ↦ ?_, separable_cyclotomic_of_forall_isUnit⟩
  by_contra hu
  obtain ⟨I, m, e, hI, hm, he, hΦ⟩ := exists_isMaximal_cyclotomic_eq_pow hp hn hpn h4 hu
  have h1 := h.map (f := Ideal.Quotient.mk I)
  rw [map_cyclotomic, hΦ] at h1
  refine not_isUnit_of_natDegree_pos (cyclotomic m (R ⧸ I)) ?_
    (isUnit_of_self_mul_dvd_separable h1 (by rw [← pow_two]; exact pow_dvd_pow _ he))
  simpa [natDegree_cyclotomic] using hm.bot_lt

/-- The polynomial `Φ_0 = 1` has a root only in the zero ring. -/
private theorem subsingleton_of_isRoot_cyclotomic_zero {ζ : R} (hζ : (cyclotomic 0 R).IsRoot ζ) :
    Subsingleton R :=
  subsingleton_of_zero_eq_one (by simpa using hζ.eq_zero.symm)

/-- **Simple roots of `Φ_n`.** The value of `Φ_n′` at a root of `Φ_n` in `R` is a unit if and only
if every prime `p` dividing `n` is invertible in `R`, except that `2` need not be if `4` does not
divide `n`. -/
theorem IsRoot.isUnit_eval_derivative_cyclotomic_iff {ζ : R} (hζ : (cyclotomic n R).IsRoot ζ) :
    IsUnit ((cyclotomic n R).derivative.eval ζ) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → (p ≠ 2 ∨ 4 ∣ n) → IsUnit (p : R) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := subsingleton_of_isRoot_cyclotomic_zero hζ
    exact iff_of_true (isUnit_of_subsingleton _) fun _ _ _ _ ↦ isUnit_of_subsingleton _
  refine ⟨fun h p hp hpn h4 ↦ ?_, fun h ↦ ?_⟩
  · by_contra hu
    obtain ⟨I, m, e, hI, -, he, hΦ⟩ := exists_isMaximal_cyclotomic_eq_pow hp hn hpn h4 hu
    -- Modulo `I`, the root `ζ` of `Φ_n = Φ_m ^ e` is a multiple root.
    have h0 := hζ.map (f := Ideal.Quotient.mk I)
    rw [map_cyclotomic, hΦ, IsRoot.def, eval_pow] at h0
    have h1 := (h.map (Ideal.Quotient.mk I)).ne_zero
    rw [← eval_map_apply, ← derivative_map, map_cyclotomic, hΦ, derivative_pow] at h1
    exact h1 (by simp [eq_zero_of_pow_eq_zero h0, show e - 1 ≠ 0 by omega])
  · simpa [coe_aeval_eq_eval] using isUnit_aeval_of_isCoprime (x := ζ)
      (by rwa [coe_aeval_eq_eval]) (separable_cyclotomic_of_forall_isUnit h)

/-- If no prime is invertible in `R`, the condition of `Polynomial.separable_cyclotomic_iff` says
that `n ≤ 2`. -/
private theorem forall_isUnit_natCast_iff_le_two [IsLocalHom (algebraMap ℤ R)] (hn0 : n ≠ 0) :
    (∀ p : ℕ, p.Prime → p ∣ n → (p ≠ 2 ∨ 4 ∣ n) → IsUnit (p : R)) ↔ n ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun h2 p hp hpn h4 ↦ ?_⟩
  · by_contra! hn
    have hbad {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (h4 : p ≠ 2 ∨ 4 ∣ n) : False :=
      hp.ne_one ((isUnit_natCast_iff_eq_one (R := R)).1 (h p hp hpn h4))
    obtain h4 | ⟨p, hp, hpn, hodd⟩ := Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hn
    · exact hbad Nat.prime_two ((by norm_num : 2 ∣ 4).trans h4) (.inr h4)
    · exact hbad hp hpn (.inl fun h ↦ by simp [h, ← Nat.not_even_iff_odd] at hodd)
  · have := hp.two_le
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
    omega

/-- If no prime is invertible in `R`, for instance over `ℤ`, the only separable cyclotomic
polynomials are `Φ_0 = 1`, `Φ_1 = X - 1` and `Φ_2 = X + 1`. -/
theorem separable_cyclotomic_iff_le_two [IsLocalHom (algebraMap ℤ R)] :
    (cyclotomic n R).Separable ↔ n ≤ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (separable_cyclotomic_iff hn).trans (forall_isUnit_natCast_iff_le_two hn)

/-- If no prime is invertible in `R`, for instance in the ring of integers of a number field, the
value of `Φ_n′` at a root of `Φ_n` in `R` is a unit if and only if `n ≤ 2`. -/
theorem IsRoot.isUnit_eval_derivative_cyclotomic_iff_le_two [IsLocalHom (algebraMap ℤ R)] {ζ : R}
    (hζ : (cyclotomic n R).IsRoot ζ) :
    IsUnit ((cyclotomic n R).derivative.eval ζ) ↔ n ≤ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := subsingleton_of_isRoot_cyclotomic_zero hζ
    exact iff_of_true (isUnit_of_subsingleton _) (Nat.zero_le 2)
  · exact hζ.isUnit_eval_derivative_cyclotomic_iff.trans (forall_isUnit_natCast_iff_le_two hn)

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
