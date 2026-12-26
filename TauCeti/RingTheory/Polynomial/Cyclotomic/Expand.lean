/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.Algebra.Polynomial.Map.ZMod

/-!
# Cyclotomic expansion and derivative size

When every prime divisor of a positive integer `m` divides `n`, the cyclotomic polynomial
`Φ_(n*m)` is `Φ_n(X^m)`. At a primitive root of order `n*m`, the norm of its derivative is
`m` times the norm of `Φ_n′` at the corresponding root of order `n`. Thus the logarithmic
error after removing the scale `m` is bounded using only the roots at level `n`.

For arbitrary `m` and `a`, the `a`-th power of a primitive `m`-th root of unity is a primitive
root of order `m / gcd(m, a)`, so `Φ_m` divides `Φ_(m / gcd(m, a))(X^a)` over every commutative
ring (`TauCeti.cyclotomic_dvd_expand_cyclotomic`). Consequently, in any algebra, the `a`-th power
of a root of `Φ_m` is a root of `Φ_(m / gcd(m, a))`
(`TauCeti.aeval_pow_cyclotomic_div_gcd_eq_zero`); no primitivity or domain hypothesis is needed.

Modulo a prime `p`, the cyclotomic polynomial of order `p ^ a * m` with `p ∤ m` is congruent to
the `φ(p ^ a)`-th power of that of order `m`, over every ring
(`TauCeti.C_dvd_cyclotomic_prime_pow_mul_sub_pow`; Habiro, Lemma 4.1). Hence the cyclotomic
polynomials of two orders with the same `p'`-part lie in each other's radical modulo `p`
(`TauCeti.cyclotomic_prime_pow_mul_mem_radical`,
`TauCeti.cyclotomic_prime_pow_mul_mem_radical_of_mem`). So, for `n ≠ 0` and every `i`, the product
of the `Φ_{p ^ i * d}` over the divisors `d` of `n` lies in the radical of
`(p, X ^ (p ^ a * n) - 1)`
(`TauCeti.prod_cyclotomic_prime_pow_mul_mem_radical`).

The derivative estimate is the cyclotomic part of the different estimate
`New.Parameters.exists_abs_log_le_and_apply_deltaE_eq` in
`grh/src/New/Derivatives/Field/ChosenPlaces.lean` of <https://github.com/lsernau/grh-lean> (`72fead1`).

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Lemma 4.1 and its congruence (4.1), p. 1134.
-/

public section

namespace TauCeti

open Polynomial

/-- Expanding `Φ_n` by a nonzero factor supported on the primes of `n` gives `Φ_(n*m)`.
This generalises Mathlib's `Polynomial.expand_cyclotomic_of_dvd` from `m ∣ n` to `m` whose prime
factors all divide `n`. -/
theorem cyclotomic_expand_eq_cyclotomic_of_primeFactors_subset (R : Type*) [CommRing R]
    {n m : ℕ} (hm : m ≠ 0) (h : m.primeFactors ⊆ n.primeFactors) :
    expand R m (cyclotomic n R) = cyclotomic (n * m) R := by
  induction m using Nat.recOnMul generalizing n with
  | zero => exact (hm rfl).elim
  | one => simp
  | prime p hp =>
    exact expand_cyclotomic_of_dvd
      (Nat.dvd_of_mem_primeFactors (h hp.mem_primeFactors_self)) R
  | mul a b ha hb =>
    have ha₀ : a ≠ 0 := fun e ↦ hm (by simp [e])
    have hb₀ : b ≠ 0 := fun e ↦ hm (by simp [e])
    rw [Nat.primeFactors_mul ha₀ hb₀, Finset.union_subset_iff] at h
    have h' : a.primeFactors ⊆ (n * b).primeFactors := by
      intro p hp
      have hpn := h.1 hp
      have hn := (Nat.mem_primeFactors.mp hpn).2.2
      exact Nat.primeFactors_mono (dvd_mul_right n b) (mul_ne_zero hn hb₀) hpn
    rw [expand_mul, hb hb₀ h.2, ha ha₀ h', mul_right_comm, mul_assoc]

/-- `Φ_m` divides `Φ_(m / gcd(m, a))(X^a)` over every commutative ring: the `a`-th power of a
primitive `m`-th root of unity is a primitive root of order `m / gcd(m, a)`. For `a = 0` this is
`Φ_m ∣ Φ_1(1) = 0`, and for `m = 0` it is `1 ∣ Φ_0(X^a)`. -/
theorem cyclotomic_dvd_expand_cyclotomic (R : Type*) [CommRing R] (m a : ℕ) :
    cyclotomic m R ∣ expand R a (cyclotomic (m / m.gcd a) R) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hμ := Complex.isPrimitiveRoot_exp m hm.ne'
  have hg : m.gcd a ≠ 0 := (Nat.gcd_pos_of_pos_left a hm).ne'
  have h : cyclotomic m ℤ ∣ expand ℤ a (cyclotomic (m / m.gcd a) ℤ) := by
    rw [cyclotomic_eq_minpoly hμ hm]
    refine minpoly.isIntegrallyClosed_dvd (hμ.isIntegral hm) ?_
    rw [expand_aeval, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hμ.pow_div_gcd a hg).isRoot_cyclotomic (Nat.div_gcd_pos_of_pos_left a hm)
  simpa [map_expand] using Polynomial.map_dvd (Int.castRingHom R) h

/-- In any algebra, the `a`-th power of a root of `Φ_m` is a root of `Φ_(m / gcd(m, a))`. -/
theorem aeval_pow_cyclotomic_div_gcd_eq_zero {R B : Type*} [CommRing R] [Semiring B]
    [Algebra R B] {m : ℕ} {ζ : B} (hζ : aeval ζ (cyclotomic m R) = 0) (a : ℕ) :
    aeval (ζ ^ a) (cyclotomic (m / m.gcd a) R) = 0 := by
  obtain ⟨c, hc⟩ := cyclotomic_dvd_expand_cyclotomic R m a
  rw [← expand_aeval, hc, map_mul, hζ, zero_mul]

/-- On the unit circle the derivative of `Φ_(n*m)` has norm `m` times the norm of
`Φ_n′` at `z ^ m`, when `m` introduces no new prime divisors. -/
theorem norm_eval_derivative_cyclotomic_mul {n m : ℕ} {z : ℂ}
    (h : m.primeFactors ⊆ n.primeFactors) (hz : ‖z‖ = 1) :
    ‖(cyclotomic (n * m) ℂ).derivative.eval z‖ =
      (m : ℝ) * ‖(cyclotomic n ℂ).derivative.eval (z ^ m)‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [← cyclotomic_expand_eq_cyclotomic_of_primeFactors_subset ℂ hm h, derivative_expand]
  simp [expand_eval, hz, mul_comm]

/-- At a primitive root of order `n*m`, the norm of the derivative is `m` times a positive
factor whose absolute logarithm is bounded by a sum over the primitive roots of order `n`. -/
theorem exists_pos_norm_eval_derivative_cyclotomic_mul {n m : ℕ} {z : ℂ}
    (h₀ : n * m ≠ 0) (h : m.primeFactors ⊆ n.primeFactors) (hz : IsPrimitiveRoot z (n * m)) :
    ∃ A : ℝ, 0 < A ∧ ‖(cyclotomic (n * m) ℂ).derivative.eval z‖ = (m : ℝ) * A ∧
      |Real.log A| ≤ ∑ w ∈ primitiveRoots n ℂ, |Real.log ‖(cyclotomic n ℂ).derivative.eval w‖| := by
  have hm : m ≠ 0 := right_ne_zero_of_mul h₀
  have hn : 0 < n := Nat.pos_of_ne_zero (left_ne_zero_of_mul h₀)
  have hw : IsPrimitiveRoot (z ^ m) n := by
    simpa [Nat.mul_div_cancel _ hm.bot_lt] using hz.pow_of_dvd hm (dvd_mul_left m n)
  have : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  have hne := (separable_cyclotomic n ℂ).eval₂_derivative_ne_zero (RingHom.id ℂ)
    (by simpa only [eval₂_id, IsRoot.def] using hw.isRoot_cyclotomic hn)
  refine ⟨‖(cyclotomic n ℂ).derivative.eval (z ^ m)‖, ?_,
    norm_eval_derivative_cyclotomic_mul h (hz.norm'_eq_one h₀), ?_⟩
  · exact norm_pos_iff.mpr (by simpa only [eval₂_id] using hne)
  · exact Finset.single_le_sum (f := fun w ↦ |Real.log ‖(cyclotomic n ℂ).derivative.eval w‖|)
      (fun _ _ ↦ abs_nonneg _) ((mem_primitiveRoots hn).mpr hw)

/-! ### Congruences modulo a prime -/

section Congruence

open scoped Nat

variable {R : Type*} [CommRing R]

variable (R) in
/-- **Habiro's congruence** (Habiro, *Cyclotomic completions of polynomial rings*, 2004,
Lemma 4.1). Modulo `p`, the cyclotomic polynomial of order `p ^ a * m` with `p ∤ m` is the
`φ (p ^ a)`-th power of the cyclotomic polynomial of order `m`, over every ring. -/
theorem C_dvd_cyclotomic_prime_pow_mul_sub_pow {p m : ℕ} [hp : Fact p.Prime] (hm : ¬p ∣ m)
    (a : ℕ) : C (p : R) ∣ cyclotomic (p ^ a * m) R - cyclotomic m R ^ φ (p ^ a) := by
  -- Over `ℤ`, the difference vanishes modulo `p` by the identity in characteristic `p`.
  have hZ : C (p : ℤ) ∣ cyclotomic (p ^ a * m) ℤ - cyclotomic m ℤ ^ φ (p ^ a) := by
    have h0 : (cyclotomic (p ^ a * m) ℤ - cyclotomic m ℤ ^ φ (p ^ a)).map
        (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_cyclotomic_int, map_cyclotomic_int,
        sub_eq_zero]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ha.ne'
        rw [cyclotomic_mul_prime_pow_eq (ZMod p) hm ha, Nat.totient_prime_pow_succ hp.out,
          Nat.add_sub_cancel, Nat.mul_sub_one, pow_succ p b]
    rw [C_eq_natCast]
    exact (map_intCastRingHom_zmod_eq_zero_iff _).1 h0
  simpa [Polynomial.map_sub, Polynomial.map_pow, map_cyclotomic_int] using
    Polynomial.map_dvd (Int.castRingHom R) hZ

/-- Two orders with the same `p'`-part have cyclotomic polynomials lying in each other's radical
modulo `p`: `Φ_{p ^ a * c} ∈ √((Φ_{p ^ b * c}) + p R[X])`. -/
theorem cyclotomic_prime_pow_mul_mem_radical {p : ℕ} [hp : Fact p.Prime] (c a b : ℕ) :
    cyclotomic (p ^ a * c) R ∈
      (Ideal.span {cyclotomic (p ^ b * c) R} ⊔ (Ideal.span {(p : R)}).map C).radical := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [Ideal.span_singleton_one, Ideal.radical_top]
  -- Pass to the `p'`-part `c` of the orders.
  obtain ⟨e, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc0 p hp.out.ne_one
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  generalize a + e = a
  generalize b + e = b
  -- Modulo `p`, both `Φ_{p ^ a * c} ^ φ (p ^ b)` and `Φ_{p ^ b * c} ^ φ (p ^ a)` are
  -- `Φ_c ^ (φ (p ^ a) * φ (p ^ b))`.
  have h₁ := (C_dvd_cyclotomic_prime_pow_mul_sub_pow R hc a).trans
    (sub_dvd_pow_sub_pow _ _ (φ (p ^ b)))
  have h₂ := (C_dvd_cyclotomic_prime_pow_mul_sub_pow R hc b).trans
    (sub_dvd_pow_sub_pow _ _ (φ (p ^ a)))
  rw [← pow_mul] at h₁ h₂
  rw [mul_comm (φ (p ^ b))] at h₂
  obtain ⟨h, hh⟩ := dvd_sub h₁ h₂
  rw [sub_sub_sub_cancel_right, sub_eq_iff_eq_add'] at hh
  refine ⟨φ (p ^ b), ?_⟩
  rw [hh, Ideal.map_span, Set.image_singleton]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr
    (dvd_pow_self _ (Nat.totient_pos.mpr (pow_pos hp.out.pos a)).ne'))
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

/-- If an ideal `I` of `R[X]` contains the prime `p` and a cyclotomic polynomial `Φ_{p ^ b * c}`,
then its radical contains `Φ_{p ^ a * c}` for every `a`. -/
theorem cyclotomic_prime_pow_mul_mem_radical_of_mem {p : ℕ} [Fact p.Prime] {I : Ideal R[X]}
    (hI : (p : R[X]) ∈ I) (a : ℕ) {b c : ℕ} (h : cyclotomic (p ^ b * c) R ∈ I) :
    cyclotomic (p ^ a * c) R ∈ I.radical := by
  refine Ideal.radical_mono (sup_le ?_ ?_) (cyclotomic_prime_pow_mul_mem_radical (R := R) c a b)
  · exact (Ideal.span_singleton_le_iff_mem I).2 h
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact (Ideal.span_singleton_le_iff_mem I).2 hI

/-- For `n ≠ 0` and every `i`, the product of the `Φ_{p ^ i * d}` over the divisors `d` of `n` lies
in the radical of `(p, X ^ (p ^ a * n) - 1)`. -/
theorem prod_cyclotomic_prime_pow_mul_mem_radical {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    (a i : ℕ) : ∏ d ∈ n.divisors, cyclotomic (p ^ i * d) R ∈
      (Ideal.span {(p : R[X]), X ^ (p ^ a * n) - 1}).radical := by
  -- A prime ideal containing `p` and `X ^ (p ^ a * n) - 1` contains some `Φ_{p ^ b * d}` with
  -- `d ∣ n`, and hence `Φ_{p ^ i * d}`.
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hP, hP'⟩
  have hX : (X ^ (p ^ a * n) - 1 : R[X]) ∈ P := hP (Ideal.subset_span (by simp))
  rw [← prod_cyclotomic_eq_X_pow_sub_one
    (Nat.mul_pos (pow_pos hp.out.pos a) (Nat.pos_of_ne_zero hn)), hP'.prod_mem_iff] at hX
  obtain ⟨d, hd, hdP⟩ := hX
  obtain ⟨q, e, hq, he, rfl⟩ := (Nat.dvd_mul).1 (Nat.dvd_of_mem_divisors hd)
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp.out).1 hq
  refine hP'.prod_mem_iff.2 ⟨e, Nat.mem_divisors.2 ⟨he, hn⟩, ?_⟩
  simpa only [hP'.radical] using cyclotomic_prime_pow_mul_mem_radical_of_mem
    (hP (Ideal.subset_span (by simp))) i hdP

end Congruence

end TauCeti
