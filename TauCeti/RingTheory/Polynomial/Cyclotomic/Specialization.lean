/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Specialization of roots of unity at prime level

If two integer polynomials agree at a `p`-th root of unity in characteristic zero, then their
values at `1` are congruent modulo the prime `p`
(`Polynomial.eval_one_modEq_of_aeval_eq_of_pow_eq_one`). The primitive-root case uses
`Polynomial.cyclotomic_eq_minpoly` and `Polynomial.eval_one_cyclotomic_prime`. When `f : ℤ[X]`
satisfies `f(ζ) = 0` for a root `ζ` of the `p ^ (r + 1)`-th cyclotomic polynomial in a
characteristic-zero ring and `(f.comp (X + 1)).coeff m = 0` for all `m < k`, factoring
`f = (X - 1)^k * q` in `ℤ[X]`, specializing `ℤ[X]` at a prime ideal containing `ker (aeval ζ)` and
disjoint from `ℤ⁰`, and cancelling `(ξ - 1)^k` reduces the claim to evaluating the quotient `q` at
`1` modulo `p` via `Polynomial.cyclotomic_eq_minpoly` and `Polynomial.eval_one_cyclotomic_prime_pow`
(`Polynomial.natCast_dvd_coeff_comp_X_add_one_of_cyclotomic_of_forall_lt_eq_zero_of_aeval_eq_zero`).

For an array of integer coefficients, if all but one row vanish under cyclotomic evaluation
and the distinguished row has value `e * ζ ^ k`, the weighted sum of the ordinary row sums is
congruent to `e` times
that row's weight. In a prime-index character expansion, the cyclotomic evaluations are the
coefficients on the generator coset, whereas the ordinary row sums are the coefficients on
the subgroup. A zero weight on the surviving row therefore forces divisibility by `p`.
-/

public section

open scoped BigOperators nonZeroDivisors

namespace Polynomial

private theorem eval_one_modEq_of_aeval_eq_of_pow_eq_one_field {K : Type*}
    [Field K] [CharZero K] (P Q : ℤ[X]) {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : ζ ^ p = 1)
    (h : aeval ζ P = aeval ζ Q) : P.eval 1 ≡ Q.eval 1 [ZMOD (p : ℤ)] := by
  by_cases hz : ζ = 1
  · have hc (T : ℤ[X]) : aeval (1 : K) T = Int.cast (R := K) (T.eval 1) := by
      simpa only [map_one, algebraMap_int_eq, Int.coe_castRingHom] using
        (aeval_algebraMap_apply_eq_algebraMap_eval (A := K) (1 : ℤ) T)
    rw [hz, hc, hc] at h
    rw [Int.cast_injective h]
  have : Fact p.Prime := ⟨hp⟩
  have hprim : IsPrimitiveRoot ζ p := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζ hz)
  have hd : cyclotomic p ℤ ∣ Q - P := by
    rw [cyclotomic_eq_minpoly hprim hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hp.pos) (by rw [map_sub, h, sub_self])
  have he := _root_.map_dvd (evalRingHom (1 : ℤ)) hd
  exact Int.modEq_of_dvd (by simpa only [coe_evalRingHom, eval_one_cyclotomic_prime, eval_sub]
    using he)

/-- If two integer polynomials agree at a `p`-th root of unity in a characteristic-zero ring,
their values at `1` agree modulo `p`. The root need not be primitive. -/
theorem eval_one_modEq_of_aeval_eq_of_pow_eq_one {A : Type*} [CommRing A] [CharZero A]
    (P Q : ℤ[X]) {p : ℕ} (hp : p.Prime) {ζ : A} (hζ : ζ ^ p = 1)
    (h : aeval ζ P = aeval ζ Q) : P.eval 1 ≡ Q.eval 1 [ZMOD (p : ℤ)] := by
  -- A prime avoiding the nonzero integers gives a characteristic-zero field specialization.
  let S := (ℤ⁰).map (Int.castRingHom A)
  have hS : Disjoint ((⊥ : Ideal A) : Set A) S := by
    refine Set.disjoint_left.2 ?_
    rintro x hx ⟨m, hm, rfl⟩
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hm) (Int.cast_eq_zero.mp (Ideal.mem_bot.mp hx))
  obtain ⟨I, hI, _, hIS⟩ := (⊥ : Ideal A).exists_le_prime_disjoint S hS
  have : CharZero (A ⧸ I) := charZero_of_inj_zero fun n hn ↦ by
    by_contra hn'
    exact Set.disjoint_left.mp hIS (Ideal.Quotient.eq_zero_iff_mem.mp hn)
      ⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hn'), by simp⟩
  let K := FractionRing (A ⧸ I)
  let f : A →+* K := (algebraMap (A ⧸ I) K).comp (Ideal.Quotient.mk I)
  apply eval_one_modEq_of_aeval_eq_of_pow_eq_one_field P Q hp (ζ := f ζ)
  · simpa only [map_pow, map_one] using congrArg f hζ
  · simpa only [aeval_def, algebraMap_int_eq, ringHom_eval₂_intCastRingHom] using congrArg f h

/-- If `f : ℤ[X]` vanishes at a root `ζ` of the `p ^ (r + 1)`-th cyclotomic polynomial in a
characteristic-zero ring `A` for a prime `p`, and `(f.comp (X + 1)).coeff m = 0` for all `m < k`,
then `p` divides `(f.comp (X + 1)).coeff k`. -/
theorem natCast_dvd_coeff_comp_X_add_one_of_cyclotomic_of_forall_lt_eq_zero_of_aeval_eq_zero
    {A : Type*} [Ring A] [CharZero A] (f : ℤ[X]) {p r : ℕ} (hp : p.Prime) {ζ : A}
    (hζ : (cyclotomic (p ^ (r + 1)) A).IsRoot ζ) (k : ℕ)
    (hvan : ∀ m < k, (f.comp (X + 1)).coeff m = 0) (hzero : aeval ζ f = 0) :
    (p : ℤ) ∣ (f.comp (X + 1)).coeff k := by
  let J : Ideal ℤ[X] := RingHom.ker (aeval (R := ℤ) ζ).toRingHom
  let S := (ℤ⁰).map (Int.castRingHom ℤ[X])
  have hS : Disjoint (J : Set ℤ[X]) S := Set.disjoint_left.2 fun x hx ⟨m, hm, hmx⟩ ↦
    (mem_nonZeroDivisors_iff_ne_zero.mp hm) (by simpa [J, ← hmx] using RingHom.mem_ker.mp hx)
  obtain ⟨I, hI, hJI, hIS⟩ := J.exists_le_prime_disjoint S hS
  have : CharZero (ℤ[X] ⧸ I) := charZero_of_inj_zero fun n hn ↦ by
    by_contra hn'
    exact Set.disjoint_left.mp hIS (Ideal.Quotient.eq_zero_iff_mem.mp hn)
      ⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hn'), by simp⟩
  let K := FractionRing (ℤ[X] ⧸ I)
  let φ : ℤ[X] →+* K := (algebraMap (ℤ[X] ⧸ I) K).comp (Ideal.Quotient.mk I)
  have hφ0 (g : ℤ[X]) (hg : aeval ζ g = 0) : eval₂ (Int.castRingHom K) (φ X) g = 0 := by
    rw [eval₂_intCastRingHom_X, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJI (RingHom.mem_ker.mpr hg)), map_zero]
  suffices ∀ (L : Type) [Field L] [CharZero L] (ξ : L),
      (∀ g : ℤ[X], aeval ζ g = 0 → eval₂ (Int.castRingHom L) ξ g = 0) →
        (p : ℤ) ∣ (f.comp (X + 1)).coeff k from this K (φ X) hφ0
  intro L _ _ ξ hξ0
  have hζL : (cyclotomic (p ^ (r + 1)) L).IsRoot ξ := by
    rw [IsRoot, ← map_cyclotomic_int (p ^ (r + 1)) L, eval_map]
    exact hξ0 _ (by rwa [aeval_def, algebraMap_int_eq, ← eval_map, map_cyclotomic_int])
  have : Fact p.Prime := ⟨hp⟩
  have hprim : IsPrimitiveRoot ξ (p ^ (r + 1)) :=
    (isRoot_cyclotomic_iff_charZero (pow_pos hp.pos _)).mp hζL
  have hne : ξ - 1 ≠ 0 :=
    sub_ne_zero.mpr (hprim.ne_one (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero r)))
  obtain ⟨q, hf_eq⟩ : (X - 1) ^ k ∣ f := by
    rw [← C_1, X_sub_C_pow_dvd_iff, C_1]
    exact X_pow_dvd_iff.mpr hvan
  have hq_root : aeval ξ q = 0 := by
    have hf0 : aeval ξ f = 0 := by rw [aeval_def, algebraMap_int_eq]; exact hξ0 f hzero
    simp only [hf_eq, map_mul, map_pow, map_sub, aeval_X, map_one] at hf0
    exact (mul_eq_zero.mp hf0).resolve_left (pow_ne_zero k hne)
  have hd : cyclotomic (p ^ (r + 1)) ℤ ∣ q := by
    rw [cyclotomic_eq_minpoly hprim (pow_pos hp.pos _)]
    exact minpoly.isIntegrallyClosed_dvd (hprim.isIntegral (pow_pos hp.pos _)) hq_root
  have hq1 : (f.comp (X + 1)).coeff k = q.eval 1 := by
    simp [hf_eq, mul_comp, pow_comp, coeff_X_pow_mul', coeff_zero_eq_eval_zero]
  simpa only [hq1, coe_evalRingHom, eval_one_cyclotomic_prime_pow (R := ℤ) (p := p) r] using
    _root_.map_dvd (evalRingHom (1 : ℤ)) hd

end Polynomial

namespace Nat.Prime

open Polynomial

/-- If the cyclotomic evaluations of the rows `a i` vanish off `i₀`, and the row at `i₀`
evaluates to `e * ζ ^ k`, then the sum of their ordinary row sums weighted by `w` is
congruent to `e * w i₀` modulo `p`. In particular, if `w i₀ = 0`, the sum is divisible by `p`. -/
theorem sum_mul_sum_modEq_of_sum_mul_pow_eq_single {A ι : Type*} [CommRing A] [CharZero A]
    {p : ℕ} (hp : p.Prime) {ζ : A} (hζ : ζ ^ p = 1) (s : Finset ι) {i₀ : ι}
    (hi₀ : i₀ ∈ s) (a : ι → Fin p → ℤ) (w : ι → ℤ) {e : ℤ} {k : ℕ}
    (h₀ : ∑ j : Fin p, (a i₀ j : A) * ζ ^ j.val = (e : A) * ζ ^ k)
    (h : ∀ i ∈ s, i ≠ i₀ → ∑ j : Fin p, (a i j : A) * ζ ^ j.val = 0) :
    (∑ i ∈ s, w i * ∑ j : Fin p, a i j) ≡ e * w i₀ [ZMOD (p : ℤ)] := by
  let P : ℤ[X] := ∑ i ∈ s, C (w i) * ∑ j : Fin p, C (a i j) * X ^ j.val
  let Q : ℤ[X] := C (e * w i₀) * X ^ k
  have hPQ : aeval ζ P = aeval ζ Q := by
    simp only [P, Q, map_sum, map_mul, map_pow, aeval_C, aeval_X, algebraMap_int_eq,
      Int.coe_castRingHom]
    rw [Finset.sum_eq_single_of_mem i₀ hi₀ (fun i hi hne ↦ by rw [h i hi hne, mul_zero]), h₀]
    ring
  simpa only [P, Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] using
    P.eval_one_modEq_of_aeval_eq_of_pow_eq_one Q hp hζ hPQ

end Nat.Prime
