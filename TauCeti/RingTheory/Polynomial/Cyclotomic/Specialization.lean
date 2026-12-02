/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Specialization of roots of unity at prime level

If two integer polynomials agree at a `p`-th root of unity in characteristic zero, then their
values at `1` are congruent modulo the prime `p`
(`Polynomial.eval_one_modEq_of_aeval_eq_of_pow_eq_one`). When `f(ζ) = 0` for a primitive `p`-th
root `ζ` in a characteristic-zero integral domain and `(f.comp (X + 1)).coeff m = 0` for all
`m < k`, dividing out `(X - 1)^k` reduces to evaluating at `1` and gives
`p ∣ (f.comp (X + 1)).coeff k` (`Polynomial.dvd_coeff_comp_X_add_one_of_aeval_eq_zero`).
The primitive-root case uses `Polynomial.cyclotomic_eq_minpoly` and
`Polynomial.eval_one_cyclotomic_prime`.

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

/-- If `f : ℤ[X]` vanishes at a primitive `p`-th root of unity `ζ` in a characteristic-zero
integral domain `K` for a prime `p`, and `(f.comp (X + 1)).coeff m = 0` for all `m < k`, then
`p` divides `(f.comp (X + 1)).coeff k`. -/
theorem dvd_coeff_comp_X_add_one_of_aeval_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] (f : ℤ[X]) {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (k : ℕ) (hvan : ∀ m < k, (f.comp (X + 1)).coeff m = 0) (hzero : aeval ζ f = 0) :
    (p : ℤ) ∣ (f.comp (X + 1)).coeff k := by
  obtain ⟨h, hf₁_eq⟩ := X_pow_dvd_iff.mpr hvan
  let q : ℤ[X] := h.comp (X - 1)
  have hf_eq : f = (X - 1) ^ k * q := by
    have hcomp : f = (f.comp (X + 1)).comp (X - 1) := by simp [comp_assoc]
    rw [hcomp, hf₁_eq]
    simp only [mul_comp, pow_comp, X_comp, q]
  have hζ_ne : ζ ≠ 1 := hζ.ne_one hp.one_lt
  have hq_root : aeval ζ q = 0 := by
    rw [hf_eq] at hzero
    simp only [map_mul, map_pow, map_sub, aeval_X, map_one] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hζ_ne))
  have hq1_eq : q.eval 1 = (f.comp (X + 1)).coeff k := by
    simp only [q, eval_comp, eval_sub, eval_X, eval_one, sub_self]
    rw [← coeff_zero_eq_eval_zero, ← coeff_X_pow_mul h k 0, zero_add, ← hf₁_eq]
  rw [← hq1_eq]
  exact Int.modEq_zero_iff_dvd.1 (by
    simpa using q.eval_one_modEq_of_aeval_eq_of_pow_eq_one 0 hp hζ.pow_eq_one
      (by simpa using hq_root))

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
