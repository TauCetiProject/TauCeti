/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.DeltaRing.QDividedPower
public import TauCeti.RingTheory.FilteredAlgebra.Adjoin
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.Polynomial.Div
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.QInteger

/-!
# Numerators of the lifts of iterated divided powers

Let `D` be a `δ`-ring for a prime `p` and `q ∈ D`. Choose `a n` and `b n` with
`p = (q - 1) ^ φ(p ^ (n + 1)) a n + Φ_{p ^ (n + 1)}(q) b n`, where the exponent is the value of
Euler's function. For `x ∈ D` define recursively `Γ₀ = x` and

`Γ_{n + 1} = φ Γ_n - Φ_{p ^ (n + 1)}(q) b_n δ Γ_n = Γ_n ^ p + (q - 1) ^ φ(p ^ (n + 1)) a_n δ Γ_n`.

These elements were introduced by Meyer and Wagner to lift the iterated divided powers of `x ^ α`,
for `α ≥ 2`, to the `q`-divided power envelope of the ideal `(x ^ α)`. The lift of the `n`-fold
iterate of `y ↦ y ^ p / p` is `Γ_n ^ α` divided by `∏_{i = 1}^n Φ_{p ^ i}(q) ^ (p ^ (n - i))`. This
file proves what is needed for it, in any `δ`-ring `D` and for `α ≠ 1`:

* `Γ_n ≡ x ^ (p ^ n)` modulo `q - 1`;
* if `x ^ α` and `q - 1` have degree one in a filtration, then `Γ_n ^ α` has degree `p ^ n`;
* if `[p]_q` divides `φ (x ^ α)`, the element `q` has rank one and `p` is a nonzerodivisor modulo
  the denominator, then the denominator divides `Γ_n ^ α`.

For the last statement give `φ^i x` weight `1` and `Φ_{p ^ i}(q)` weight `α`, for `i ≤ n`, where for
`i = 0` this is `Φ₁(q) = q - 1`. Then a multiple of `Γ_n` by a power of `p` has weight at least
`p ^ (n - i)`. This is proved by induction on `n`, and the powers of `p` come from the formula
`p δ Γ = φ Γ - Γ ^ p`. As `Φ_{p ^ i}(q)` divides `(φ^i x) ^ α`, elements of weight `α m` are
divisible by its `m`-th power. Finally, the values `Φ_{p ^ i}(q)` are pairwise coprime once `p` is
inverted. In contrast to the original proof, this does not use the free `δ`-ring on `x`, or that its
Frobenius is flat.

## Main definitions

* `TauCeti.QCrys.iteratedDenominator`: the product `∏_{i = 1}^n Φ_{p ^ i}(q) ^ (p ^ (n - i))`.
* `TauCeti.QCrys.iteratedNumerator`: the elements `Γ_n`.

## Main results

* `TauCeti.QCrys.map_iteratedNumerator_of_map_eq_one`: `Γ_n` reduces to `x ^ (p ^ n)` at `q = 1`.
* `TauCeti.QCrys.iteratedNumerator_pow_mem`: the degree of `Γ_n ^ α`.
* `TauCeti.QCrys.iteratedDenominator_dvd_iteratedNumerator_pow`: the divisibility.
* `TauCeti.QCrys.isSMulRegular_quotient_iteratedDenominator_of_flat`: `p` is a nonzerodivisor modulo
  the denominator if `D` is flat over `ℤ[q]`, for instance for a `q`-divided power envelope which is
  flat over `ℤ_p⟦q - 1⟧`.

## References

* S. Meyer and F. Wagner, *q-Hodge complexes and refined TC⁻*, arXiv:2410.23115v4, §3.2,
  Lemma 3.16, for the elements `Γ_n` and the statements about them.
-/

public section

open Finset Polynomial

namespace TauCeti.QCrys

open DeltaRing

section Denominator

variable {D : Type*} [CommRing D]

/-- The denominator `∏_{i = 1}^n Φ_{p ^ i}(q) ^ (p ^ (n - i))` of the lift of the `n`-fold iterated
divided power. At `q = 1` it is the denominator `p ^ (1 + p + ⋯ + p ^ (n - 1))` of the `n`-fold
iterate of `y ↦ y ^ p / p` (`TauCeti.QCrys.iteratedDenominator_at_one`). -/
noncomputable def iteratedDenominator (p : ℕ) (q : D) (n : ℕ) : D :=
  ∏ i ∈ range n, (cyclotomic (p ^ (i + 1)) D).eval q ^ p ^ (n - 1 - i)

variable (p : ℕ) (q : D)

theorem iteratedDenominator_def (n : ℕ) : iteratedDenominator p q n =
    ∏ i ∈ range n, (cyclotomic (p ^ (i + 1)) D).eval q ^ p ^ (n - 1 - i) := (rfl)

@[simp]
theorem iteratedDenominator_zero : iteratedDenominator p q 0 = 1 := by
  simp [iteratedDenominator_def]

/-- The recursion `d_{n + 1} = d_n ^ p Φ_{p ^ (n + 1)}(q)` for the denominators. -/
theorem iteratedDenominator_succ (n : ℕ) : iteratedDenominator p q (n + 1) =
    iteratedDenominator p q n ^ p * (cyclotomic (p ^ (n + 1)) D).eval q := by
  rw [iteratedDenominator_def, iteratedDenominator_def, prod_range_succ, ← prod_pow]
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [← pow_mul, ← pow_succ]
    congr 2
    lia
  · simp

@[simp]
theorem iteratedDenominator_one [Fact p.Prime] : iteratedDenominator p q 1 = qInteger q p := by
  simp [iteratedDenominator_def, eval_cyclotomic_prime_eq_qInteger]

@[simp]
theorem map_iteratedDenominator {E : Type*} [CommRing E] (f : D →+* E) (n : ℕ) :
    f (iteratedDenominator p q n) = iteratedDenominator p (f q) n := by
  simp only [iteratedDenominator_def, map_prod, map_pow]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← map_cyclotomic _ f, eval_map_apply]

@[simp]
theorem iteratedDenominator_at_one [Fact p.Prime] (n : ℕ) :
    iteratedDenominator p (1 : D) n = p ^ ∑ i ∈ range n, p ^ i := by
  simp [iteratedDenominator_def, prod_pow_eq_pow_sum, sum_range_reflect (fun i ↦ p ^ i) n]

/-- If `q - 1` has degree `α ≥ 2`, then `(q - 1) ^ φ(p ^ (n + 1))` has degree `p ^ (n + 1)`. -/
private theorem sub_one_pow_totient_mem [Fact p.Prime] {α : ℕ} (hα : 2 ≤ α) {F : AlgFiltration D}
    (hF : q - 1 ∈ F.ideal α) (n : ℕ) :
    (q - 1) ^ (p ^ (n + 1)).totient ∈ F.ideal (p ^ (n + 1)) := by
  refine F.antitone ?_ (SetLike.pow_mem_graded _ hF)
  have h2 := (Fact.out : p.Prime).two_le
  rw [Nat.totient_prime_pow_succ Fact.out, smul_eq_mul, mul_assoc, pow_succ]
  refine Nat.mul_le_mul_left _ ?_
  calc p ≤ (p - 1) * 2 := by lia
    _ ≤ (p - 1) * α := Nat.mul_le_mul_left _ hα

/-- If `D` is flat over `ℤ[q]`, then `p` is a nonzerodivisor modulo the denominator
`∏_{i = 1}^n Φ_{p ^ i}(q) ^ (p ^ (n - i))`. -/
theorem isSMulRegular_quotient_iteratedDenominator_of_flat
    (hq : (aeval q : ℤ[X] →ₐ[ℤ] D).toRingHom.Flat) (n : ℕ) :
    IsSMulRegular (D ⧸ Ideal.span {iteratedDenominator p q n}) (p : D) := by
  obtain rfl | hp := eq_or_ne p 0
  · -- Here the denominator is `1`, as `Φ₀ = 1`.
    have : Subsingleton (D ⧸ Ideal.span {iteratedDenominator 0 q n}) :=
      Ideal.Quotient.subsingleton_iff.2 (by simp [iteratedDenominator_def])
    exact Function.injective_of_subsingleton _
  have hmonic : (iteratedDenominator p (X : ℤ[X]) n).Monic := by
    rw [iteratedDenominator_def]
    refine monic_prod_of_monic _ _ fun i _ ↦ Monic.pow ?_ _
    rw [← map_cyclotomic _ C, eval_map, eval₂_C_X]
    exact cyclotomic.monic _ _
  have hreg : RingTheory.Sequence.IsWeaklyRegular ℤ[X]
      [iteratedDenominator p (X : ℤ[X]) n, (p : ℤ[X])] := by
    refine (RingTheory.Sequence.isWeaklyRegular_iff_fin _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun f hf ↦ ?_
      simpa [hmonic.ne_zero] using hf
    · refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun f hf ↦ ?_
      have hp' : IsLeftRegular (p : ℤ) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (by exact_mod_cast hp)
      have hf' : iteratedDenominator p (X : ℤ[X]) n ∣ C (p : ℤ) * f := by
        simpa [Ideal.mem_span_singleton] using hf
      simpa [Ideal.mem_span_singleton] using hmonic.dvd_of_dvd_C_mul dvd_rfl hp' hf'
  algebraize [(aeval q : ℤ[X] →ₐ[ℤ] D).toRingHom]
  have hD : algebraMap ℤ[X] D (iteratedDenominator p X n) = iteratedDenominator p q n := by
    simp [RingHom.algebraMap_toAlgebra]
  have h : RingTheory.Sequence.IsWeaklyRegular D [iteratedDenominator p q n, (p : D)] := by
    simpa only [List.map_cons, List.map_nil, hD, map_natCast] using hreg.of_flat (S := D)
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun y hy ↦ ?_
  have hy' := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1
    (h.regular_mod_prev 1 (by simp)) y
  simpa using hy' (by simpa using hy)

end Denominator

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D] {q : D}

variable (p q) in
/-- The elements `Γ_n` of Meyer and Wagner: `Γ₀ = x` and
`Γ_{n + 1} = φ Γ_n - Φ_{p ^ (n + 1)}(q) b_n δ Γ_n`. They are used for `b_n` such that
`p - Φ_{p ^ (n + 1)}(q) b_n` is a multiple of `(q - 1) ^ φ(p ^ (n + 1))`. -/
noncomputable def iteratedNumerator (b : ℕ → D) (x : D) : ℕ → D
  | 0 => x
  | n + 1 => frobenius p D (iteratedNumerator b x n) -
      (cyclotomic (p ^ (n + 1)) D).eval q * (b n * delta p (iteratedNumerator b x n))

variable {a b : ℕ → D} {x : D}

@[simp]
theorem iteratedNumerator_zero : iteratedNumerator p q b x 0 = x := (rfl)

theorem iteratedNumerator_succ (n : ℕ) : iteratedNumerator p q b x (n + 1) =
    frobenius p D (iteratedNumerator p q b x n) -
      (cyclotomic (p ^ (n + 1)) D).eval q * (b n * delta p (iteratedNumerator p q b x n)) := (rfl)

section Relation

variable (hab : ∀ n, (p : D) = (q - 1) ^ (p ^ (n + 1)).totient * a n +
  (cyclotomic (p ^ (n + 1)) D).eval q * b n)
include hab

/-- The second formula `Γ_{n + 1} = Γ_n ^ p + (q - 1) ^ φ(p ^ (n + 1)) a_n δ Γ_n`, for `a_n` and
`b_n` with `p = (q - 1) ^ φ(p ^ (n + 1)) a_n + Φ_{p ^ (n + 1)}(q) b_n`. -/
theorem iteratedNumerator_succ_eq_pow_add (n : ℕ) : iteratedNumerator p q b x (n + 1) =
    iteratedNumerator p q b x n ^ p + (q - 1) ^ (p ^ (n + 1)).totient *
      (a n * delta p (iteratedNumerator p q b x n)) := by
  rw [iteratedNumerator_succ, ← mul_assoc, ← mul_assoc, frobenius_sub_mul_delta_eq (hab n)]

/-- Let `a_n` and `b_n` satisfy `p = (q - 1) ^ φ(p ^ (n + 1)) a_n + Φ_{p ^ (n + 1)}(q) b_n`.
Under a ring homomorphism with `q ↦ 1`, the image of `Γ_n` is that of `x ^ (p ^ n)`. -/
theorem map_iteratedNumerator_of_map_eq_one {R : Type*} [CommRing R] {f : D →+* R}
    (hq : f q = 1) (n : ℕ) :
    f (iteratedNumerator p q b x n) = f x ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : f ((q - 1) ^ (p ^ (n + 1)).totient) = 0 := by
      rw [map_pow, map_sub, map_one, hq, sub_self, zero_pow]
      exact (Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos _)).ne'
    rw [iteratedNumerator_succ_eq_pow_add hab, map_add, map_mul, h, zero_mul, add_zero, map_pow,
      ih, ← pow_mul, ← pow_succ]

/-- Let `a_n` and `b_n` satisfy `p = (q - 1) ^ φ(p ^ (n + 1)) a_n + Φ_{p ^ (n + 1)}(q) b_n`.
If `x` has degree `1` and `q - 1` has degree `α ≥ 2`, then `Γ_n` has degree `p ^ n`. -/
theorem iteratedNumerator_mem {α : ℕ} (hα : 2 ≤ α) {F : AlgFiltration D}
    (hF : q - 1 ∈ F.ideal α) (hx : x ∈ F.ideal 1) (n : ℕ) :
    iteratedNumerator p q b x n ∈ F.ideal (p ^ n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [iteratedNumerator_succ_eq_pow_add hab]
    refine add_mem ?_ (Ideal.mul_mem_right _ _ (sub_one_pow_totient_mem p q hα hF n))
    simpa [pow_succ'] using SetLike.pow_mem_graded p ih

/-- **The degree of `Γ_n ^ α`**: let `a_n` and `b_n` satisfy
`p = (q - 1) ^ φ(p ^ (n + 1)) a_n + Φ_{p ^ (n + 1)}(q) b_n`. If `x ^ α` and `q - 1` have degree
one in a filtration, and `α ≠ 1`, then `Γ_n ^ α` has degree `p ^ n`. -/
theorem iteratedNumerator_pow_mem {α : ℕ} (hα : α ≠ 1) {F : AlgFiltration D}
    (hq : q - 1 ∈ F.ideal 1) (hx : x ^ α ∈ F.ideal 1) (n : ℕ) :
    iteratedNumerator p q b x n ^ α ∈ F.ideal (p ^ n) := by
  refine AlgFiltration.adjoin_pair_ideal_mul_le hx hq _ ?_
  obtain rfl | hα' : α = 0 ∨ 2 ≤ α := by lia
  · simp
  exact SetLike.pow_mem_graded α (iteratedNumerator_mem hab hα'
    (AlgFiltration.mem_adjoin_ideal ![1, α] ![x, q - 1] 1)
    (AlgFiltration.mem_adjoin_ideal ![1, α] ![x, q - 1] 0) n)

end Relation

/-! ### Divisibility by the denominator -/

/-- If `δ q = 0`, then `Φ_{p ^ (i + 1)}(q)` divides `φ (Φ_{p ^ i}(q)) = Φ_{p ^ i}(q ^ p)`. -/
theorem eval_cyclotomic_prime_pow_succ_dvd_frobenius (hq : delta p q = 0)
    (i : ℕ) :
    (cyclotomic (p ^ (i + 1)) D).eval q ∣ frobenius p D ((cyclotomic (p ^ i) D).eval q) := by
  have hp := (Fact.out : p.Prime)
  have h := cyclotomic_dvd_expand_cyclotomic D (p ^ (i + 1)) p
  rw [Nat.gcd_eq_right (dvd_pow_self p i.succ_ne_zero), pow_succ, Nat.mul_div_cancel _ hp.pos,
    ← pow_succ] at h
  have h' := map_dvd (evalRingHom q) h
  rwa [coe_evalRingHom, expand_eval, ← frobenius_apply_of_delta_eq_zero hq,
    ← map_cyclotomic (p ^ i) (frobenius p D), eval_map_apply] at h'

section Saturated

variable (p q) in
/-- The elements `y` such that `p ^ k y`, for some `k`, has weight at least `n`, where `φ^i x` has
weight `1` and `Φ_{p ^ i}(q)` has weight `α`. For `i = 0` the latter is `q - 1`. -/
private noncomputable def saturatedFiltration (α : ℕ) (x : D) (i : ℕ) : AlgFiltration D :=
  ((AlgFiltration.adjoin ![1, α] ![(frobenius p D)^[i] x, (cyclotomic (p ^ i) D).eval q]).map
    (algebraMap D (Localization.Away (p : D)))).comap (algebraMap D (Localization.Away (p : D)))

/-- An element lies in the saturated filtration if a multiple by a power of `p` has the required
weight. -/
private theorem mem_saturatedFiltration_ideal {α i n : ℕ} {y : D} :
    y ∈ (saturatedFiltration p q α x i).ideal n ↔ ∃ k : ℕ, (p : D) ^ k * y ∈
      (AlgFiltration.adjoin ![1, α]
        ![(frobenius p D)^[i] x, (cyclotomic (p ^ i) D).eval q]).ideal n := by
  rw [saturatedFiltration, AlgFiltration.comap_ideal, Ideal.mem_comap, AlgFiltration.map_ideal,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (p : D))]
  simp [Submonoid.mem_powers_iff]

/-- The prime `p` can be cancelled in the saturated filtration. -/
private theorem natCast_mul_mem_saturatedFiltration_ideal_iff {α i n : ℕ} {y : D} :
    (p : D) * y ∈ (saturatedFiltration p q α x i).ideal n ↔
      y ∈ (saturatedFiltration p q α x i).ideal n := by
  refine ⟨fun h ↦ ?_, Ideal.mul_mem_left _ _⟩
  obtain ⟨k, hk⟩ := mem_saturatedFiltration_ideal.1 h
  exact mem_saturatedFiltration_ideal.2 ⟨k + 1, by rwa [pow_succ, mul_assoc]⟩

/-- The saturated filtration contains the one generated by `φ^i x` and `Φ_{p ^ i}(q)`. -/
private theorem mem_saturatedFiltration_ideal_of_mem_adjoin {α i n : ℕ} {y : D}
    (hy : y ∈ (AlgFiltration.adjoin ![1, α]
      ![(frobenius p D)^[i] x, (cyclotomic (p ^ i) D).eval q]).ideal n) :
    y ∈ (saturatedFiltration p q α x i).ideal n :=
  mem_saturatedFiltration_ideal.2 ⟨0, by simpa using hy⟩

/-- The Frobenius maps the saturated filtration for `i` to the one for `i + 1`. -/
private theorem frobenius_mem_saturatedFiltration (hq : delta p q = 0) {α i n : ℕ} {y : D}
    (hy : y ∈ (saturatedFiltration p q α x i).ideal n) :
    frobenius p D y ∈ (saturatedFiltration p q α x (i + 1)).ideal n := by
  obtain ⟨k, hk⟩ := mem_saturatedFiltration_ideal.1 hy
  refine mem_saturatedFiltration_ideal.2 ⟨k, ?_⟩
  rw [show (p : D) ^ k * frobenius p D y = frobenius p D (p ^ k * y) by simp, ← Ideal.mem_comap,
    ← AlgFiltration.comap_ideal]
  refine AlgFiltration.adjoin_ideal_le_iff.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) n hk
  · simpa [Function.iterate_succ_apply'] using AlgFiltration.mem_adjoin_ideal ![1, α]
      ![(frobenius p D)^[i + 1] x, (cyclotomic (p ^ (i + 1)) D).eval q] 0
  · rw [AlgFiltration.comap_ideal, Ideal.mem_comap]
    exact Ideal.mem_of_dvd _ (eval_cyclotomic_prime_pow_succ_dvd_frobenius hq i)
      (AlgFiltration.mem_adjoin_ideal ![1, α]
        ![(frobenius p D)^[i + 1] x, (cyclotomic (p ^ (i + 1)) D).eval q] 1)

variable (hab : ∀ n, (p : D) = (q - 1) ^ (p ^ (n + 1)).totient * a n +
  (cyclotomic (p ^ (n + 1)) D).eval q * b n)
include hab

/-- Up to a power of `p`, the element `Γ_n` has weight at least `p ^ (n - i)` for all `i ≤ n`, if
`p = (q - 1) ^ φ(p ^ (n + 1)) a_n + Φ_{p ^ (n + 1)}(q) b_n` for all `n`. -/
private theorem iteratedNumerator_mem_saturatedFiltration (hq : delta p q = 0) {α : ℕ}
    (hα : 2 ≤ α) {i n : ℕ} (hin : i ≤ n) : iteratedNumerator p q b x n ∈
      (saturatedFiltration p q α x i).ideal (p ^ (n - i)) := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by lia
    exact mem_saturatedFiltration_ideal_of_mem_adjoin
      (by simpa using AlgFiltration.mem_adjoin_ideal ![1, α] ![x, q - 1] 0)
  | succ n ih =>
    obtain _ | i := i
    · refine mem_saturatedFiltration_ideal_of_mem_adjoin
        (iteratedNumerator_mem hab hα ?_ ?_ (n + 1))
      · simpa using AlgFiltration.mem_adjoin_ideal ![1, α] ![x, q - 1] 1
      · simpa using AlgFiltration.mem_adjoin_ideal ![1, α] ![x, q - 1] 0
    rw [Nat.add_sub_add_right]
    have hφ := frobenius_mem_saturatedFiltration hq (ih (i := i) (by lia))
    obtain rfl | hi : i = n ∨ i + 1 ≤ n := by lia
    · rw [iteratedNumerator_succ]
      refine sub_mem hφ (Ideal.mul_mem_right _ _ (mem_saturatedFiltration_ideal_of_mem_adjoin ?_))
      exact AlgFiltration.antitone _ (by simpa using (by lia : 1 ≤ α))
        (AlgFiltration.mem_adjoin_ideal ![1, α] _ 1)
    · have hpow : iteratedNumerator p q b x n ^ p ∈
          (saturatedFiltration p q α x (i + 1)).ideal (p ^ (n - i)) := by
        have h := SetLike.pow_mem_graded p (ih hi)
        rwa [smul_eq_mul, ← pow_succ', show n - (i + 1) + 1 = n - i by lia] at h
      have hδ : delta p (iteratedNumerator p q b x n) ∈
          (saturatedFiltration p q α x (i + 1)).ideal (p ^ (n - i)) := by
        rw [← natCast_mul_mem_saturatedFiltration_ideal_iff, ← frobenius_sub_pow]
        exact sub_mem hφ hpow
      rw [iteratedNumerator_succ]
      exact sub_mem hφ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hδ))

omit hab in
/-- If `[p]_q` divides `φ x`, then `Φ_{p ^ (i + 1)}(q)` divides `φ^{i + 1} x`. -/
private theorem eval_cyclotomic_prime_pow_dvd_iterate_frobenius (hq : delta p q = 0)
    (hx : x ∈ frobeniusPreimageIdeal p q) (i : ℕ) :
    (cyclotomic (p ^ (i + 1)) D).eval q ∣ (frobenius p D)^[i + 1] x := by
  induction i with
  | zero => simpa [eval_cyclotomic_prime_eq_qInteger] using hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (eval_cyclotomic_prime_pow_succ_dvd_frobenius hq (i + 1)).trans (map_dvd _ ih)

/-- Up to a power of `p`, every factor of the denominator divides `Γ_n ^ α`, if
`p = (q - 1) ^ φ(p ^ (n + 1)) a_n + Φ_{p ^ (n + 1)}(q) b_n` for all `n`. -/
private theorem exists_pow_dvd_natCast_pow_mul_iteratedNumerator_pow (hq : delta p q = 0) {α : ℕ}
    (hα : α ≠ 1) (hx : x ^ α ∈ frobeniusPreimageIdeal p q) {i n : ℕ} (hin : i < n) :
    ∃ k : ℕ, (cyclotomic (p ^ (i + 1)) D).eval q ^ p ^ (n - 1 - i) ∣
      p ^ k * iteratedNumerator p q b x n ^ α := by
  have hxi := eval_cyclotomic_prime_pow_dvd_iterate_frobenius hq hx i
  rw [iterate_map_pow] at hxi
  obtain rfl | hα' : α = 0 ∨ 2 ≤ α := by lia
  · -- Here `Φ_{p ^ (i + 1)}(q)` divides `x ^ 0 = 1`.
    exact ⟨0, ((isUnit_of_dvd_one (by simpa using hxi)).pow _).dvd⟩
  obtain ⟨k, hk⟩ := mem_saturatedFiltration_ideal.1 (SetLike.pow_mem_graded α
    (iteratedNumerator_mem_saturatedFiltration (x := x) hab hq hα' (Nat.succ_le_of_lt hin)))
  refine ⟨k, ?_⟩
  have h := AlgFiltration.adjoin_pair_ideal_mul_le
    (G := (Ideal.span {(cyclotomic (p ^ (i + 1)) D).eval q}).algFiltration)
    (by simpa [Ideal.mem_span_singleton] using hxi) (by simp) _ hk
  rwa [Ideal.algFiltration_ideal, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    show n - (i + 1) = n - 1 - i by lia] at h

/-- **Divisibility of `Γ_n ^ α`**: let `a_n` and `b_n` satisfy
`p = (q - 1) ^ φ(p ^ (n + 1)) a_n + Φ_{p ^ (n + 1)}(q) b_n`. Let `δ q = 0`, let `α ≠ 1`, and
suppose that `[p]_q` divides `φ (x ^ α)` and that `p` is a nonzerodivisor modulo
`∏_{i = 1}^n Φ_{p ^ i}(q) ^ (p ^ (n - i))`. Then this product divides `Γ_n ^ α`. -/
theorem iteratedDenominator_dvd_iteratedNumerator_pow (hq : delta p q = 0) {α : ℕ}
    (hα : α ≠ 1) (hx : x ^ α ∈ frobeniusPreimageIdeal p q) {n : ℕ}
    (hreg : IsSMulRegular (D ⧸ Ideal.span {iteratedDenominator p q n}) (p : D)) :
    iteratedDenominator p q n ∣ iteratedNumerator p q b x n ^ α := by
  let f := algebraMap D (Localization.Away (p : D))
  have hp : IsUnit (p : Localization.Away (p : D)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : D)) (p : D)
  -- The factors of the denominator become pairwise coprime after inverting `p`.
  have hdvd : f (iteratedDenominator p q n) ∣ f (iteratedNumerator p q b x n ^ α) := by
    rw [map_iteratedDenominator, iteratedDenominator_def]
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun i hi ↦ ?_
    · refine IsCoprime.pow ((isCoprime_cyclotomic_of_factorization_ne hp ?_).map (evalRingHom _))
      simpa [(Fact.out : p.Prime).factorization_pow] using hij
    · obtain ⟨k, hk⟩ := exists_pow_dvd_natCast_pow_mul_iteratedNumerator_pow (x := x) hab hq hα hx
        (mem_range.1 hi)
      have h := map_dvd f hk
      rw [map_mul, map_pow, map_pow, map_natCast, (hp.pow k).dvd_mul_left, ← eval_map_apply,
        map_cyclotomic] at h
      exact h
  have hmem : f (iteratedNumerator p q b x n ^ α) ∈
      (Ideal.span {iteratedDenominator p q n}).map f := by
    rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (p : D)) _ _ _).1 hmem
  exact Ideal.mem_span_singleton.1
    ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1 (hreg.pow k) _ hk)

end Saturated

end TauCeti.QCrys
