/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.QCalculus.Series

/-!
# Formal shifted `q`-Pochhammer power series

`TauCeti.shiftedQPochhammerSeries N c x` is defined by reusing `TauCeti.integralQPochhammer R`:
for `0 < N`, we map the inner `q`-variable along `PowerSeries.expand N` (sending `q ↦ X ^ N`)
and evaluate the outer variable at `C x * X ^ c` when `0 < c`, splitting off `1 - C x` at `c = 0`
via `(1 - C x) * shiftedQPochhammerSeries N N x` (for `N = 0`, it is the finite degree-indexed
truncation `∏_{n ≤ m} (1 - x X^c)`).

When `0 < N` (for every `c : ℕ`, including `c = 0`), coefficient stabilization of
`integralQPochhammer` (`coeff_coeff_integralQPochhammer_eq_of_lt`) identifies the `m`-th
coefficient of `shiftedQPochhammerSeries N c x` with that of any partial product
`∏ n ∈ Finset.range K, (1 - C x * X ^ (N * n + c))` for `K ≥ m + 1`
(`coeff_shiftedQPochhammerSeries_eq_coeff_prod_range`), so the partial products converge in the
coefficientwise topology (`hasProd_shiftedQPochhammerSeries`) and
`shiftedQPochhammerSeries N c x` satisfies `shiftedQPochhammerSeries_eq_one_sub_mul` and
`shiftedQPochhammerSeries_eq_prod_range_mul`.
-/

public noncomputable section

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem hasEval_C_mul_X_pow {R : Type*} [CommRing R] [UniformSpace R]
    [DiscreteUniformity R] (x : R) {c : ℕ} (hc : c ≠ 0) :
    letI := PowerSeries.WithPiTopology.instTopologicalSpace (R := R)
    PowerSeries.HasEval (PowerSeries.C x * PowerSeries.X ^ c) := by
  open scoped PowerSeries.WithPiTopology in
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  rw [pow_succ, ← mul_assoc]
  exact PowerSeries.HasEval.mul_left _ PowerSeries.HasEval.X

private noncomputable def shiftedQPochhammerPos {R : Type*} [CommRing R] {N : ℕ} (hN : N ≠ 0)
    {c : ℕ} (hc : c ≠ 0) (x : R) : PowerSeries R :=
  letI : UniformSpace R := ⊥
  haveI : DiscreteUniformity R := ⟨rfl⟩
  open scoped PowerSeries.WithPiTopology in
  PowerSeries.aeval (hasEval_C_mul_X_pow x hc)
    ((integralQPochhammer R).map (PowerSeries.expand N hN).toRingHom)

/-- The formal shifted `q`-Pochhammer power series over a commutative ring `R`. For `0 < N`, it is
obtained from `integralQPochhammer R` by expanding the inner variable via `PowerSeries.expand N`
and evaluating the outer variable at `C x * X ^ c` when `0 < c` (splitting off `1 - C x` at
`c = 0`); for `N = 0`, it is the degree-indexed truncation `∏_{n ≤ m} (1 - x X^c)`. -/
def shiftedQPochhammerSeries (N c : ℕ) (x : R) : PowerSeries R :=
  if hN : N = 0 then
    PowerSeries.mk fun m ↦ PowerSeries.coeff m ((1 - PowerSeries.C x * PowerSeries.X ^ c) ^ (m + 1))
  else if hc : c = 0 then
    (1 - PowerSeries.C x) * shiftedQPochhammerPos hN hN x
  else
    shiftedQPochhammerPos hN hc x

private theorem coeff_shiftedQPochhammerPos_eq_coeff_prod_range {N : ℕ} (hN : N ≠ 0) {c : ℕ}
    (hc : c ≠ 0) (x : R) {m K : ℕ} (hmK : m + 1 ≤ K) :
    (shiftedQPochhammerPos hN hc x).coeff m = PowerSeries.coeff m
      (∏ n ∈ Finset.range K, (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))) := by
  let : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  open scoped PowerSeries.WithPiTopology in
  let a : PowerSeries R := PowerSeries.C x * PowerSeries.X ^ c
  let ha := hasEval_C_mul_X_pow x hc
  let φ : PowerSeries R →+* PowerSeries R := (PowerSeries.expand N hN).toRingHom
  let P : Polynomial (PowerSeries R) :=
    qPochhammer Polynomial.X (Polynomial.C (PowerSeries.X ^ N)) K
  have hsum := (PowerSeries.hasSum_aeval ha ((integralQPochhammer R).map φ)).map
    (PowerSeries.coeff (R := R) m) (PowerSeries.WithPiTopology.continuous_coeff R m)
  have htail : ∀ d ∉ Finset.range (m + 1),
      PowerSeries.coeff m (PowerSeries.coeff d ((integralQPochhammer R).map φ) • a ^ d) = 0 := by
    intro d hd
    have hdm : m + 1 ≤ d := by simpa [Finset.mem_range, not_lt] using hd
    have hmc : m < c * d := by nlinarith [Nat.pos_of_ne_zero hc]
    rw [smul_eq_mul, mul_pow, ← pow_mul, ← map_pow PowerSeries.C x d, mul_left_comm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    simp [Nat.not_le.mpr hmc]
  have hF : (shiftedQPochhammerPos hN hc x).coeff m =
      ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff m
        (PowerSeries.coeff d ((integralQPochhammer R).map φ) * a ^ d) := by
    simpa [shiftedQPochhammerPos, φ, a, smul_eq_mul] using
      hsum.unique (hasSum_sum_of_ne_finset_zero htail)
  have hP_eval : P.eval a =
      ∏ n ∈ Finset.range K, (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c)) := by
    rw [Polynomial.eval_qPochhammer, Polynomial.eval_X, Polynomial.eval_C, qPochhammer_def]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [← pow_mul, mul_assoc, ← pow_add, add_comm c (N * n)]
  have hP_map : P = (qPochhammer (Polynomial.X : Polynomial (PowerSeries R))
      (Polynomial.C (PowerSeries.X : PowerSeries R)) K).map φ := by
    rw [← Polynomial.coe_mapRingHom, map_qPochhammer]
    simp [P, φ, PowerSeries.expand_X]
  have hP_sum : PowerSeries.coeff m (P.eval a) =
      ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff m (P.coeff d * a ^ d) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)),
      map_sum]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _))
      fun d _ hd ↦ ?_).symm
    have hdm : m + 1 ≤ d := by simpa [Finset.mem_range, not_lt] using hd
    have hmc : m < c * d := by nlinarith [Nat.pos_of_ne_zero hc]
    dsimp only [a]
    rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C x d, mul_left_comm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    simp [Nat.not_le.mpr hmc]
  rw [hF, ← hP_eval, hP_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 ≤ m := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
  congr 1
  rw [hP_map, Polynomial.coeff_map, PowerSeries.coeff_map]
  dsimp [φ]
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  split_ifs with hd
  · exact coeff_coeff_integralQPochhammer_eq_of_lt (p.1 / N) d
      ((Nat.div_le_self p.1 N).trans_lt (hp1.trans_lt hmK))
  · rfl

/-- For `0 < N`, the `m`-th coefficient of `shiftedQPochhammerSeries N c x` agrees with that of
the partial product of any length `K ≥ m + 1`. -/
theorem coeff_shiftedQPochhammerSeries_eq_coeff_prod_range {N : ℕ} (hN : 0 < N) (c : ℕ) (x : R)
    {m K : ℕ} (hmK : m + 1 ≤ K) :
    (shiftedQPochhammerSeries N c x).coeff m = PowerSeries.coeff m
      (∏ n ∈ Finset.range K, (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))) := by
  have hN0 : N ≠ 0 := hN.ne'
  by_cases hc : c = 0
  · subst hc
    simp only [shiftedQPochhammerSeries, hN0, ↓reduceDIte]
    have hsub : (1 - PowerSeries.C x) *
        ∏ n ∈ Finset.range K, (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + N)) =
        ∏ n ∈ Finset.range (K + 1), (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + 0)) := by
      rw [Finset.prod_range_succ', mul_comm (1 - PowerSeries.C x)]
      simp only [mul_zero, add_zero, pow_zero, mul_one, mul_add]
    have hcoeff_prod : PowerSeries.coeff m
        ((1 - PowerSeries.C x) * shiftedQPochhammerPos hN0 hN0 x) =
        PowerSeries.coeff m ((1 - PowerSeries.C x) *
          ∏ n ∈ Finset.range K, (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + N))) := by
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul]
      rw [coeff_shiftedQPochhammerPos_eq_coeff_prod_range hN0 hN0 x hmK]
    rw [hcoeff_prod, hsub]
    refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_subset_range.mpr (Nat.le_succ K)) fun n hn ↦ ?_
    have hnK : n = K := by
      rcases Finset.mem_sdiff.mp hn with ⟨h1, h2⟩
      simp only [Finset.mem_range, not_lt] at h1 h2
      omega
    rcases hnK with rfl
    have hmNK : m + 1 ≤ N * n + 0 := by nlinarith
    simpa using dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X hmNK) (-PowerSeries.C x)
  · simp only [shiftedQPochhammerSeries, hN0, hc, ↓reduceDIte]
    exact coeff_shiftedQPochhammerPos_eq_coeff_prod_range hN0 hc x hmK

/-- The `m`-th coefficient of `shiftedQPochhammerSeries N c x` is that of the partial product over
`n < m + 1`. -/
theorem coeff_shiftedQPochhammerSeries (N c : ℕ) (x : R) (m : ℕ) :
    (shiftedQPochhammerSeries N c x).coeff m = PowerSeries.coeff m
      (∏ n ∈ Finset.range (m + 1), (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [shiftedQPochhammerSeries]
  · exact coeff_shiftedQPochhammerSeries_eq_coeff_prod_range (Nat.pos_of_ne_zero hN) c x le_rfl

/-- For `0 < c`, the constant coefficient of `shiftedQPochhammerSeries N c x` is `1`. -/
@[simp]
theorem constantCoeff_shiftedQPochhammerSeries_of_pos_shift {N c : ℕ} (hc : 0 < c) (x : R) :
    PowerSeries.constantCoeff (shiftedQPochhammerSeries N c x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_shiftedQPochhammerSeries]
  simp [hc.ne']

/-- At `c = 0`, the constant coefficient of `shiftedQPochhammerSeries N 0 x` is `1 - x`. -/
@[simp]
theorem constantCoeff_shiftedQPochhammerSeries_zero_shift (N : ℕ) (x : R) :
    PowerSeries.constantCoeff (shiftedQPochhammerSeries N 0 x) = 1 - x := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_shiftedQPochhammerSeries]
  simp

/-- Mapping coefficients along a ring homomorphism commutes with `shiftedQPochhammerSeries`. -/
@[simp]
theorem map_shiftedQPochhammerSeries (f : R →+* S) (N c : ℕ) (x : R) :
    (shiftedQPochhammerSeries N c x).map f = shiftedQPochhammerSeries N c (f x) := by
  ext m
  rw [PowerSeries.coeff_map, coeff_shiftedQPochhammerSeries, coeff_shiftedQPochhammerSeries,
    ← PowerSeries.coeff_map]
  simp

/-- At `x = 0`, `shiftedQPochhammerSeries N c 0 = 1`. -/
@[simp]
theorem shiftedQPochhammerSeries_zero (N c : ℕ) :
    shiftedQPochhammerSeries N c (0 : R) = 1 := by
  ext m
  simp [coeff_shiftedQPochhammerSeries]

private theorem X_pow_dvd_one_sub_C_mul_X_pow_sub_one {N : ℕ} (hN : 0 < N) (c : ℕ) (x : R)
    {m n : ℕ} (hn : m + 1 ≤ n) :
    PowerSeries.X ^ (m + 1) ∣ (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c)) - 1 := by
  have hm : m + 1 ≤ N * n + c := by
    have := Nat.mul_le_mul hN hn
    omega
  simpa using dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X hm) (-PowerSeries.C x)

open scoped PowerSeries.WithPiTopology in
/-- For `0 < N` and any topology on `R`, `shiftedQPochhammerSeries N c x` is the infinite product
`∏_{n ≥ 0} (1 - C x * X ^ (N * n + c))` in the coefficientwise topology. -/
theorem hasProd_shiftedQPochhammerSeries [TopologicalSpace R] {N : ℕ} (hN : 0 < N)
    (c : ℕ) (x : R) :
    HasProd (fun n : ℕ ↦ 1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))
      (shiftedQPochhammerSeries N c x) := by
  have h : shiftedQPochhammerSeries N c x = PowerSeries.mk fun m ↦ PowerSeries.coeff m
      (∏ n ∈ Finset.range (m + 1), (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))) := by
    ext m
    rw [coeff_shiftedQPochhammerSeries, PowerSeries.coeff_mk]
  rw [h]
  exact PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun m ↦ Finset.range (m + 1))
    fun _ _ hn ↦ X_pow_dvd_one_sub_C_mul_X_pow_sub_one hN c x
      (by simpa [Finset.mem_range, not_lt] using hn)

/-- Splitting off the first `k` factors of `shiftedQPochhammerSeries N c x` for `0 < N`. -/
theorem shiftedQPochhammerSeries_eq_prod_range_mul {N : ℕ} (hN : 0 < N) (c k : ℕ) (x : R) :
    shiftedQPochhammerSeries N c x =
      (∏ n ∈ Finset.range k, (1 - PowerSeries.C x * PowerSeries.X ^ (N * n + c))) *
        shiftedQPochhammerSeries N (N * k + c) x := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  open scoped PowerSeries.WithPiTopology in
  have hshift : HasProd (fun n : ℕ ↦ 1 - PowerSeries.C x * PowerSeries.X ^ (N * (n + k) + c))
      (shiftedQPochhammerSeries N (N * k + c) x) := by
    convert hasProd_shiftedQPochhammerSeries hN (N * k + c) x using 2 with n
    ring_nf
  exact (hasProd_shiftedQPochhammerSeries hN c x).unique hshift.prod_range_mul

/-- **Shift recurrence for `shiftedQPochhammerSeries`.** For `0 < N`, splitting off the `n = 0`
factor gives
`shiftedQPochhammerSeries N c x = (1 - C x * X ^ c) * shiftedQPochhammerSeries N (N + c) x`. -/
theorem shiftedQPochhammerSeries_eq_one_sub_mul {N : ℕ} (hN : 0 < N) (c : ℕ) (x : R) :
    shiftedQPochhammerSeries N c x =
      (1 - PowerSeries.C x * PowerSeries.X ^ c) * shiftedQPochhammerSeries N (N + c) x := by
  simpa using shiftedQPochhammerSeries_eq_prod_range_mul hN c 1 x

end TauCeti
