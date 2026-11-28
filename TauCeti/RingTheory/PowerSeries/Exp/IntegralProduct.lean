/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Exp.Subst
public import TauCeti.RingTheory.MvPowerSeries.NormCoeff

/-!
# Products of power series with integral prefactors

`MvPowerSeries.rescale_mul_prod_pow_factorization` combines factorizations into
integral prefactors and exponentials at a common rescaling. It uses the multiplicative
coefficient bounds for ultrametric rings and the finite-sum formula for the formal exponential.
-/

public section

namespace MvPowerSeries

/-- Multiplying scaled factorizations with integral prefactors, with multiplicities `m`, gives
an integral prefactor and the weighted sum of the exponents. A further series `H` with
integral rescaling can be included in the prefactor. -/
theorem rescale_mul_prod_pow_factorization {K σ ι : Type*} [SeminormedCommRing K]
    [Algebra ℚ K] [IsUltrametricDist K] {s : Finset ι} {m : ι → ℕ} (a : σ → K) (b : K)
    {H : MvPowerSeries σ K} {F W G : ι → MvPowerSeries σ K}
    (hH : ∀ d, ‖coeff d (H.rescale a)‖ ≤ 1)
    (hW : ∀ i ∈ s, ∀ d, ‖coeff d (W i)‖ ≤ 1)
    (hG : ∀ i ∈ s, PowerSeries.HasSubst (G i))
    (hF : ∀ i ∈ s, (F i).rescale a = W i * (PowerSeries.exp K).subst (b • G i)) :
    (∀ d, ‖coeff d (H.rescale a * ∏ i ∈ s, W i ^ m i)‖ ≤ 1) ∧
      (H * ∏ i ∈ s, F i ^ m i).rescale a =
        (H.rescale a * ∏ i ∈ s, W i ^ m i) *
          (PowerSeries.exp K).subst (b • ∑ i ∈ s, m i • G i) := by
  have hmul {P Q : MvPowerSeries σ K} (hP : ∀ d, ‖coeff d P‖ ≤ 1)
      (hQ : ∀ d, ‖coeff d Q‖ ≤ 1) (n : ℕ) (d : σ →₀ ℕ) :
      ‖coeff d (P * Q ^ n)‖ ≤ 1 := by
    induction n generalizing d with
    | zero => simpa only [pow_zero, mul_one] using hP d
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      simpa only [mul_one] using norm_coeff_mul_le_mul ih hQ d
  have hprod : ∀ d, ‖coeff d (H.rescale a * ∏ i ∈ s, W i ^ m i)‖ ≤ 1 := by
    classical
    clear hG hF
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, mul_one] using hH
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, mul_left_comm (H.rescale a), mul_comm (W i ^ m i)]
      exact hmul (ih (fun j hj ↦ hW j (Finset.mem_insert_of_mem hj)))
        (hW i (Finset.mem_insert_self i s)) (m i)
  have hexp : (PowerSeries.exp K).subst (b • ∑ i ∈ s, m i • G i) =
      ∏ i ∈ s, ((PowerSeries.exp K).subst (b • G i)) ^ m i := by
    rw [Finset.smul_sum, PowerSeries.subst_exp_sum]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [smul_comm b (m i)]
      simpa only [Finset.sum_const, Finset.prod_const, Finset.card_range] using
        PowerSeries.subst_exp_sum (s := Finset.range (m i)) (fun _ _ ↦ (hG i hi).smul' b)
    · intro i hi
      have hn : PowerSeries.HasSubst (m i • G i) := by
        rw [nsmul_eq_mul]
        exact (hG i hi).mul_right
      exact hn.smul' b
  refine ⟨hprod, ?_⟩
  have hfactor :
      (∏ i ∈ s, rescale a (F i ^ m i)) =
        ∏ i ∈ s, W i ^ m i * ((PowerSeries.exp K).subst (b • G i)) ^ m i := by
    exact Finset.prod_congr rfl fun i hi ↦ by rw [map_pow, hF i hi, mul_pow]
  rw [map_mul, map_prod, hfactor]
  rw [Finset.prod_mul_distrib, hexp, mul_assoc]

end MvPowerSeries
