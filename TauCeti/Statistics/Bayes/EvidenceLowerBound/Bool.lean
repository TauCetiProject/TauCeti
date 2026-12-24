/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# The importance-weighted bounds on a two-point latent space

On the latent space `Bool`, the importance-weighted bound `L_k`
(`MeasureTheory.Measure.iwElbo`) is a finite sum. Among `k` independent samples of the proposal
`q`, the number `j` of samples equal to `true` is binomial with parameters `k` and `q {true}`, and
the average of the `k` importance weights is `((k - j) w(false) + j w(true)) / k`. So

  `L_k = ∑_{j ≤ k} C(k, j) q{true}^j q{false}^(k - j) log (((k - j) w(false) + j w(true)) / k)`

(`MeasureTheory.Measure.iwElbo_bool_eq_sum_choose`). No hypothesis on the model `p` is needed: the
junk values `Real.log 0 = 0` and `0 / 0 = 0` enter on both sides alike, so the formula also
computes the bounds in the degenerate cases where `q ≪ p` or `log w` integrable fails. This gives
the exact values of the bounds in the small examples that show which hypotheses of the theorems on
`L_k` are needed.

## References

* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, eq. (8), p. 3.
-/

public section

open MeasureTheory Finset TauCeti

namespace MeasureTheory.Measure

/-- **The importance-weighted bounds on `Bool`.** For a probability measure `q` on `Bool` and any
measure `p`, the importance-weighted bound `L_k` is the expectation, over the binomial number `j`
of the first `k` samples equal to `true`, of the logarithm of the average weight
`((k - j) w(false) + j w(true)) / k`, with `w = TauCeti.isWeight p q`. -/
theorem iwElbo_bool_eq_sum_choose (p q : Measure Bool) [IsProbabilityMeasure q] (k : ℕ) :
    iwElbo p q k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q.real {true} ^ j *
      q.real {false} ^ (k - j) *
        Real.log (((k - j : ℕ) * isWeight p q false + j * isWeight p q true) / k) := by
  set w := isWeight p q
  -- The integrand only depends on the first `k` coordinates.
  have hk : iwElbo p q k = ∫ y, Real.log ((k : ℝ)⁻¹ * ∑ i, w (y i))
      ∂Measure.pi fun _ : range k ↦ q := by
    rw [iwElbo_def, ← integral_restrict_infinitePi (fun _ : ℕ ↦ q)
      (measurable_of_finite _).aestronglyMeasurable]
    congr 1 with ω
    rw [isEstimator_one, ← sum_coe_sort]
    rfl
  -- Group the configurations of the first `k` samples by the set of samples equal to `true`.
  let G : ℕ → ℝ := fun j ↦ q.real {true} ^ j * q.real {false} ^ (k - j) *
    Real.log (((k - j : ℕ) * w false + j * w true) / k)
  have hG (y : range k → Bool) : (Measure.pi fun _ : range k ↦ q).real {y} •
      Real.log ((k : ℝ)⁻¹ * ∑ i, w (y i)) = G #{i | y i = true} := by
    have hc : #{i | y i = false} = k - #{i | y i = true} := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (range k)))
        fun i ↦ y i = true
      simp only [Bool.not_eq_true, card_univ, Fintype.card_coe, card_range] at h
      omega
    have hq (i : range k) : (q {y i}).toReal =
        if y i = true then q.real {true} else q.real {false} := by
      cases y i <;> rfl
    have hw (i : range k) : w (y i) = if y i = true then w true else w false := by
      cases y i <;> rfl
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
    simp only [hq, hw, prod_ite, sum_ite, prod_const, sum_const, nsmul_eq_mul, Bool.not_eq_true,
      hc, G]
    rw [div_eq_inv_mul, add_comm (_ * w false)]
  have hpow : ∑ y : range k → Bool, G #{i | y i = true} =
      ∑ t ∈ (univ : Finset (range k)).powerset, G #t :=
    sum_nbij' (fun y ↦ univ.filter fun i ↦ y i = true) (fun t i ↦ decide (i ∈ t)) (by simp)
      (by simp) (fun y _ ↦ by ext i; simp) (fun t _ ↦ by ext i; simp) (fun y _ ↦ rfl)
  rw [hk, integral_fintype Integrable.of_finite, Finset.sum_congr rfl fun y _ ↦ hG y, hpow,
    sum_powerset_apply_card, card_univ, Fintype.card_coe, card_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [G, nsmul_eq_mul, mul_assoc]

end MeasureTheory.Measure
