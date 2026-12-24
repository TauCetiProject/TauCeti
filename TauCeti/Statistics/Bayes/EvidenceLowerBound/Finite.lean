/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Kernel.Composition.TotalVariation

/-!
# The evidence lower bound on a finite latent space

Let `p'` be a finite measure on a finite discrete latent space `α` (the prior) and `P` a finite
kernel from `α` to an observation space `β` (the likelihood). For a measurable event `s` of
observations, the measure `p'.bind P` gives `s` the mass `∑ a, p' {a} * (P a) s`, the evidence of
`s`. For every probability measure `Q ≪ p'` on `α` (a recognition law) that charges only latent
values under which `s` has positive likelihood, the log-sum inequality gives the evidence lower
bound

    ∑ a, Q {a} * (log p' {a} + log (P a) s - log Q {a}) ≤ log (p'.bind P) s.

This is the finite-sum form of `MeasureTheory.Measure.elbo_le_log`, stated with singleton masses
so that it needs no Radon–Nikodym derivatives.

## Main results

* `MeasureTheory.Measure.sum_mul_log_le_log_bind`: the evidence lower bound on a finite latent
  space.

## References

* Diederik P. Kingma and Max Welling, *Auto-encoding variational Bayes*, ICLR 2014;
  arXiv:1312.6114, §2.2 and eqs. (1)–(2), p. 3.
-/

public section

open ProbabilityTheory Real TauCeti

namespace MeasureTheory.Measure

variable {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β]

/-- **The evidence lower bound on a finite latent space.** For a finite measure `p'` on a finite
discrete space, a finite kernel `P`, a measurable event `s`, and a probability measure `Q ≪ p'`
charging only points `a` with `(P a) s ≠ 0`, the log-mass of `s` under `p'.bind P` is at least
`∑ a, Q {a} * (log p' {a} + log (P a) s - log Q {a})`. -/
theorem sum_mul_log_le_log_bind (p' : Measure α) [IsFiniteMeasure p'] (P : Kernel α β)
    [IsFiniteKernel P] (Q : Measure α) [IsProbabilityMeasure Q] (hQ : Q ≪ p') {s : Set β}
    (hs : MeasurableSet s) (hP : ∀ a, Q.real {a} ≠ 0 → (P a).real s ≠ 0) :
    ∑ a, Q.real {a} * (log (p'.real {a}) + log ((P a).real s) - log (Q.real {a})) ≤
      log ((p'.bind P).real s) := by
  have hQ0 (a : α) (h0 : p'.real {a} = 0) : Q.real {a} = 0 := by
    rw [measureReal_eq_zero_iff] at h0 ⊢
    exact hQ h0
  have hQb (a : α) (hb : p'.real {a} * (P a).real s = 0) : Q.real {a} = 0 := by
    by_contra hQa
    exact (mul_eq_zero.1 hb).elim (hQa ∘ hQ0 a) (hP a hQa)
  -- The log-sum inequality with the weights `p' {a} * (P a) s`, whose sum is the mass of `s`
  -- under `p'.bind P`, against `Q`, whose total mass is `1`.
  have hG := sum_mul_log_div_le_of_nonneg (s := Finset.univ)
    (a := fun a ↦ Q.real {a}) (b := fun a ↦ p'.real {a} * (P a).real s)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
    fun a _ ↦ hQb a
  simp only [sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul, one_div,
    log_inv] at hG
  rw [measureReal_comp_apply_eq_sum p' P hs]
  calc
    _ = -∑ a, Q.real {a} * log (Q.real {a} / (p'.real {a} * (P a).real s)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases eq_or_ne (p'.real {a} * (P a).real s) 0 with h0 | h0
      · simp [hQb a h0]
      · rw [mul_log_div _ h0, log_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
        ring
    _ ≤ _ := by linarith

end MeasureTheory.Measure
