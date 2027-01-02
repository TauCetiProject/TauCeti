/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Minimax.Fano
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pi

/-!
# Mutual information and metric entropy

Let `P i`, for `i < M`, be probability measures such that each of them has Kullback–Leibler
divergence at most `D` from one of `K` probability measures `Q k`. Then the mutual information
between an index uniform on `Fin M` and an observation with conditional law `P i` given the index
`i` is at most `log K + D`. Indeed it is at most the average divergence of the laws `P i` from the
uniform mixture of the `Q k`. This mixture is at least `K⁻¹ • Q k` for every `k`, so that replacing
the reference `Q k` by the mixture costs at most `log K`.

For `n` independent observations the divergences are multiplied by `n`, but `log K` is not. So, if
the laws of one observation have divergence at most `ε²` from one of the `Q k`, the mutual
information is at most `log K + n ε²`. This is the bound of Yang and Barron: for the least possible
`K`, the term `log K` is a metric entropy of the set of laws at scale `ε`. Fano's inequality
(`TauCeti.fano`) turns it into a lower bound for the error of tests among the `M` laws, in terms of
`M`, `K`, `n` and `ε`.

## Main statements

* `TauCeti.mutualInfoUniform_le_of_klCovering`: the bound `log K + D` for one observation.
* `TauCeti.mutualInfoUniform_pi_le_of_klCovering`: the bound `log K + n ε²` for `n` independent
  observations.

## References

* Y. Yang, A. Barron, *Information-theoretic determination of minimax rates of convergence*,
  Ann. Statist. 27 (1999), 1564–1599.
* J. C. Duchi, *Lecture Notes on Statistics and Information Theory*, December 6, 2023,
  Proposition 8.7.1, p. 206, and Corollary 8.7.2, p. 207.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace TauCeti

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- **Mutual information and coverings in relative entropy.** If each of the probability measures
`P i` has divergence at most `D` from one of `K` probability measures `Q k`, then the mutual
information of the laws `P i` is at most `log K + D`. -/
theorem mutualInfoUniform_le_of_klCovering {M K : ℕ} (P : Fin M → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] (Q : Fin K → Measure X) [∀ k, IsProbabilityMeasure (Q k)]
    {D : ℝ≥0∞} (hcov : ∀ i, ∃ k, klDiv (P i) (Q k) ≤ D) :
    mutualInfoUniform P ≤ ENNReal.ofReal (Real.log K) + D := by
  have hP (i : Fin M) :
      klDiv (P i) (uniformMixture Q) ≤ ENNReal.ofReal (Real.log K) + D := by
    obtain ⟨k, hk⟩ := hcov i
    have : NeZero K := ⟨(Fin.pos k).ne'⟩
    have h := klDiv_le_klDiv_add_ofReal_log_mul_of_le_smul (μ := P i)
      (le_smul_uniformMixture Q k) (by simp)
    rw [measure_univ, mul_one, NNReal.coe_natCast, add_comm] at h
    exact h.trans (by gcongr)
  refine (mutualInfoUniform_le P (uniformMixture Q)).trans ?_
  calc (M : ℝ≥0∞)⁻¹ * ∑ i, klDiv (P i) (uniformMixture Q)
    _ ≤ (M : ℝ≥0∞)⁻¹ * ∑ _i : Fin M, (ENNReal.ofReal (Real.log K) + D) := by
      gcongr with i
      exact hP i
    _ ≤ ENNReal.ofReal (Real.log K) + D := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

/-- **The Yang–Barron bound.** Let `P` be a Markov kernel, and let `Pn θ` be the law of `n`
independent observations with law `P θ`. If each of the laws `P (θ i)`, for `i < M`, has divergence
at most `ε²` from one of `K` probability measures `Q k`, then the mutual information of the laws
`Pn (θ i)` is at most `log K + n ε²`. Only the `M` chosen laws are covered, and not all the laws
`P θ`. -/
theorem mutualInfoUniform_pi_le_of_klCovering (P : Kernel Θ X) [IsMarkovKernel P] {n : ℕ}
    (Pn : Kernel Θ (Fin n → X)) (hPn : ∀ θ, Pn θ = Measure.pi fun _ ↦ P θ) {M K : ℕ}
    (θ : Fin M → Θ) (Q : Fin K → Measure X) [∀ k, IsProbabilityMeasure (Q k)] {ε : ℝ}
    (hcov : ∀ i, ∃ k, klDiv (P (θ i)) (Q k) ≤ ENNReal.ofReal (ε ^ 2)) :
    mutualInfoUniform (fun i ↦ Pn (θ i)) ≤ ENNReal.ofReal (Real.log K + n * ε ^ 2) := by
  simp only [hPn]
  rw [ENNReal.ofReal_add (Real.log_natCast_nonneg K) (by positivity),
    ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]
  refine mutualInfoUniform_le_of_klCovering _ (fun k ↦ Measure.pi fun _ ↦ Q k) fun i ↦ ?_
  obtain ⟨k, hk⟩ := hcov i
  exact ⟨k, (Measure.klDiv_pi_const _ _).trans_le (by gcongr)⟩

end TauCeti
