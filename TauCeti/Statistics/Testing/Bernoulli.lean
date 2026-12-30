/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.Testing.BayesRisk
import TauCeti.Probability.Distributions.Bernoulli.BoolMeasure

/-!
# The Bayes risk of the test between two Bernoulli laws

For the Bernoulli laws with parameters `p` and `q` and the weights `(a, b)`, the Bayes risk is
`min (a * (1 - p)) (b * (1 - q)) + min (a * p) (b * q)`
(`TauCeti.bayesBinaryRisk_bernoulliMeasure`).
-/

public section

open MeasureTheory ProbabilityTheory unitInterval

open scoped ENNReal

namespace TauCeti

/-- The Bayes risk of the test between two Bernoulli laws. -/
theorem bayesBinaryRisk_bernoulliMeasure (p q : I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Measure.bayesBinaryRisk (bernoulliMeasure true false p) (bernoulliMeasure true false q)
      (boolMeasure (ENNReal.ofReal a) (ENNReal.ofReal b)) =
        ENNReal.ofReal (min (a * (1 - p)) (b * (1 - q)) + min (a * p) (b * q)) := by
  have h (c d : ℝ≥0∞) :
      boolMeasure c d = (boolMeasure 1 1).withDensity fun x ↦ if x then d else c := by simp
  have h_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 ≤ min (a * c) (b * d) :=
    le_min (mul_nonneg ha hc) (mul_nonneg hb hd)
  rw [Probability.bernoulliMeasure_true_false_eq_boolMeasure,
    Probability.bernoulliMeasure_true_false_eq_boolMeasure,
    h (.ofReal (1 - p)), h (.ofReal (1 - q)),
    Measure.bayesBinaryRisk_withDensity _ .of_discrete .of_discrete,
    ENNReal.ofReal_add (h_nonneg (one_sub_nonneg p) (one_sub_nonneg q))
      (h_nonneg (nonneg p) (nonneg q))]
  simp [ENNReal.ofReal_min, ENNReal.ofReal_mul, ha, hb]

end TauCeti
