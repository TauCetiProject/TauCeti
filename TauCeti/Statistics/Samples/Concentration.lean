/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Statistics.Samples.EmpiricalMean
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Statistics.PACBayes.Hoeffding

/-!
# Hoeffding's inequality for empirical means

For a function `g : Z → ℝ` with values in `[0, 1]` and an i.i.d. sample of size `n` from a
probability law `P`, the empirical mean of `g` deviates from its mean by at least `ε ≥ 0` with
probability at most `2 exp (-2 n ε²)`. A union bound extends this to finitely many such functions
at once, with the bound multiplied by their number.

## Main results

* `TauCeti.measureReal_abs_empiricalMean_sub_integral_ge_le`: Hoeffding's inequality for the
  empirical mean of a function with values in `[0, 1]`.
* `TauCeti.measureReal_exists_abs_empiricalMean_sub_integral_ge_le`: its uniform version over a
  finite family of such functions.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
  Statist. Assoc. 58 (1963).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti

variable {Z ι : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {n : ℕ}

/-- **Hoeffding's inequality for an empirical mean.** For a function `g` with values in `[0, 1]`
and an i.i.d. sample of size `n` from a probability law `P`, the empirical mean of `g` deviates
from its mean by at least `ε ≥ 0` with probability at most `2 exp (-2 n ε²)`. -/
theorem measureReal_abs_empiricalMean_sub_integral_ge_le {g : Z → ℝ} (hgm : AEMeasurable g P)
    (hg : ∀ᵐ w ∂P, g w ∈ Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ε ≤ |empiricalMean g z - ∫ w, g w ∂P|} ≤
      2 * Real.exp (-(2 * n * ε ^ 2)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using measureReal_le_one.trans one_le_two
  -- the deviation is sub-Gaussian with variance proxy `1 / (4n)`
  have hsub : HasSubgaussianMGF (fun z ↦ empiricalMean g z - ∫ w, g w ∂P) (4 * n : ℝ≥0)⁻¹
      (Measure.pi fun _ : Fin n ↦ P) :=
    (PACBayes.hasSubgaussianMGF_empiricalRisk_sub_risk (ℓ := fun (_ : Unit) ↦ g) (θ := ()) hn hgm
      hg).congr (ae_of_all _ fun z ↦ by
        simp [PACBayes.empiricalRisk_def, PACBayes.risk_def, empiricalMean_def])
  refine (hsub.measureReal_abs_ge_le hε).trans_eq ?_
  congr 2
  push_cast
  field_simp
  ring

/-- **Hoeffding's inequality for a finite family.** For finitely many functions `g j` with values
in `[0, 1]` and an i.i.d. sample of size `n` from a probability law `P`, the probability that some
empirical mean deviates from its mean by at least `ε ≥ 0` is at most `2 N exp (-2 n ε²)`, where `N`
is the number of functions. -/
theorem measureReal_exists_abs_empiricalMean_sub_integral_ge_le [Fintype ι] {g : ι → Z → ℝ}
    (hgm : ∀ j, AEMeasurable (g j) P) (hg : ∀ j, ∀ᵐ w ∂P, g j w ∈ Icc 0 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z | ∃ j, ε ≤ |empiricalMean (g j) z - ∫ w, g j w ∂P|} ≤
      2 * Fintype.card ι * Real.exp (-(2 * n * ε ^ 2)) := by
  rw [ofPred_exists]
  calc _ ≤ ∑ j, (Measure.pi fun _ : Fin n ↦ P).real
          {z | ε ≤ |empiricalMean (g j) z - ∫ w, g j w ∂P|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : ι, 2 * Real.exp (-(2 * n * ε ^ 2)) := Finset.sum_le_sum fun j _ ↦
        measureReal_abs_empiricalMean_sub_integral_ge_le (hgm j) (hg j) hε
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end TauCeti
