/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Statistics.Samples.EmpiricalMean
import TauCeti.MeasureTheory.Measure.Real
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
* `TauCeti.measureReal_exists_sqrt_lt_abs_empiricalMean_sub_integral_le`: the uniform bound
  at confidence level `δ`.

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
  refine ((Measure.pi fun _ : Fin n ↦ P).measureReal_iUnion_fintype_le_card_mul fun j ↦
    measureReal_abs_empiricalMean_sub_integral_ge_le (hgm j) (hg j) hε).trans_eq ?_
  ring

/-- **Uniform deviation at confidence level `δ`.** For a finite family of `[0, 1]`-valued
functions and a nonempty i.i.d. sample, all empirical means are within
`√(log (2 N / δ) / (2 n))` of their means outside an event of probability at most `δ`. -/
theorem measureReal_exists_sqrt_lt_abs_empiricalMean_sub_integral_le [Fintype ι] (hn : 0 < n)
    {g : ι → Z → ℝ} (hgm : ∀ j, AEMeasurable (g j) P) (hg : ∀ j, ∀ᵐ w ∂P, g j w ∈ Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ∃ j,
      √(Real.log (2 * Fintype.card ι / δ) / (2 * n)) < |empiricalMean (g j) z - ∫ w, g j w ∂P|} ≤
        δ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using hδ.le
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.2 Fintype.card_pos
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  -- the deviation level `t` at which the union bound equals `δ`
  set a := Real.log (2 * N / δ)
  have ha : 0 < a := Real.log_pos <| by
    rw [lt_div_iff₀ hδ]
    linarith
  set t := √(a / (2 * n))
  have ht2 : t ^ 2 = a / (2 * n) := Real.sq_sqrt (by positivity)
  have hsub : {z : Fin n → Z | ∃ j, t < |empiricalMean (g j) z - ∫ w, g j w ∂P|} ⊆
      {z | ∃ j, t ≤ |empiricalMean (g j) z - ∫ w, g j w ∂P|} := by
    rintro z ⟨j, hj⟩
    exact ⟨j, hj.le⟩
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ 2 * N * Real.exp (-(2 * n * t ^ 2)) :=
      measureReal_exists_abs_empiricalMean_sub_integral_ge_le hgm hg (Real.sqrt_nonneg _)
    _ = δ := by
      rw [ht2, show 2 * (n : ℝ) * (a / (2 * n)) = a by field_simp [hn'], Real.exp_neg,
        Real.exp_log (by positivity)]
      field_simp

end TauCeti
