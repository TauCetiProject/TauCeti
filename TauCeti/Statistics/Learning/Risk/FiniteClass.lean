/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Statistics.Learning.Risk.Basic
import TauCeti.Statistics.Samples.Concentration

/-!
# Finite classes and hold-out selection

For a finite family of functions `g j : Z → ℝ` with values in `[0, 1]` and an i.i.d. sample of
size `n` from a probability law `P`, Hoeffding's inequality and a union bound control all the
deviations of the empirical means from the means at once: some `|empiricalMean (g j) z - P g j|`
reaches `ε` with probability at most `2 N exp (-2 n ε²)`, where `N` is the number of functions.
For the `0`–`1` losses of `N` measurable classifiers this is the uniform deviation bound for a
finite class of classifiers. The bounds for functions are
`TauCeti.measureReal_abs_empiricalMean_sub_integral_ge_le` and
`TauCeti.measureReal_exists_abs_empiricalMean_sub_integral_ge_le` in
`TauCeti.Statistics.Samples.Concentration`.

On the event that every deviation is below `t`, the member of smallest empirical mean has mean at
most `min_j P g j + 2 t`. Choosing `t` so that the union bound equals `δ` gives hold-out selection:
among `N` candidates fixed before a hold-out sample of size `l ≥ 1` is drawn, the one of smallest
hold-out error has error within `√(2 log (2N / δ) / l)` of the best candidate, with probability at
least `1 - δ`. In practice the candidates are computed from an independent training sample, and
the statement applies conditionally on it.

## Main results

* `TauCeti.measureReal_exists_integral_add_sqrt_lt_integral_le`: selection of the member of
  smallest empirical mean.
* `TauCeti.measureReal_exists_abs_empiricalError_sub_classificationError_ge_le`,
  `TauCeti.measureReal_exists_classificationError_add_sqrt_lt_classificationError_le`: the same
  two statements for the errors of finitely many measurable classifiers.

## References

* L. Devroye, L. Györfi, G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer,
  1996: Thm. 8.3 (p. 127) for the finite-class bound, and Chapter 22 for hold-out selection.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
  Statist. Assoc. 58 (1963).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

section Functions

variable {Z ι : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]

/-- **Selection by smallest empirical mean.** Let `g j`, for `j` in a finite type of cardinality
`N`, be functions with values in `[0, 1]`, and let `sel z` pick a member of smallest empirical mean
on each sample `z` of size `l ≥ 1`. For an i.i.d. sample from a probability law `P` and `δ > 0`,
with probability at least `1 - δ` the selected member has mean at most
`P g j + √(2 log (2N / δ) / l)` for every `j`. The selection rule need not be measurable: the
probability is an outer probability. -/
theorem measureReal_exists_integral_add_sqrt_lt_integral_le [Fintype ι] {l : ℕ} (hl : 0 < l)
    {g : ι → Z → ℝ} (hgm : ∀ j, AEMeasurable (g j) P) (hg : ∀ j, ∀ᵐ w ∂P, g j w ∈ Icc 0 1)
    (sel : (Fin l → Z) → ι) (hsel : ∀ z j, empiricalMean (g (sel z)) z ≤ empiricalMean (g j) z)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin l ↦ P).real {z | ∃ j,
      ∫ w, g j w ∂P + √(2 * Real.log (2 * Fintype.card ι / δ) / l) < ∫ w, g (sel z) w ∂P} ≤ δ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using hδ.le
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.2 Fintype.card_pos
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  -- the deviation level `t` at which the union bound equals `δ`
  set a := Real.log (2 * N / δ)
  have ha : 0 < a := Real.log_pos <| by
    rw [lt_div_iff₀ hδ]
    linarith
  set t := √(a / (2 * l))
  have ht2 : t ^ 2 = a / (2 * l) := Real.sq_sqrt (by positivity)
  have hthr : √(2 * a / l) = 2 * t := by
    rw [show 2 * a / l = 2 ^ 2 * (a / (2 * l)) by field_simp [hl'], Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  -- outside the event that some deviation reaches `t`, the ERM inequality bounds the excess
  have hsub : {z : Fin l → Z | ∃ j, ∫ w, g j w ∂P + √(2 * a / l) < ∫ w, g (sel z) w ∂P} ⊆
      {z | ∃ j, t ≤ |empiricalMean (g j) z - ∫ w, g j w ∂P|} := by
    rintro z ⟨j, hj⟩
    simp only [mem_ofPred_eq]
    by_contra! hdev
    have := le_add_two_mul_add_of_isApproxMin (fun k ↦ ∫ w, g k w ∂P)
      (fun k ↦ empiricalMean (g k) z) (sel z) t 0 (fun k ↦ by simpa using hsel z k)
      (fun k ↦ (hdev k).le) j
    rw [hthr] at hj
    linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ 2 * N * Real.exp (-(2 * l * t ^ 2)) :=
      measureReal_exists_abs_empiricalMean_sub_integral_ge_le hgm hg (Real.sqrt_nonneg _)
    _ = δ := by
      rw [ht2, show 2 * (l : ℝ) * (a / (2 * l)) = a by field_simp [hl'], Real.exp_neg,
        Real.exp_log (by positivity)]
      field_simp

end Functions

section Classifiers

variable {X ι : Type*} [MeasurableSpace X] (P : Measure (X × Bool)) [IsProbabilityMeasure P]
  {n : ℕ}

/-- **Finite classes of classifiers** (Devroye–Györfi–Lugosi, Thm. 8.3). For finitely many
measurable classifiers `φ j` and an i.i.d. sample of size `n` from a probability law `P` on
`X × Bool`, the probability that the empirical error of some `φ j` deviates from its
misclassification probability by at least `ε ≥ 0` is at most `2 N exp (-2 n ε²)`, where `N` is the
number of classifiers. -/
theorem measureReal_exists_abs_empiricalError_sub_classificationError_ge_le [Fintype ι]
    {φ : ι → X → Bool} (hφ : ∀ j, Measurable (φ j)) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {z | ∃ j, ε ≤ |empiricalError (φ j) z - classificationError P (φ j)|} ≤
      2 * Fintype.card ι * Real.exp (-(2 * n * ε ^ 2)) := by
  have herr j := classificationError_eq_integral P (hφ j)
  simpa only [empiricalError_eq_empiricalMean, herr] using
    measureReal_exists_abs_empiricalMean_sub_integral_ge_le (P := P)
      (fun j ↦ (measurable_zeroOneLoss (hφ j)).aemeasurable)
      (fun j ↦ ae_of_all _ (zeroOneLoss_mem_Icc (φ j))) hε

/-- **Hold-out selection.** Let `φ j`, for `j` in a finite type of cardinality `N`, be measurable
classifiers fixed in advance, and let `sel z` pick one of smallest empirical error on each
hold-out sample `z` of size `l ≥ 1`. For an i.i.d. hold-out sample from a probability law `P` on
`X × Bool` and `δ > 0`, with probability at least `1 - δ` the selected classifier has
misclassification probability at most `classificationError P (φ j) + √(2 log (2N / δ) / l)` for
every `j`. The selection rule need not be measurable: the probability is an outer probability. -/
theorem measureReal_exists_classificationError_add_sqrt_lt_classificationError_le [Fintype ι]
    {l : ℕ} (hl : 0 < l) {φ : ι → X → Bool} (hφ : ∀ j, Measurable (φ j))
    (sel : (Fin l → X × Bool) → ι)
    (hsel : ∀ z j, empiricalError (φ (sel z)) z ≤ empiricalError (φ j) z) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin l ↦ P).real {z | ∃ j,
      classificationError P (φ j) + √(2 * Real.log (2 * Fintype.card ι / δ) / l) <
        classificationError P (φ (sel z))} ≤ δ := by
  simp only [empiricalError_eq_empiricalMean] at hsel
  have herr j := classificationError_eq_integral P (hφ j)
  simpa only [herr] using
    measureReal_exists_integral_add_sqrt_lt_integral_le (P := P) hl
      (fun j ↦ (measurable_zeroOneLoss (hφ j)).aemeasurable)
      (fun j ↦ ae_of_all _ (zeroOneLoss_mem_Icc (φ j))) sel hsel hδ

end Classifiers

end TauCeti
