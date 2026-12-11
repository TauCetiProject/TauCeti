/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.Basic
import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Covariate shift: the `HΔH` domain-adaptation bound and importance-weighted validation

A classifier trained on a source law `PS` of labelled pairs `(x, y)` is used under a target law
`PT`. The `HΔH`-divergence of a class `H` of classifiers,
`hDeltaHDivergence H PS PT = 2 sup_{h, h' ∈ H} |PS(h ≠ h') - PT(h ≠ h')|`, compares the feature
marginals of the two laws through the disagreement regions of pairs of classifiers in `H`. The
domain-adaptation bound of Ben-David et al. controls the target error of every `h ∈ H` by its
source error, half the divergence and the best joint error of the class:
`R_T(h) ≤ R_S(h) + d / 2 + inf_{g ∈ H} (R_S(g) + R_T(g))`. Error masses are outer masses, so no
measurability of the classifiers is needed.

Under covariate shift the target law is the source law reweighted by a density ratio `w(x)` of the
features (`MeasureTheory.Measure.integral_compProd_eq_integral_rnDeriv_mul`). For a bounded ratio
`0 ≤ w ≤ B` with `E_S w = 1` and a loss with values in `[0, 1]`, the weighted mean
`n⁻¹ ∑ w(Xᵢ) L(Xᵢ, Yᵢ)` of `n ≥ 1` independent source pairs is unbiased for `R_T = E_S[w L]`, has
mean squared error at most `B / n`, and by Bernstein's inequality deviates from `R_T` by more than
`√(2 B log(2/δ) / n) + 2 B log(2/δ) / (3 n)` with probability at most `δ`.

## Main definitions

* `TauCeti.hDeltaHDivergence H PS PT`: the `HΔH`-divergence.

## Main results

* `TauCeti.hDeltaHDivergence_self`, `TauCeti.hDeltaHDivergence_comm`,
  `TauCeti.hDeltaHDivergence_nonneg`, `TauCeti.hDeltaHDivergence_le_two`,
  `TauCeti.hDeltaHDivergence_of_subsingleton`: basic properties.
* `TauCeti.two_mul_abs_measureReal_sub_le_hDeltaHDivergence`: each pair of classifiers in `H`
  contributes at most the divergence.
* `TauCeti.classificationError_target_le`: the domain-adaptation bound.
* `TauCeti.measureReal_lt_abs_empiricalMean_sub_le`: Bernstein's inequality for the empirical
  mean of a function with values in `[0, b]`.
* `TauCeti.importanceWeighted_risk_spec`: unbiasedness, mean squared error and the Bernstein
  deviation bound of importance-weighted validation.

## References

* S. Ben-David, J. Blitzer, K. Crammer, A. Kulesza, F. Pereira and J. W. Vaughan, *A theory of
  learning from different domains*, Machine Learning 79 (2010), 151–175, Theorem 2.
* J. Quiñonero-Candela, M. Sugiyama, A. Schwaighofer and N. D. Lawrence (eds.), *Dataset Shift
  in Machine Learning*, MIT Press, 2009, §1.4, p. 8, and §6.2, pp. 88–89.
-/

public section

open MeasureTheory ProbabilityTheory Set Real

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-! ### The `HΔH`-divergence -/

/-- The **`HΔH`-divergence** `2 sup_{h, h' ∈ H} |PS(h ≠ h') - PT(h ≠ h')|` of two measures on
labelled pairs, through the (outer) masses of the disagreement regions `{z | h z.1 ≠ h' z.1}` of
pairs of classifiers in `H`; it depends only on the feature marginals. It is `0` for an empty
class. For finite measures the family is bounded; otherwise an unbounded family gives the junk
value `0` of a real supremum. -/
noncomputable def hDeltaHDivergence (H : Set (X → Bool)) (PS PT : Measure (X × Bool)) : ℝ :=
  2 * ⨆ p : H × H,
    |PS.real {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1} -
      PT.real {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1}|

/-- The defining formula of `hDeltaHDivergence`. -/
theorem hDeltaHDivergence_def (H : Set (X → Bool)) (PS PT : Measure (X × Bool)) :
    hDeltaHDivergence H PS PT = 2 * ⨆ p : H × H,
      |PS.real {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1} -
        PT.real {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1}| :=
  (rfl)

/-- The `HΔH`-divergence of a law to itself is `0`. -/
@[simp]
theorem hDeltaHDivergence_self (H : Set (X → Bool)) (P : Measure (X × Bool)) :
    hDeltaHDivergence H P P = 0 := by
  simp [hDeltaHDivergence_def]

/-- The `HΔH`-divergence is symmetric. -/
theorem hDeltaHDivergence_comm (H : Set (X → Bool)) (PS PT : Measure (X × Bool)) :
    hDeltaHDivergence H PS PT = hDeltaHDivergence H PT PS := by
  simp only [hDeltaHDivergence_def, abs_sub_comm]

/-- The `HΔH`-divergence is nonnegative. -/
theorem hDeltaHDivergence_nonneg (H : Set (X → Bool)) (PS PT : Measure (X × Bool)) :
    0 ≤ hDeltaHDivergence H PS PT :=
  mul_nonneg zero_le_two (Real.iSup_nonneg fun _ ↦ abs_nonneg _)

/-- The `HΔH`-divergence of a class with at most one member is `0`: a classifier never disagrees
with itself. -/
@[simp]
theorem hDeltaHDivergence_of_subsingleton {H : Set (X → Bool)} (hH : H.Subsingleton)
    (PS PT : Measure (X × Bool)) : hDeltaHDivergence H PS PT = 0 := by
  have h (p : H × H) : {z : X × Bool | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1} = ∅ := by
    simp [hH p.1.property p.2.property]
  simp [hDeltaHDivergence_def, h]

/-- For finite measures, the terms of the supremum defining the `HΔH`-divergence are bounded. -/
private theorem bddAbove_abs_measureReal_sub (H : Set (X → Bool)) (PS PT : Measure (X × Bool))
    [IsFiniteMeasure PS] [IsFiniteMeasure PT] :
    BddAbove (range fun p : H × H ↦
      |PS.real {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1} -
        PT.real {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1}|) := by
  refine ⟨PS.real univ + PT.real univ, forall_mem_range.2 fun p ↦ (abs_sub _ _).trans ?_⟩
  rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
  exact add_le_add (measureReal_mono (subset_univ _)) (measureReal_mono (subset_univ _))

/-- For finite measures and classifiers `h, h' ∈ H`, twice the difference of the masses of the
disagreement region `{h ≠ h'}` under the two laws is at most the `HΔH`-divergence. -/
theorem two_mul_abs_measureReal_sub_le_hDeltaHDivergence {H : Set (X → Bool)}
    (PS PT : Measure (X × Bool)) [IsFiniteMeasure PS] [IsFiniteMeasure PT] {h h' : X → Bool}
    (hh : h ∈ H) (hh' : h' ∈ H) :
    2 * |PS.real {z | h z.1 ≠ h' z.1} - PT.real {z | h z.1 ≠ h' z.1}| ≤
      hDeltaHDivergence H PS PT :=
  mul_le_mul_of_nonneg_left
    (le_ciSup (bddAbove_abs_measureReal_sub H PS PT) (⟨h, hh⟩, ⟨h', hh'⟩)) zero_le_two

/-- For probability measures (or zero measures) the `HΔH`-divergence is at most `2`. -/
theorem hDeltaHDivergence_le_two (H : Set (X → Bool)) (PS PT : Measure (X × Bool))
    [IsZeroOrProbabilityMeasure PS] [IsZeroOrProbabilityMeasure PT] :
    hDeltaHDivergence H PS PT ≤ 2 := by
  rw [hDeltaHDivergence_def]
  refine mul_le_of_le_one_right zero_le_two (Real.iSup_le (fun p ↦ abs_sub_le_iff.2 ⟨?_, ?_⟩)
    zero_le_one) <;>
  linarith [measureReal_le_one (μ := PS) (s := {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1}),
    measureReal_le_one (μ := PT) (s := {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1}),
    measureReal_nonneg (μ := PS) (s := {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1}),
    measureReal_nonneg (μ := PT) (s := {z | (p.1 : X → Bool) z.1 ≠ (p.2 : X → Bool) z.1})]

/-! ### The domain-adaptation bound -/

/-- The error mass of `h` is at most the error mass of `g` plus the mass of the disagreement
region `{h ≠ g}`, for every finite measure. -/
private theorem classificationError_le_add_disagree (P : Measure (X × Bool)) [IsFiniteMeasure P]
    (h g : X → Bool) :
    classificationError P h ≤ classificationError P g + P.real {z | h z.1 ≠ g z.1} := by
  rw [classificationError_def, classificationError_def]
  refine (measureReal_mono fun z hz ↦ ?_).trans (measureReal_union_le _ _)
  by_cases hg : g z.1 = z.2
  · exact Or.inr (by simpa [hg] using hz)
  · exact Or.inl hg

/-- The mass of the disagreement region `{h ≠ g}` is at most the sum of the error masses of `h`
and `g`, for every finite measure. -/
private theorem measureReal_disagree_le (P : Measure (X × Bool)) [IsFiniteMeasure P]
    (h g : X → Bool) :
    P.real {z | h z.1 ≠ g z.1} ≤ classificationError P g + classificationError P h := by
  rw [classificationError_def, classificationError_def]
  refine (measureReal_mono fun z hz ↦ ?_).trans (measureReal_union_le _ _)
  by_cases hg : g z.1 = z.2
  · exact Or.inr (by simpa [hg] using hz)
  · exact Or.inl hg

/-- **The domain-adaptation bound** (Ben-David et al., Theorem 2). For finite measures `PS` and
`PT` on labelled pairs and a classifier `h` in a class `H`, the target error of `h` is at most its
source error, plus half the `HΔH`-divergence, plus the best joint error
`inf_{g ∈ H} (R_S(g) + R_T(g))` of the class. -/
theorem classificationError_target_le (PS PT : Measure (X × Bool)) [IsFiniteMeasure PS]
    [IsFiniteMeasure PT] (H : Set (X → Bool)) (h : X → Bool) (hh : h ∈ H) :
    classificationError PT h ≤ classificationError PS h + 1 / 2 * hDeltaHDivergence H PS PT +
      ⨅ g : H, (classificationError PS g + classificationError PT g) := by
  have : Nonempty H := ⟨⟨h, hh⟩⟩
  suffices hle : classificationError PT h - classificationError PS h -
      1 / 2 * hDeltaHDivergence H PS PT ≤
      ⨅ g : H, (classificationError PS g + classificationError PT g) by linarith
  refine le_ciInf fun g ↦ ?_
  have h1 := classificationError_le_add_disagree PT h g
  have h2 := two_mul_abs_measureReal_sub_le_hDeltaHDivergence PS PT hh g.property
  have h3 := measureReal_disagree_le PS h g
  have h4 := le_abs_self (PT.real {z | h z.1 ≠ (g : X → Bool) z.1} -
    PS.real {z | h z.1 ≠ (g : X → Bool) z.1})
  rw [abs_sub_comm] at h4
  linarith

/-! ### Empirical means of bounded functions -/

section EmpiricalMean

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {g : Z → ℝ}
  {b : ℝ} {n : ℕ}

/-- If `0 ≤ g ≤ b` almost everywhere for a probability law `P`, then for `n ≥ 1` independent draws
from `P` each term `g (z i) / n` of the empirical mean is almost surely in `[0, b / n]`. -/
private theorem ae_div_mem_Icc_pi (hg : ∀ᵐ u ∂P, g u ∈ Icc 0 b) (i : Fin n) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P), g (z i) / n ∈ Icc 0 (b / n) :=
  (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae
    (p := fun y ↦ g y / n ∈ Icc 0 (b / n))
    (hg.mono fun _ hu ↦ ⟨div_nonneg hu.1 n.cast_nonneg, div_le_div_of_nonneg_right hu.2
      n.cast_nonneg⟩)

/-- The terms `g (z i) / n` of the empirical mean of `g` over `n ≥ 1` independent draws from a
probability law `P` have expectations summing to `∫ g dP`. -/
private theorem sum_integral_comp_eval_div [NeZero n] (hgm : AEStronglyMeasurable g P) :
    ∑ i, ∫ z, g (z i) / n ∂(Measure.pi fun _ : Fin n ↦ P) = ∫ u, g u ∂P := by
  have h1 (i : Fin n) :
      ∫ z, g (z i) / n ∂(Measure.pi fun _ : Fin n ↦ P) = (∫ u, g u ∂P) / n := by
    rw [integral_div, integral_comp_eval (μ := fun _ : Fin n ↦ P) hgm]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n))

/-- The degenerate case `b = 0` of `measureReal_lt_abs_empiricalMean_sub_le`: then `g = 0`
almost everywhere, the threshold is `0` and the empirical mean is almost surely `∫ g dP = 0`. -/
private theorem measureReal_lt_abs_empiricalMean_sub_le_of_zero [NeZero n]
    (hgm : AEStronglyMeasurable g P) (hg : ∀ᵐ u ∂P, g u ∈ Icc 0 0) {m δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      √(2 * 0 * m * Real.log (2 / δ) / n) + 2 * 0 * Real.log (2 / δ) / (3 * n) <
        |empiricalMean g z - ∫ u, g u ∂P|} ≤ δ := by
  have h0 (i : Fin n) : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P), g (z i) / n = 0 :=
    (ae_div_mem_Icc_pi P hg i).mono fun _ hz ↦ le_antisymm (by simpa using hz.2) hz.1
  have hI : ∫ u, g u ∂P = 0 := by
    rw [← sum_integral_comp_eval_div (n := n) P hgm]
    exact Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (h0 i)
  have hnull : (Measure.pi fun _ : Fin n ↦ P) {z | √(2 * 0 * m * Real.log (2 / δ) / n) +
      2 * 0 * Real.log (2 / δ) / (3 * n) < |empiricalMean g z - ∫ u, g u ∂P|} = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (ae_all_iff.2 h0))
    intro z hz hall
    rw [mem_ofPred_eq, empiricalMean_def, Finset.sum_div, hI,
      Finset.sum_eq_zero fun i _ ↦ hall i] at hz
    simp at hz
  rw [Measure.real, hnull, ENNReal.toReal_zero]
  exact hδ.le

/-- **Bernstein's inequality for an empirical mean of a bounded function.** If `0 ≤ g ≤ b` almost
everywhere and `∫ g dP ≤ m` for a probability law `P`, then for `n ≥ 1` independent draws from `P`
and every `δ > 0`, the empirical mean of `g` deviates from `∫ g dP` by more than
`√(2 b m log(2/δ) / n) + 2 b log(2/δ) / (3 n)` with probability at most `δ`. -/
theorem measureReal_lt_abs_empiricalMean_sub_le [NeZero n] (hgm : AEStronglyMeasurable g P)
    (hg : ∀ᵐ u ∂P, g u ∈ Icc 0 b) {m : ℝ} (hm : ∫ u, g u ∂P ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {z |
      √(2 * b * m * Real.log (2 / δ) / n) + 2 * b * Real.log (2 / δ) / (3 * n) <
        |empiricalMean g z - ∫ u, g u ∂P|} ≤ δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  have hℓ : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hX (i : Fin n) :
      AEMeasurable (fun z : Fin n → Z ↦ g (z i) / n) (Measure.pi fun _ : Fin n ↦ P) :=
    (hgm.aemeasurable.div_const _).comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving
  have hsum (z : Fin n → Z) : ∑ i, g (z i) / n = empiricalMean g z := by
    rw [empiricalMean_def, Finset.sum_div]
  have hsumint := sum_integral_comp_eval_div P hgm (n := n)
  obtain ⟨u, hu⟩ := hg.exists
  rcases hu.1.trans hu.2 |>.eq_or_lt with rfl | hb
  · exact measureReal_lt_abs_empiricalMean_sub_le_of_zero P hgm hg hδ
  set t := √(2 * b * m * Real.log (2 / δ) / n) + 2 * b * Real.log (2 / δ) / (3 * n)
  have ht : 0 < t := by positivity
  have hb' : (0 : ℝ) ≤ b / n := by positivity
  have h := (iIndepFun_pi (μ := fun _ : Fin n ↦ P) (X := fun _ u ↦ g u / n)
    fun _ ↦ hgm.aemeasurable.div_const _).measureReal_abs_sum_sub_sum_integral_ge_le_of_nonneg_of_le
    (s := Finset.univ) (b := ⟨b / n, hb'⟩) (t := t) (fun i _ ↦ hX i)
    (fun i _ ↦ (ae_div_mem_Icc_pi P hg i).mono fun _ hz ↦ hz.1)
    (fun i _ ↦ (ae_div_mem_Icc_pi P hg i).mono fun _ hz ↦ hz.2) ht.le
  simp only [hsum, hsumint] at h
  refine (measureReal_mono (ofPred_subset_ofPred.2 fun z hz ↦ hz.le)).trans (h.trans ?_)
  -- Bernstein's bound at `t` is at most `δ`.
  have ht' : t = √(2 * (b / n * m) * Real.log (2 / δ)) + 2 * (b / n) * Real.log (2 / δ) / 3 := by
    simp only [t]
    congr 1
    · congr 1; ring
    · ring
  have hI0 : 0 ≤ ∫ u, g u ∂P := integral_nonneg_of_ae (hg.mono fun _ hu ↦ hu.1)
  calc 2 * Real.exp (-t ^ 2 / (2 * (b / n * ∫ u, g u ∂P + b / n * t / 3)))
      ≤ 2 * Real.exp (-Real.log (2 / δ)) := by
        rw [ht']
        exact mul_le_mul_of_nonneg_left (TauCeti.exp_neg_sq_div_le_exp_neg (mul_nonneg hb' hI0)
          (mul_le_mul_of_nonneg_left hm hb') (div_pos hb hn) hℓ.le) zero_le_two
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

end EmpiricalMean

/-! ### Importance-weighted validation -/

/-- **Importance-weighted validation.** Let `PS` be a probability law of labelled pairs, `w` a
weight with `0 ≤ w ≤ B` and `E_S w = 1` (almost everywhere, and without assuming measurability of
`w`), and `L` an almost everywhere strongly measurable loss with values in `[0, 1]` almost
everywhere. For `n ≥ 1` independent draws from `PS`, the weighted mean `n⁻¹ ∑ w(Xᵢ) L(Xᵢ, Yᵢ)`
has mean `R_T = E_S[w L]`, mean squared error at most `B / n`, and for every `δ > 0` it deviates
from `R_T` by more than `√(2 B log(2/δ) / n) + 2 B log(2/δ) / (3 n)` with probability at most `δ`
(for `δ ≥ 1` the last claim is trivial). -/
theorem importanceWeighted_risk_spec {Y : Type*} [MeasurableSpace Y] (PS : Measure (X × Y))
    [IsProbabilityMeasure PS] (w : X → ℝ) (B : ℝ) (hwB : ∀ᵐ z ∂PS, w z.1 ∈ Icc 0 B)
    (hw1 : ∫ z, w z.1 ∂PS = 1) (L : X × Y → ℝ) (hL : AEStronglyMeasurable L PS)
    (hL01 : ∀ᵐ z ∂PS, L z ∈ Icc (0 : ℝ) 1) (n : ℕ) (hn : 0 < n) :
    ∫ z, empiricalMean (fun u : X × Y ↦ w u.1 * L u) z ∂(Measure.pi fun _ : Fin n ↦ PS) =
        ∫ u, w u.1 * L u ∂PS ∧
      ∫ z, (empiricalMean (fun u : X × Y ↦ w u.1 * L u) z - ∫ u, w u.1 * L u ∂PS) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ PS) ≤ B / n ∧
      ∀ δ : ℝ, 0 < δ → (Measure.pi fun _ : Fin n ↦ PS).real {z |
        √(2 * B * Real.log (2 / δ) / n) + 2 * B * Real.log (2 / δ) / (3 * n) <
          |empiricalMean (fun u : X × Y ↦ w u.1 * L u) z - ∫ u, w u.1 * L u ∂PS|} ≤ δ := by
  have : NeZero n := ⟨hn.ne'⟩
  set g : X × Y → ℝ := fun u ↦ w u.1 * L u
  set Q := Measure.pi fun _ : Fin n ↦ PS
  -- `E_S w = 1` makes the weight integrable, hence strongly measurable.
  have hwint : Integrable (fun z : X × Y ↦ w z.1) PS :=
    Integrable.of_integral_ne_zero (by rw [hw1]; exact one_ne_zero)
  have hgm : AEStronglyMeasurable g PS := hwint.aestronglyMeasurable.mul hL
  have hg0 : ∀ᵐ u ∂PS, 0 ≤ g u := by
    filter_upwards [hwB, hL01] with u hu hl using mul_nonneg hu.1 hl.1
  have hgw : ∀ᵐ u ∂PS, g u ≤ w u.1 := by
    filter_upwards [hwB, hL01] with u hu hl using mul_le_of_le_one_right hu.1 hl.2
  have hgB : ∀ᵐ u ∂PS, g u ≤ B := by
    filter_upwards [hgw, hwB] with u h1 h2 using h1.trans h2.2
  have hgIcc : ∀ᵐ u ∂PS, g u ∈ Icc 0 B := hg0.and hgB
  have hB1 : 1 ≤ B := by
    calc 1 = ∫ z, w z.1 ∂PS := hw1.symm
      _ ≤ ∫ _, B ∂PS := integral_mono_ae hwint (integrable_const B) (hwB.mono fun _ hu ↦ hu.2)
      _ = B := by simp
  have hgint : Integrable g PS := hwint.mono' hgm (by
    filter_upwards [hg0, hgw] with u h0 h1; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have hR1 : ∫ u, g u ∂PS ≤ 1 := hw1 ▸ integral_mono_ae hgint hwint hgw
  have hunb : ∫ z, empiricalMean g z ∂Q = ∫ u, g u ∂PS := integral_empiricalMean PS hgint
  refine ⟨hunb, ?_, ?_⟩
  · -- The mean squared error is `Var(g) / n ≤ E[g²] / n ≤ B E[g] / n ≤ B / n`.
    have hL2 : MemLp g 2 PS := MemLp.of_bound hgm B (by
      filter_upwards [hgIcc] with u hu; rw [Real.norm_eq_abs, abs_of_nonneg hu.1]; exact hu.2)
    have hvar := variance_finiteMean_pi (ι := Fin n) hL2
    have hfun : (fun z : Fin n → X × Y ↦ finiteMean ℝ fun i ↦ g (z i)) =
        fun z ↦ empiricalMean g z :=
      funext fun z ↦ by rw [empiricalMean_eq_finiteMean, Function.comp_def]
    rw [hfun, Fintype.card_fin, variance_eq_integral
      (integrable_empiricalMean PS hgint).aemeasurable, hunb] at hvar
    rw [hvar, inv_mul_eq_div]
    gcongr
    have hsq : g ^ 2 ≤ᵐ[PS] fun u ↦ B * g u := by
      filter_upwards [hgIcc] with u hu
      simp only [Pi.pow_apply]
      nlinarith [hu.1, hu.2]
    calc variance g PS ≤ PS[g ^ 2] := variance_le_expectation_sq hgm
      _ ≤ ∫ u, B * g u ∂PS := integral_mono_ae (f := g ^ 2) hL2.integrable_sq
          (hgint.const_mul B) hsq
      _ = B * ∫ u, g u ∂PS := integral_const_mul B g
      _ ≤ B := mul_le_of_le_one_right (by linarith) hR1
  · intro δ hδ
    simpa only [mul_one] using measureReal_lt_abs_empiricalMean_sub_le PS hgm hgIcc hR1 hδ

end TauCeti
