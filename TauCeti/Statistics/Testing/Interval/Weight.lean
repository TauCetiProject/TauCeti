/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile.Basic
public import TauCeti.Statistics.Experiments.Tests

import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.Average.Indicator

/-!
# Interval weights from quantile levels

Let `μ` be a probability law on `ℝ` with quantile function `Q = μ.quantile`. By inverse transform
sampling (`MeasureTheory.Measure.measurePreserving_quantile`) the uniform law on `(0, 1)` is carried
to `μ` by `Q`, so integrals against `μ` are integrals over levels `v ∈ (0, 1)` of `ψ (Q v)`.
Restricting to a window `(a, b)` of levels gives an *interval weight*: the randomized interval test
`TauCeti.intervalTest t (Q a) (Q b) γ₁ γ₂`, equal to `1` strictly between the quantiles, `0`
outside them. At a positive-mass endpoint atom, its weight is the fraction covered by the
window. At zero-mass endpoints the weight is taken to be `0`; its value does not affect the
integral.

These are the size constructions of two-sided interval tests in one-parameter exponential families.

## Main results

* `TauCeti.exists_integral_intervalTest_mul_eq_setIntegral_quantile`: for `a, b ∈ (0, 1)` there are
  `γ₁, γ₂ ∈ [0, 1]` with `∫ intervalTest t (Q a) (Q b) γ₁ γ₂ · ψ t dμ = ∫_{(a, b)} ψ (Q v) dv` for
  every `μ`-integrable `ψ`.

The proofs are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Inference/IntervalTestConstruction.lean`
(`exists_intervalWeight_integral_eq_setIntegral_quantile`).

## References

* M. J. Schervish, *Theory of Statistics*, Springer, 1995, Lemma 4.81, p. 248.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005,
  §3.7.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti

/-- A level set `{v ∈ (0, 1) | Q v = c}` of the quantile function is measurable. -/
private theorem measurableSet_Ioo_inter_quantile_preimage (μ : Measure ℝ) (c : ℝ) :
    MeasurableSet (Ioo 0 1 ∩ μ.quantile ⁻¹' {c}) :=
  measurableSet_Ioo.inter (measurable_quantile μ (measurableSet_singleton c))

/-- A level set `{v ∈ (0, 1) | Q v = c}` of the quantile function has finite volume. -/
private theorem volume_Ioo_inter_quantile_preimage_ne_top (μ : Measure ℝ) (c : ℝ) :
    volume (Ioo 0 1 ∩ μ.quantile ⁻¹' {c}) ≠ ∞ :=
  ((measure_mono inter_subset_left).trans_lt (by simp)).ne

/-- On a level set `S = {v ∈ (0, 1) | Q v = c}` of the quantile function, the constant weight
`|S ∩ (a, b)| / |S|` reproduces the integral over the window `(a, b)`. -/
private theorem setIntegral_levelSet_quantile (μ : Measure ℝ) (a b c : ℝ) (ψ : ℝ → ℝ) :
    ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c},
        volume.real (Ioo 0 1 ∩ μ.quantile ⁻¹' {c} ∩ Ioo a b) /
          volume.real (Ioo 0 1 ∩ μ.quantile ⁻¹' {c}) * ψ (μ.quantile v) =
      ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c}, (Ioo a b).indicator (fun v ↦ ψ (μ.quantile v)) v := by
  exact setIntegral_measureRatio_mul_of_eqOn
    (measurableSet_Ioo_inter_quantile_preimage μ c) measurableSet_Ioo
    (volume_Ioo_inter_quantile_preimage_ne_top μ c)
    (fun v hv ↦ by rw [Set.mem_singleton_iff.mp (Set.mem_preimage.mp hv.2)])

/-- Integrals over the levels `v ∈ (0, 1)` with quantile `Q v ∈ {c₁, c₂}` agree when they agree
over the two level sets (the second only needed when `c₁ ≠ c₂`). -/
private theorem setIntegral_inter_preimage_pair_eq (μ : Measure ℝ) {F G : ℝ → ℝ}
    (hF : IntegrableOn F (Ioo 0 1)) (hG : IntegrableOn G (Ioo 0 1)) {c₁ c₂ : ℝ}
    (h₁ : ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c₁}, F v =
      ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c₁}, G v)
    (h₂ : c₁ ≠ c₂ → ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c₂}, F v =
      ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c₂}, G v) :
    ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c₁, c₂}, F v =
      ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c₁, c₂}, G v := by
  classical
  let C : Finset ℝ := {c₁, c₂}
  let S : ℝ → Set ℝ := fun c ↦ Ioo 0 1 ∩ μ.quantile ⁻¹' {c}
  have hsplit : Ioo 0 1 ∩ μ.quantile ⁻¹' {c₁, c₂} = ⋃ c ∈ C, S c := by
    ext v
    simp [C, S, and_or_left]
  have hdisj : (↑C : Set ℝ).PairwiseDisjoint S :=
    (Set.pairwiseDisjoint_fiber μ.quantile (↑C)).mono fun _ ↦ inter_subset_right
  have hm (c : ℝ) (_ : c ∈ C) : MeasurableSet (S c) :=
    measurableSet_Ioo_inter_quantile_preimage μ c
  rw [hsplit, integral_biUnion_finset C hm hdisj (fun _ _ ↦ hF.mono_set inter_subset_left),
    integral_biUnion_finset C hm hdisj (fun _ _ ↦ hG.mono_set inter_subset_left)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  by_cases hc₁ : c = c₁
  · subst c
    exact h₁
  · have hc₂ : c = c₂ := by simpa [C, hc₁] using hc
    rw [hc₂]
    exact h₂ (fun he ↦ hc₁ (hc₂.trans he.symm))

/-- Off the quantile levels `Q a`, `Q b` of the window endpoints, the interval test at `Q v`
is the indicator of the window `(a, b)` at the level `v`. -/
private theorem intervalTest_quantile_mul_eq_indicator (μ : Measure ℝ) {a b v : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (h₁ : μ.quantile v ≠ μ.quantile a) (h₂ : μ.quantile v ≠ μ.quantile b) (γ₁ γ₂ : ℝ)
    (f : ℝ → ℝ) :
    intervalTest (μ.quantile v) (μ.quantile a) (μ.quantile b) γ₁ γ₂ * f v =
      (Ioo a b).indicator f v := by
  rcases le_or_gt v a with hva | hva
  · have : μ.quantile v ≤ μ.quantile a := monotoneOn_quantile μ hv ha hva
    rw [intervalTest_of_notMem_Ioo (fun h ↦ (h.1.trans_le this).false) h₁ h₂]
    simp [hva.not_gt]
  rcases le_or_gt b v with hvb | hvb
  · have : μ.quantile b ≤ μ.quantile v := monotoneOn_quantile μ hb hv hvb
    rw [intervalTest_of_notMem_Ioo (fun h ↦ (h.2.trans_le this).false) h₁ h₂]
    simp [hvb.not_gt]
  · rw [intervalTest_of_mem_Ioo ⟨lt_of_le_of_ne (monotoneOn_quantile μ ha hv hva.le) h₁.symm,
      lt_of_le_of_ne (monotoneOn_quantile μ hv hb hvb.le) h₂⟩]
    simp [hva, hvb]

/-- **Interval weights.** For a probability law `μ` on `ℝ` with quantile function `Q` and levels
`a, b ∈ (0, 1)`, there are `γ₁, γ₂ ∈ [0, 1]` such that the interval test
`t ↦ intervalTest t (Q a) (Q b) γ₁ γ₂` (equal to `1` on `(Q a, Q b)`, to `γ₁` at `Q a`, to `γ₂` at
`Q b ≠ Q a` and to `0` elsewhere) integrates every `μ`-integrable `ψ` like the window `(a, b)` of
levels: `∫ intervalTest t (Q a) (Q b) γ₁ γ₂ · ψ t dμ = ∫_{(a, b)} ψ (Q v) dv`.
The witness equalities specify the covered-mass ratios. At a positive-mass endpoint this is the
fraction of its quantile fiber covered by the window; at a zero-mass endpoint the ratio is `0`.
If the endpoints coincide, the existing `intervalTest` convention uses `γ₁`. -/
theorem exists_integral_intervalTest_mul_eq_setIntegral_quantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {a b : ℝ} (ha1 : a ∈ Ioo 0 1) (hb1 : b ∈ Ioo 0 1) :
    ∃ γ₁ γ₂ : ℝ, γ₁ ∈ Icc 0 1 ∧ γ₂ ∈ Icc 0 1 ∧
      γ₁ = volume.real (Ioo 0 1 ∩ μ.quantile ⁻¹' {μ.quantile a} ∩ Ioo a b) /
        volume.real (Ioo 0 1 ∩ μ.quantile ⁻¹' {μ.quantile a}) ∧
      γ₂ = volume.real (Ioo 0 1 ∩ μ.quantile ⁻¹' {μ.quantile b} ∩ Ioo a b) /
        volume.real (Ioo 0 1 ∩ μ.quantile ⁻¹' {μ.quantile b}) ∧
      ∀ ψ : ℝ → ℝ, Integrable ψ μ →
      ∫ t, intervalTest t (μ.quantile a) (μ.quantile b) γ₁ γ₂ * ψ t ∂μ =
        ∫ v in Ioo a b, ψ (μ.quantile v) := by
  have hQm : Measurable μ.quantile := measurable_quantile μ
  set c₁ := μ.quantile a
  set c₂ := μ.quantile b
  set S : ℝ → Set ℝ := fun c ↦ Ioo 0 1 ∩ μ.quantile ⁻¹' {c}
  set γ : ℝ → ℝ := fun c ↦ volume.real (S c ∩ Ioo a b) / volume.real (S c)
  have hγ (c : ℝ) : γ c ∈ Icc 0 1 := ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
    div_le_one_of_le₀ (measureReal_mono inter_subset_left
      (volume_Ioo_inter_quantile_preimage_ne_top μ c)) measureReal_nonneg⟩
  refine ⟨γ c₁, γ c₂, hγ _, hγ _, rfl, rfl, fun ψ hψ ↦ ?_⟩
  set I : ℝ → ℝ := fun t ↦ intervalTest t c₁ c₂ (γ c₁) (γ c₂)
  have hIt : IsStatisticalTest I := isStatisticalTest_intervalTest measurable_id _ _ (hγ _) (hγ _)
  have hψQ : IntegrableOn (fun v ↦ ψ (μ.quantile v)) (Ioo 0 1) :=
    ((measurePreserving_quantile μ).integrable_comp hψ.1).2 hψ
  have hmap : ∫ t, I t * ψ t ∂μ = ∫ v in Ioo 0 1, I (μ.quantile v) * ψ (μ.quantile v) :=
    ((measurePreserving_quantile μ).hasLaw.integral_comp
      (hIt.measurable.aestronglyMeasurable.mul hψ.1)).symm
  have hwin : ∫ v in Ioo a b, ψ (μ.quantile v) =
      ∫ v in Ioo 0 1, (Ioo a b).indicator (fun v ↦ ψ (μ.quantile v)) v := by
    rw [setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo, max_eq_right ha1.1.le,
      min_eq_right hb1.2.le]
  rw [hmap, hwin]
  have hint1 : IntegrableOn (fun v ↦ I (μ.quantile v) * ψ (μ.quantile v)) (Ioo 0 1) :=
    hψQ.bdd_mul (hIt.measurable.comp hQm).aestronglyMeasurable
      (ae_of_all _ fun v ↦ (Real.norm_eq_abs _).trans_le (hIt.abs_le_one (μ.quantile v)))
  have hint2 : IntegrableOn ((Ioo a b).indicator fun v ↦ ψ (μ.quantile v)) (Ioo 0 1) :=
    hψQ.indicator measurableSet_Ioo
  have ht : MeasurableSet (μ.quantile ⁻¹' {c₁, c₂}) :=
    hQm (measurableSet_insert.2 (measurableSet_singleton _))
  -- On a level set `S c` with `c ∈ {c₁, c₂}`, the weight is the constant `γ c`.
  have hlev (c : ℝ) (hIc : I c = γ c) : ∫ v in S c, I (μ.quantile v) * ψ (μ.quantile v) =
      ∫ v in S c, (Ioo a b).indicator (fun v ↦ ψ (μ.quantile v)) v := by
    rw [← setIntegral_levelSet_quantile μ a b c ψ]
    refine setIntegral_congr_fun (measurableSet_Ioo_inter_quantile_preimage μ c) fun v hv ↦ ?_
    rw [Set.mem_singleton_iff.mp (Set.mem_preimage.mp hv.2), hIc]
  have hI₁ : I c₁ = γ c₁ := intervalTest_left _ _ _ _
  rw [← integral_inter_add_sdiff ht hint1, ← integral_inter_add_sdiff ht hint2]
  congr 1
  · exact setIntegral_inter_preimage_pair_eq μ hint1 hint2 (hlev c₁ hI₁)
      fun hne ↦ hlev c₂ (intervalTest_right_of_ne hne.symm _ _)
  · -- Off the level sets the weight is the indicator of the window.
    refine setIntegral_congr_fun (measurableSet_Ioo.diff ht) fun v hv ↦ ?_
    simp only [mem_sdiff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or] at hv
    exact intervalTest_quantile_mul_eq_indicator μ ha1 hb1 hv.1 hv.2.1 hv.2.2 _ _
      (fun v ↦ ψ (μ.quantile v))

end TauCeti
