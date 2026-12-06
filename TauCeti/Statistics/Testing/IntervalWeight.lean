/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
public import TauCeti.Statistics.Experiments.Tests

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interval weights and windows of quantile levels

Let `μ` be a probability law on `ℝ` with quantile function `Q = μ.quantile`. By inverse transform
sampling (`MeasureTheory.Measure.measurePreserving_quantile`) the uniform law on `(0, 1)` is carried
to `μ` by `Q`, so integrals against `μ` are integrals over levels `v ∈ (0, 1)` of `ψ (Q v)`.
Restricting to a window `(a, b)` of levels gives an *interval weight*: the randomized interval test
`TauCeti.intervalTest t (Q a) (Q b) γ₁ γ₂`, equal to `1` strictly between the quantiles, `0`
outside them, and at the endpoints `Q a`, `Q b` the fraction of the atom of `μ` there that the
window covers.
By the intermediate value theorem in the position of the window, for a nondecreasing integrand some
window of prescribed length `α` carries exactly the fraction `α` of the integral.

These are the size constructions of two-sided interval tests in one-parameter exponential families.

## Main results

* `TauCeti.exists_integral_intervalTest_mul_eq_setIntegral_quantile`: for `a, b ∈ (0, 1)` there are
  `γ₁, γ₂ ∈ [0, 1]` with `∫ intervalTest t (Q a) (Q b) γ₁ γ₂ · ψ t dμ = ∫_{(a, b)} ψ (Q v) dv` for
  every `μ`-integrable `ψ`.
* `TauCeti.exists_setIntegral_comp_quantile_eq_mul`: for a nondecreasing `μ`-integrable `f` and
  `α ∈ [0, 1)`, some window `(a, a + α) ⊆ (0, 1)` has `∫_{(a, a + α)} f (Q v) dv = α ∫ f dμ`.

The proofs are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Inference/IntervalTestConstruction.lean`
(`exists_intervalWeight_integral_eq_setIntegral_quantile` and
`exists_setIntegral_comp_quantile_eq_mul`).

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

/-- On a level set `S = {v ∈ (0, 1) | Q v = c}` of the quantile function, the constant weight
`|S ∩ (a, b)| / |S|` reproduces the integral over the window `(a, b)`. -/
private theorem setIntegral_levelSet_quantile (μ : Measure ℝ) (a b c : ℝ) (ψ : ℝ → ℝ) :
    ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c},
        volume.real (Ioo 0 1 ∩ μ.quantile ⁻¹' {c} ∩ Ioo a b) /
          volume.real (Ioo 0 1 ∩ μ.quantile ⁻¹' {c}) * ψ (μ.quantile v) =
      ∫ v in Ioo 0 1 ∩ μ.quantile ⁻¹' {c}, (Ioo a b).indicator (fun v ↦ ψ (μ.quantile v)) v := by
  set S := Ioo 0 1 ∩ μ.quantile ⁻¹' {c}
  have hS : MeasurableSet S :=
    measurableSet_Ioo.inter (measurable_quantile μ (measurableSet_singleton c))
  have hSfin : volume S ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt (by simp)).ne
  rw [setIntegral_indicator measurableSet_Ioo,
    setIntegral_congr_fun hS (g := fun _ ↦ volume.real (S ∩ Ioo a b) / volume.real S * ψ c)
      (fun v hv ↦ by simp only [show μ.quantile v = c from hv.2]),
    setIntegral_congr_fun (hS.inter measurableSet_Ioo) (g := fun _ ↦ ψ c)
      (fun v hv ↦ by simp only [show μ.quantile v = c from hv.1.2]),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne (volume.real S) 0 with h0 | h0
  · have : volume.real (S ∩ Ioo a b) = 0 := le_antisymm
      (h0 ▸ measureReal_mono inter_subset_left hSfin) measureReal_nonneg
    simp [h0, this]
  · field_simp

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
  rcases eq_or_ne c₁ c₂ with rfl | hne
  · simpa only [insert_eq_of_mem, mem_singleton_iff] using h₁
  have hsplit : Ioo 0 1 ∩ μ.quantile ⁻¹' {c₁, c₂} =
      (Ioo 0 1 ∩ μ.quantile ⁻¹' {c₁}) ∪ (Ioo 0 1 ∩ μ.quantile ⁻¹' {c₂}) := by
    rw [← inter_union_distrib_left, ← preimage_union, insert_eq]
  have hdisj : Disjoint (Ioo 0 1 ∩ μ.quantile ⁻¹' {c₁}) (Ioo 0 1 ∩ μ.quantile ⁻¹' {c₂}) :=
    Set.disjoint_left.2 fun v h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hm (c : ℝ) : MeasurableSet (Ioo 0 1 ∩ μ.quantile ⁻¹' {c}) :=
    measurableSet_Ioo.inter (measurable_quantile μ (measurableSet_singleton c))
  rw [hsplit, setIntegral_union hdisj (hm _) (hF.mono_set inter_subset_left)
      (hF.mono_set inter_subset_left),
    setIntegral_union hdisj (hm _) (hG.mono_set inter_subset_left)
      (hG.mono_set inter_subset_left), h₁, h₂ hne]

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
levels: `∫ intervalTest t (Q a) (Q b) γ₁ γ₂ · ψ t dμ = ∫_{(a, b)} ψ (Q v) dv`. The weight at an
endpoint is the fraction of the levels of the atom there that the window covers. -/
theorem exists_integral_intervalTest_mul_eq_setIntegral_quantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {a b : ℝ} (ha1 : a ∈ Ioo 0 1) (hb1 : b ∈ Ioo 0 1) :
    ∃ γ₁ γ₂ : ℝ, γ₁ ∈ Icc 0 1 ∧ γ₂ ∈ Icc 0 1 ∧ ∀ ψ : ℝ → ℝ, Integrable ψ μ →
      ∫ t, intervalTest t (μ.quantile a) (μ.quantile b) γ₁ γ₂ * ψ t ∂μ =
        ∫ v in Ioo a b, ψ (μ.quantile v) := by
  have hQm : Measurable μ.quantile := measurable_quantile μ
  set c₁ := μ.quantile a
  set c₂ := μ.quantile b
  set S : ℝ → Set ℝ := fun c ↦ Ioo 0 1 ∩ μ.quantile ⁻¹' {c}
  have hSm (c : ℝ) : MeasurableSet (S c) :=
    measurableSet_Ioo.inter (hQm (measurableSet_singleton c))
  set γ : ℝ → ℝ := fun c ↦ volume.real (S c ∩ Ioo a b) / volume.real (S c)
  have hγ (c : ℝ) : γ c ∈ Icc 0 1 := ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
    div_le_one_of_le₀ (measureReal_mono inter_subset_left
      ((measure_mono inter_subset_left).trans_lt (by simp)).ne) measureReal_nonneg⟩
  refine ⟨γ c₁, γ c₂, hγ _, hγ _, fun ψ hψ ↦ ?_⟩
  set I : ℝ → ℝ := fun t ↦ intervalTest t c₁ c₂ (γ c₁) (γ c₂)
  have hIt : IsStatisticalTest I := isStatisticalTest_intervalTest measurable_id _ _ (hγ _) (hγ _)
  have hψQ : IntegrableOn (fun v ↦ ψ (μ.quantile v)) (Ioo 0 1) :=
    ((measurePreserving_quantile μ).integrable_comp hψ.1).2 hψ
  have hmap : ∫ t, I t * ψ t ∂μ = ∫ v in Ioo 0 1, I (μ.quantile v) * ψ (μ.quantile v) := by
    have h := integral_map (μ := volume.restrict (Ioo (0 : ℝ) 1)) hQm.aemeasurable
      (f := fun t ↦ I t * ψ t)
      (by rw [map_quantile_volume_Ioo μ]; exact hIt.measurable.aestronglyMeasurable.mul hψ.1)
    rwa [map_quantile_volume_Ioo μ] at h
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
    refine setIntegral_congr_fun (hSm _) fun v hv ↦ ?_
    rw [show μ.quantile v = c from hv.2, hIc]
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

/-- For `h` integrable on `(0, 1)` and `0 ≤ x ≤ y ≤ 1`, the interval integral of the extension
of `h` by zero over `[x, y]` is the integral of `h` over `(x, y)`. -/
private theorem intervalIntegral_indicator_Ioo_eq {h : ℝ → ℝ} {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1) :
    ∫ v in x..y, (Ioo 0 1).indicator h v = ∫ v in Ioo x y, h v := by
  rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo hx hy)]

/-- Splitting the integral over `(0, 1)` at a level `β ∈ [0, 1]`. -/
private theorem setIntegral_Ioo_split {h : ℝ → ℝ} (hh : IntegrableOn h (Ioo 0 1)) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∫ v in Ioo 0 1, h v = (∫ v in Ioo 0 β, h v) + ∫ v in Ioo β 1, h v := by
  have hi (x y : ℝ) : IntervalIntegrable ((Ioo 0 1).indicator h) volume x y :=
    ((integrable_indicator_iff measurableSet_Ioo).2 hh).intervalIntegrable
  rw [← intervalIntegral_indicator_Ioo_eq le_rfl zero_le_one le_rfl,
    ← intervalIntegral_indicator_Ioo_eq le_rfl hβ0 hβ1,
    ← intervalIntegral_indicator_Ioo_eq hβ0 hβ1 le_rfl,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

/-- For `h` monotone on `(0, 1)` and not almost everywhere constant there, the integral of `h`
over `(0, β)` is strictly below `β` times its integral over `(0, 1)`. -/
private theorem setIntegral_Ioo_lt_mul {h : ℝ → ℝ} (hh : IntegrableOn h (Ioo 0 1))
    (hmono : MonotoneOn h (Ioo 0 1))
    (hnc : ¬ ∃ c, ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) 1), h v = c) {β : ℝ} (hβ : β ∈ Ioo 0 1) :
    ∫ v in Ioo 0 β, h v < β * ∫ v in Ioo 0 1, h v := by
  set c := h β
  have h1 : IntegrableOn h (Ioo 0 β) := hh.mono_set (Ioo_subset_Ioo le_rfl hβ.2.le)
  have h2 : IntegrableOn h (Ioo β 1) := hh.mono_set (Ioo_subset_Ioo hβ.1.le le_rfl)
  have hle₁ : ∀ v ∈ Ioo 0 β, 0 ≤ c - h v := fun v hv ↦
    sub_nonneg.2 (hmono ⟨hv.1, hv.2.trans hβ.2⟩ hβ hv.2.le)
  have hle₂ : ∀ v ∈ Ioo β 1, 0 ≤ h v - c := fun v hv ↦
    sub_nonneg.2 (hmono hβ ⟨hβ.1.trans hv.1, hv.2⟩ hv.1.le)
  set A := ∫ v in Ioo 0 β, (c - h v) with hAdef
  set B := ∫ v in Ioo β 1, (h v - c) with hBdef
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo hle₁
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo hle₂
  have hA : A = β * c - ∫ v in Ioo 0 β, h v := by
    rw [hAdef, integral_sub (integrableOn_const (by simp)) h1, setIntegral_const]
    simp [Real.volume_real_Ioo_of_le hβ.1.le]
  have hB : B = (∫ v in Ioo β 1, h v) - (1 - β) * c := by
    rw [hBdef, integral_sub h2 (integrableOn_const (by simp)), setIntegral_const]
    simp [Real.volume_real_Ioo_of_le hβ.2.le]
  rw [setIntegral_Ioo_split hh hβ.1.le hβ.2.le]
  by_contra hle
  replace hle := not_lt.1 hle
  have hA' : A = 0 := by nlinarith [hβ.1, hβ.2, mul_nonneg hβ.1.le hB0]
  have hB' : B = 0 := by nlinarith [hβ.1, hβ.2, mul_nonneg (sub_nonneg.2 hβ.2.le) hA0]
  have hae1 : ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) β), h v = c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hle₁))
      ((integrableOn_const (by simp)).sub h1)).1 hA'] with v hv
    simpa [sub_eq_zero, eq_comm] using hv
  have hae2 : ∀ᵐ v ∂volume.restrict (Ioo β (1 : ℝ)), h v = c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hle₂))
      (h2.sub (integrableOn_const (by simp)))).1 hB'] with v hv
    simpa [sub_eq_zero] using hv
  refine hnc ⟨c, ?_⟩
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo 0 β ∪ Ioo β 1 ∪ {β} := fun v hv ↦ by
    rcases lt_trichotomy v β with h | h | h
    · exact Or.inl (Or.inl ⟨hv.1, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨h, hv.2⟩)
  refine ae_restrict_of_ae_restrict_of_subset hsub ?_
  rw [ae_restrict_union_iff, ae_restrict_union_iff]
  exact ⟨⟨hae1, hae2⟩, by simp [c]⟩

/-- **Windows of quantile levels.** For a probability law `μ` on `ℝ` with quantile function `Q`, a
nondecreasing `μ`-integrable `f` and `α ∈ [0, 1)`, some window `(a, a + α)` of levels inside
`(0, 1)` satisfies `∫_{(a, a + α)} f (Q v) dv = α ∫ f dμ`. When `f ∘ Q` is not almost everywhere
constant on `(0, 1)`, this is the intermediate value theorem: the window integral is continuous
in `a`, below `α ∫ f dμ` at `a = 0` and above it at `a = 1 − α`. -/
theorem exists_setIntegral_comp_quantile_eq_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Monotone f) (hfi : Integrable f μ) {α : ℝ} (hα : α ∈ Ico 0 1) :
    ∃ a, 0 < a ∧ a + α < 1 ∧
      ∫ v in Ioo a (a + α), f (μ.quantile v) = α * ∫ t, f t ∂μ := by
  set h : ℝ → ℝ := fun v ↦ f (μ.quantile v)
  have hmp := measurePreserving_quantile μ
  have hh : IntegrableOn h (Ioo 0 1) := (hmp.integrable_comp hfi.1).2 hfi
  have hm : ∫ t, f t ∂μ = ∫ v in Ioo 0 1, h v := by
    have := integral_map (μ := volume.restrict (Ioo (0 : ℝ) 1)) hmp.measurable.aemeasurable
      (f := f) (by rw [hmp.map_eq]; exact hfi.1)
    rwa [hmp.map_eq] at this
  by_cases hnc : ∃ c, ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) 1), h v = c
  · -- `f ∘ Q` is almost everywhere constant: every window works, e.g. the centred one.
    obtain ⟨c, hc⟩ := hnc
    have hconst {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
        ∫ v in Ioo x y, h v = (y - x) * c := by
      rw [setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).1 (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo hx hy) hc)), setIntegral_const, Real.volume_real_Ioo_of_le hxy,
        smul_eq_mul]
    refine ⟨(1 - α) / 2, by linarith [hα.2], by linarith [hα.2], ?_⟩
    rw [hm, hconst (by linarith [hα.2]) (by linarith [hα.1]) (by linarith [hα.2]),
      hconst le_rfl zero_le_one le_rfl]
    ring
  rcases hα.1.eq_or_lt with rfl | hα0
  · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  have hα' : α ∈ Ioo 0 1 := ⟨hα0, hα.2⟩
  have hmono : MonotoneOn h (Ioo 0 1) := hf.comp_monotoneOn (monotoneOn_quantile μ)
  set h' := (Ioo (0 : ℝ) 1).indicator h
  have hi (x y : ℝ) : IntervalIntegrable h' volume x y :=
    ((integrable_indicator_iff measurableSet_Ioo).2 hh).intervalIntegrable
  set H : ℝ → ℝ := fun u ↦ (∫ v in (0 : ℝ)..(u + α), h' v) - ∫ v in (0 : ℝ)..u, h' v
  have hHc : Continuous H :=
    ((intervalIntegral.continuous_primitive hi 0).comp (continuous_id.add continuous_const)).sub
      (intervalIntegral.continuous_primitive hi 0)
  have hHeq (u : ℝ) (hu : 0 ≤ u) (hu1 : u + α ≤ 1) : H u = ∫ v in Ioo u (u + α), h v := by
    simp only [H]
    rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
      intervalIntegral_indicator_Ioo_eq hu (by linarith [hα0]) hu1]
  have hH0 : H 0 < α * ∫ t, f t ∂μ := by
    rw [hHeq 0 le_rfl (by linarith [hα.2]), zero_add, hm]
    exact setIntegral_Ioo_lt_mul hh hmono hnc hα'
  have hH1 : α * ∫ t, f t ∂μ < H (1 - α) := by
    rw [hHeq (1 - α) (by linarith [hα.2]) (by linarith), sub_add_cancel, hm]
    have hβ : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα0]⟩
    have h1 := setIntegral_Ioo_lt_mul hh hmono hnc hβ
    have h2 := setIntegral_Ioo_split hh hβ.1.le hβ.2.le
    linarith
  obtain ⟨a, ha, hHa⟩ := intermediate_value_Ioo (by linarith [hα.2] : (0 : ℝ) ≤ 1 - α)
    hHc.continuousOn ⟨hH0, hH1⟩
  exact ⟨a, ha.1, by linarith [ha.2], (hHeq a ha.1.le (by linarith [ha.2])).symm.trans hHa⟩

end TauCeti
