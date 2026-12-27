/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Statistics.Asymptotic.EmpiricalProcess.Bracketing
public import TauCeti.Statistics.Samples.KolmogorovSmirnov
import TauCeti.Probability.Cdf
import TauCeti.Probability.StrongLaw

/-!
# Glivenko–Cantelli classes and bracketing

Let `P` be a probability measure on `X` and `f : T → X → ℝ` a class of functions indexed by `T`.
The class is `P`-Glivenko–Cantelli (`TauCeti.IsGlivenkoCantelli P f`) when the uniform empirical
deviation `sup_t |n⁻¹ ∑_{i < n} f t (ω i) - ∫ f t dP|`, taken in `ℝ≥0∞`, converges to `0` almost
surely under the canonical i.i.d. product law `Measure.infinitePi fun _ : ℕ ↦ P`. No measurability
of the supremum is required: almost sure convergence under `Measure.infinitePi` means that the
exceptional set is contained in a measurable null set.

When the class consists of integrable functions and its `L¹(P)` bracketing numbers
`TauCeti.bracketingNumber 1 P f ε` are finite for every `ε > 0`, the strong law of large numbers
on each bracket yields uniform convergence (`TauCeti.isGlivenkoCantelli_of_bracketingNumber_lt_top`,
van der Vaart Theorem 19.4). Combined with the quantile-grid bracketing bound for half-line
indicators (`TauCeti.bracketingNumber_indicator_Iic_lt_top`), this yields the classical
Glivenko–Cantelli theorem (`TauCeti.isGlivenkoCantelli_indicator_Iic`, van der Vaart Theorem 19.1)
and almost sure convergence of the one-sample Kolmogorov–Smirnov statistic to `0`
(`MeasureTheory.Measure.ae_tendsto_ksStatistic_zero`).

## Main definitions

* `TauCeti.IsGlivenkoCantelli P f`: uniform almost sure convergence of empirical averages to
  expectations along the canonical i.i.d. product measure.

## Main results

* `TauCeti.isGlivenkoCantelli_iff`: unfolding lemma for `TauCeti.IsGlivenkoCantelli`.
* `TauCeti.isGlivenkoCantelli_of_isEmpty`, `TauCeti.IsGlivenkoCantelli.comp`,
  `TauCeti.isGlivenkoCantelli_of_finite`: closure under empty classes, subfamilies and finite
  integrable classes.
* `TauCeti.isGlivenkoCantelli_of_bracketingNumber_lt_top`: every class of integrable functions
  with finite `L¹(P)` bracketing numbers at all positive scales is `P`-Glivenko–Cantelli.
* `TauCeti.isGlivenkoCantelli_indicator_Iic`: the classical Glivenko–Cantelli theorem for the
  half-line indicators `1_{(-∞, t]}` under any real probability measure.
* `MeasureTheory.Measure.ae_tendsto_ksStatistic_zero`: the one-sample Kolmogorov–Smirnov
  statistic converges almost surely to `0`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §19.1–19.2,
  Theorems 19.1 and 19.4, pp. 266, 270.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, Theorem 2.4.1, p. 185.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X T : Type*} [MeasurableSpace X]

/-- The class `f : T → X → ℝ` is `P`-Glivenko–Cantelli: the uniform deviation
`sup_t |n⁻¹ ∑_{i < n} f t (ω i) - ∫ f t dP|`, taken in `ℝ≥0∞`, converges to `0` almost surely
under `Measure.infinitePi fun _ : ℕ ↦ P`. -/
def IsGlivenkoCantelli (P : Measure X) (f : T → X → ℝ) : Prop :=
  ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), Tendsto (fun n : ℕ ↦
    ⨆ t, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f t (ω i) - ∫ y, f t y ∂P|)
    atTop (𝓝 0)

/-- Unfolding lemma for `TauCeti.IsGlivenkoCantelli`. -/
theorem isGlivenkoCantelli_iff {P : Measure X} {f : T → X → ℝ} :
    IsGlivenkoCantelli P f ↔
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), Tendsto (fun n : ℕ ↦
        ⨆ t, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f t (ω i) - ∫ y, f t y ∂P|)
        atTop (𝓝 0) :=
  Iff.rfl

/-- An empty class is Glivenko–Cantelli for every measure. -/
@[simp]
theorem isGlivenkoCantelli_of_isEmpty [IsEmpty T] (P : Measure X) (f : T → X → ℝ) :
    IsGlivenkoCantelli P f :=
  .of_forall fun _ ↦ by simp

/-- Passing to a subfamily or reindexing preserves the Glivenko–Cantelli property. -/
theorem IsGlivenkoCantelli.comp {T' : Type*} {P : Measure X} {f : T → X → ℝ}
    (hf : IsGlivenkoCantelli P f) (g : T' → T) : IsGlivenkoCantelli P (f ∘ g) := by
  filter_upwards [hf] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ ↦ bot_le) fun n ↦
    iSup_comp_le (fun t ↦ ENNReal.ofReal
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f t (ω i) - ∫ y, f t y ∂P|) g

/-- Under a probability measure `P`, every finite class of `P`-integrable functions is
`P`-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_of_finite (P : Measure X) [IsProbabilityMeasure P] [Finite T]
    (f : T → X → ℝ) (hf : ∀ t, Integrable (f t) P) : IsGlivenkoCantelli P f := by
  have hlaw : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ∀ t,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f t (ω i)) atTop
        (𝓝 (∫ y, f t y ∂P)) := by
    rw [ae_all_iff]
    intro t
    simpa only [smul_eq_mul] using TauCeti.Probability.strong_law_ae_infinitePi P (hf t)
  filter_upwards [hlaw] with ω hω
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hfin : ∀ t : T, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f t (ω i) - ∫ y, f t y ∂P| ≤ ε := by
    intro t
    have h0 : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f t (ω i) - ∫ y, f t y ∂P|)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (by simpa only [sub_self, abs_zero] using ((hω t).sub_const (∫ y, f t y ∂P)).abs)
    exact h0.eventually (eventually_le_nhds hε)
  filter_upwards [Filter.eventually_all.2 hfin] with n hn
  exact iSup_le hn

/-- If `lo ≤ g ≤ up` with `lo, up` measurable, `g` integrable and `eLpNorm (up - lo) 1 P < ⊤`,
then `lo` and `up` are integrable and `∫ up - ∫ lo ≤ (eLpNorm (up - lo) 1 P).toReal`. -/
private theorem integrable_bracket_of_le {P : Measure X} {lo up g : X → ℝ}
    (hlo : Measurable lo) (hup : Measurable up) (hlg : lo ≤ g) (hgu : g ≤ up)
    (hg : Integrable g P) (hdiff : eLpNorm (up - lo) 1 P < ⊤) :
    Integrable lo P ∧ Integrable up P ∧
      ∫ y, up y ∂P - ∫ y, lo y ∂P ≤ (eLpNorm (up - lo) 1 P).toReal := by
  have hdiff_int : Integrable (up - lo) P :=
    ⟨(hup.sub hlo).aestronglyMeasurable, by
      rwa [HasFiniteIntegral, ← eLpNorm_one_eq_lintegral_eNorm (hup.sub hlo).aestronglyMeasurable]⟩
  have hlo_int : Integrable lo P :=
    (hg.norm.add hdiff_int).mono' hlo.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Pi.sub_apply]
      exact abs_le.2 ⟨by linarith [hlg x, hgu x, neg_abs_le (g x)],
        by linarith [hlg x, hgu x, le_abs_self (g x)]⟩)
  have hup_int : Integrable up P :=
    (hg.norm.add hdiff_int).mono' hup.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Pi.sub_apply]
      exact abs_le.2 ⟨by linarith [hlg x, hgu x, neg_abs_le (g x)],
        by linarith [hlg x, hgu x, le_abs_self (g x)]⟩)
  refine ⟨hlo_int, hup_int, ?_⟩
  rw [← integral_sub hup_int hlo_int,
    eLpNorm_one_eq_lintegral_eNorm (hup.sub hlo).aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm (hup.sub hlo).aestronglyMeasurable]
  exact integral_mono hdiff_int hdiff_int.norm fun x ↦ le_abs_self _

/-- Pointwise bracket estimate for the uniform deviation: if `lo ≤ g ≤ up` pointwise, then
`|ℙₙ g - P g| ≤ max |ℙₙ up - P up| |ℙₙ lo - P lo| + (P up - P lo)`. -/
private theorem abs_empirical_sub_integral_le_of_bracket {P : Measure X} {lo up g : X → ℝ}
    (hlg : lo ≤ g) (hgu : g ≤ up) (hlo : Integrable lo P) (hup : Integrable up P)
    (hg : Integrable g P) (ω : ℕ → X) (n : ℕ) :
    |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i) - ∫ y, g y ∂P| ≤
      max |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up (ω i) - ∫ y, up y ∂P|
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo (ω i) - ∫ y, lo y ∂P| +
        (∫ y, up y ∂P - ∫ y, lo y ∂P) := by
  have hsum_lo : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo (ω i) ≤
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlg (ω i)) (by positivity)
  have hsum_up : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i) ≤
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up (ω i) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hgu (ω i)) (by positivity)
  have hint_lo : ∫ y, lo y ∂P ≤ ∫ y, g y ∂P := integral_mono hlo hg hlg
  have hint_up : ∫ y, g y ∂P ≤ ∫ y, up y ∂P := integral_mono hg hup hgu
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 : -|(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo (ω i) - ∫ y, lo y ∂P| ≤
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo (ω i) - ∫ y, lo y ∂P := neg_abs_le _
    linarith [le_max_right
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up (ω i) - ∫ y, up y ∂P|
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo (ω i) - ∫ y, lo y ∂P|]
  · have h1 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up (ω i) - ∫ y, up y ∂P ≤
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up (ω i) - ∫ y, up y ∂P| := le_abs_self _
    linarith [le_max_left
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up (ω i) - ∫ y, up y ∂P|
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo (ω i) - ∫ y, lo y ∂P|]

/-- If a finite family of `δ`-brackets covers `f` and the empirical averages of every used bracket
converge along `ω`, then the uniform deviation over `f` is eventually at most `2 * δ`. -/
private theorem eventually_iSup_le_two_mul_of_brackets {P : Measure X} {f : T → X → ℝ}
    (hf : ∀ t, Integrable (f t) P) {N : ℕ} {lo up : Fin N → X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hvalid : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧
      eLpNorm (up j - lo j) 1 P ≤ ENNReal.ofReal δ)
    (hcov : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j) {ω : ℕ → X}
    (hω : ∀ j : Fin N, (∃ t, lo j ≤ f t ∧ f t ≤ up j) →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo j (ω i)) atTop
        (𝓝 (∫ y, lo j y ∂P)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up j (ω i)) atTop
        (𝓝 (∫ y, up j y ∂P))) :
    ∀ᶠ n : ℕ in atTop,
      (⨆ t, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f t (ω i) - ∫ y, f t y ∂P|) ≤
        ENNReal.ofReal (2 * δ) := by
  have hev : ∀ j : Fin N, ∀ᶠ n : ℕ in atTop, (∃ t, lo j ≤ f t ∧ f t ≤ up j) →
      max |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up j (ω i) - ∫ y, up j y ∂P|
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo j (ω i) - ∫ y, lo j y ∂P| ≤ δ := by
    intro j
    by_cases hused : ∃ t, lo j ≤ f t ∧ f t ≤ up j
    · obtain ⟨hlo_t, hup_t⟩ := hω j hused
      have hmax : Tendsto (fun n : ℕ ↦
          max |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up j (ω i) - ∫ y, up j y ∂P|
              |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo j (ω i) - ∫ y, lo j y ∂P|)
          atTop (𝓝 0) := by
        simpa using ((hup_t.sub_const (∫ y, up j y ∂P)).abs).max
          ((hlo_t.sub_const (∫ y, lo j y ∂P)).abs)
      filter_upwards [hmax.eventually (eventually_le_nhds hδ)] with n hn _
      exact hn
    · exact .of_forall fun _ h ↦ (hused h).elim
  filter_upwards [Filter.eventually_all.2 hev] with n hn
  refine iSup_le fun t ↦ ?_
  obtain ⟨j, hlt, htu⟩ := hcov t
  have hdiff : eLpNorm (up j - lo j) 1 P < ⊤ := (hvalid j).2.2.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hlo_int, hup_int, hgap⟩ :=
    integrable_bracket_of_le (hvalid j).1 (hvalid j).2.1 hlt htu (hf t) hdiff
  have hgap' : ∫ y, up j y ∂P - ∫ y, lo j y ∂P ≤ δ :=
    hgap.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvalid j).2.2).trans_eq
      (ENNReal.toReal_ofReal hδ.le))
  refine ENNReal.ofReal_le_ofReal ?_
  calc |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f t (ω i) - ∫ y, f t y ∂P|
      ≤ max |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up j (ω i) - ∫ y, up j y ∂P|
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo j (ω i) - ∫ y, lo j y ∂P| +
          (∫ y, up j y ∂P - ∫ y, lo j y ∂P) :=
        abs_empirical_sub_integral_le_of_bracket hlt htu hlo_int hup_int (hf t) ω n
    _ ≤ δ + δ := add_le_add (hn j ⟨t, hlt, htu⟩) hgap'
    _ = 2 * δ := (two_mul δ).symm

/-- **Glivenko–Cantelli under finite `L¹(P)` bracketing numbers (van der Vaart, Theorem 19.4;
van der Vaart–Wellner, Theorem 2.4.1).** For a probability measure `P`, every class of
`P`-integrable functions whose `L¹(P)` bracketing numbers are finite at all positive scales is
`P`-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_of_bracketingNumber_lt_top (P : Measure X) [IsProbabilityMeasure P]
    (f : T → X → ℝ) (hf : ∀ t, Integrable (f t) P)
    (hbr : ∀ ε > 0, bracketingNumber 1 P f ε < ⊤) : IsGlivenkoCantelli P f := by
  have hstep (m : ℕ) : ∃ (N : ℕ) (lo up : Fin N → X → ℝ),
      (∀ j, Measurable (lo j) ∧ Measurable (up j) ∧
        eLpNorm (up j - lo j) 1 P ≤ ENNReal.ofReal ((m + 1 : ℝ)⁻¹)) ∧
      ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j :=
    bracketingNumber_lt_top_iff.1 (hbr _ (ENNReal.ofReal_pos.2 (by positivity)))
  choose N lo up hvalid hcov using hstep
  have hae (m : ℕ) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ∀ j : Fin (N m),
      (∃ t, lo m j ≤ f t ∧ f t ≤ up m j) →
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lo m j (ω i)) atTop
          (𝓝 (∫ y, lo m j y ∂P)) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, up m j (ω i)) atTop
          (𝓝 (∫ y, up m j y ∂P)) := by
    rw [ae_all_iff]
    intro j
    by_cases hused : ∃ t, lo m j ≤ f t ∧ f t ≤ up m j
    · obtain ⟨t₀, hlt, htu⟩ := hused
      have hdiff : eLpNorm (up m j - lo m j) 1 P < ⊤ :=
        (hvalid m j).2.2.trans_lt ENNReal.ofReal_lt_top
      obtain ⟨hlo_int, hup_int, -⟩ :=
        integrable_bracket_of_le (hvalid m j).1 (hvalid m j).2.1 hlt htu (hf t₀) hdiff
      filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi P hlo_int,
        TauCeti.Probability.strong_law_ae_infinitePi P hup_int] with ω h1 h2 _
      exact ⟨by simpa only [smul_eq_mul] using h1, by simpa only [smul_eq_mul] using h2⟩
    · exact .of_forall fun _ h ↦ (hused h).elim
  filter_upwards [ae_all_iff.2 hae] with ω hω
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (2 * δ) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨1, zero_lt_one, le_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' hεtop), ?_⟩
      rw [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hεtop]
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos
  have hvalid' (j : Fin (N m)) : Measurable (lo m j) ∧ Measurable (up m j) ∧
      eLpNorm (up m j - lo m j) 1 P ≤ ENNReal.ofReal δ :=
    ⟨(hvalid m j).1, (hvalid m j).2.1, (hvalid m j).2.2.trans
      (ENNReal.ofReal_le_ofReal (by rw [← one_div]; exact hm.le))⟩
  filter_upwards [eventually_iSup_le_two_mul_of_brackets hf hδpos hvalid' (hcov m) (hω m)]
    with n hn
  exact hn.trans hδle

/-- **The classical Glivenko–Cantelli theorem (van der Vaart, Theorem 19.1).** For every
probability measure `P` on `ℝ`, the half-line indicators `1_{(-∞, t]}` form a
`P`-Glivenko–Cantelli class. -/
theorem isGlivenkoCantelli_indicator_Iic (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsGlivenkoCantelli P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P _
    (fun _ ↦ (integrable_const (1 : ℝ)).indicator measurableSet_Iic)
    (fun _ hε ↦ bracketingNumber_indicator_Iic_lt_top P ENNReal.one_ne_top hε)

end TauCeti

namespace MeasureTheory.Measure

/-- **Classical Glivenko–Cantelli theorem for the Kolmogorov–Smirnov statistic.** For every
probability measure `P` on `ℝ`, the one-sample Kolmogorov–Smirnov statistic of the first `n`
coordinates converges to `0` almost surely under `Measure.infinitePi fun _ : ℕ ↦ P`. -/
theorem ae_tendsto_ksStatistic_zero (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P),
      Tendsto (fun n : ℕ ↦ P.ksStatistic (fun i : Fin n ↦ ω i)) atTop (𝓝 0) := by
  filter_upwards [TauCeti.isGlivenkoCantelli_indicator_Iic P] with ω hω
  have hreal : Tendsto (fun n : ℕ ↦
      (⨆ t : ℝ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Iic t).indicator (fun _ ↦ (1 : ℝ)) (ω i) -
        ∫ y, (Iic t).indicator (fun _ ↦ (1 : ℝ)) y ∂P|).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
  refine hreal.congr fun n ↦ ?_
  have heq (t : ℝ) : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (Iic t).indicator (fun _ ↦ (1 : ℝ)) (ω i) -
      ∫ y, (Iic t).indicator (fun _ ↦ (1 : ℝ)) y ∂P =
      TauCeti.empiricalCdf (fun i : Fin n ↦ ω i) t - cdf P t := by
    rw [show (fun _ : ℝ ↦ (1 : ℝ)) = (1 : ℝ → ℝ) from rfl, P.integral_indicator_Iic_one_eq_cdf,
      TauCeti.empiricalCdf_eq_finiteMean, TauCeti.finiteMean_eq_inv_smul_sum,
      Fin.sum_univ_eq_sum_range (f := fun i ↦ (Iic t).indicator 1 (ω i))]
    simp [smul_eq_mul]
  simp_rw [heq]
  have hle : (⨆ t : ℝ, ENNReal.ofReal |TauCeti.empiricalCdf (fun i : Fin n ↦ ω i) t - cdf P t|) ≤
      ENNReal.ofReal (P.ksStatistic (fun i : Fin n ↦ ω i)) :=
    iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (P.abs_empiricalCdf_sub_cdf_le_ksStatistic _ t)
  refine le_antisymm (ENNReal.toReal_le_of_le_ofReal (P.ksStatistic_nonneg _) hle) ?_
  rw [P.ksStatistic_le_iff]
  intro t
  have hne : (⨆ t : ℝ, ENNReal.ofReal
      |TauCeti.empiricalCdf (fun i : Fin n ↦ ω i) t - cdf P t|) ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
    ((le_iSup (fun t : ℝ ↦ ENNReal.ofReal
      |TauCeti.empiricalCdf (fun i : Fin n ↦ ω i) t - cdf P t|) t).trans_eq
      (ENNReal.ofReal_toReal hne).symm)

end MeasureTheory.Measure
