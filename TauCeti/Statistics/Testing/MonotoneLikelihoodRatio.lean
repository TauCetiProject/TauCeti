/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Statistics.Testing.NeymanPearson.Basic
import TauCeti.Statistics.Testing.Threshold

/-!
# Monotone likelihood ratio: the Karlin–Rubin theorem

A family of laws `P θ`, indexed by a linearly ordered type `Θ`, with densities `f θ` with
respect to `μ` has a **monotone likelihood ratio** in a statistic `T` when every ratio `f b / f
a` with `a < b` is a nondecreasing function of `T`. For such a family with positive densities,
the threshold tests in `T` are the optimal tests of one-sided hypotheses (Schervish, *Theory of
Statistics*, Def. 4.51, p. 239, Thm. 4.56, pp. 240–241, and Thm. 4.68, p. 244; Casella–Berger,
*Statistical Inference*, Thm. 8.3.17, p. 317).

## Main results

* `TauCeti.integral_sub_mul_integral_le_of_monotone_likelihood_ratio`: the Neyman–Pearson
  inequality `∫ ψ dPb - k ∫ ψ dPa ≤ ∫ φ dPb - k ∫ φ dPa` of a threshold function `φ` in `T`.
* `TauCeti.integral_le_integral_thresholdTest_of_monotone_likelihood_ratio` and
  `TauCeti.integral_thresholdTest_le_of_monotone_likelihood_ratio`: the two Neyman–Pearson
  comparisons of a threshold function in `T`, with any boundary weight `γ`, with an arbitrary
  statistical test.
* `TauCeti.isUniformlyMostPowerfulTest_of_monotone_likelihood_ratio`: the **Karlin–Rubin
  theorem**: the threshold test of size `α` at `θ₀` is uniformly most powerful of level `α` for
  `θ ≤ θ₀` against `θ > θ₀`, and its power function is nondecreasing.
* `TauCeti.exists_thresholdTest_testPower_comparison`: in a family of finite laws, every test is
  matched by a threshold test in `T`, with a threshold in `EReal`, of no larger power below
  `θ₀`, the same power at `θ₀` and no smaller power above `θ₀`.
* `TauCeti.exists_one_sided_test_risk_le`: **essential completeness** of the one-sided tests for
  a loss of rejecting minus accepting that is positive below `θ₀` and negative above.

The densities and likelihood ratios are only required almost everywhere with respect to `μ`.

The proofs are adapted from lean-CKSD (<https://github.com/bjbraams/lean-CKSD>),
`CKSD/Inference/NeymanPearson.lean` and `CKSD/Inference/Testing.lean`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {X S : Type*} [MeasurableSpace X]

/-! ### The two Neyman–Pearson comparisons -/

variable [LinearOrder S]

/-- **The Neyman–Pearson inequality of a threshold function.** Let `Pa`, `Pb` be finite measures
with densities `fa`, `fb` with respect to `μ`, with `fa` positive and `fb / fa = r ∘ T` for a
nondecreasing `r`, `μ`-almost everywhere, and let `k = max (r c) 0`. For every boundary weight
`γ` for which the threshold function `φ = thresholdTest T c γ` is almost everywhere strongly
measurable and every test `ψ`, `∫ ψ dPb - k ∫ ψ dPa ≤ ∫ φ dPb - k ∫ φ dPa`. -/
theorem integral_sub_mul_integral_le_of_monotone_likelihood_ratio
    {μ Pa Pb : Measure X} [IsFiniteMeasure Pa] [IsFiniteMeasure Pb] {fa fb : X → ℝ}
    (ha : HasDensity Pa μ fa) (hb : HasDensity Pb μ fb) (hpos : ∀ᵐ x ∂μ, 0 < fa x)
    {T : X → S} {r : S → ℝ} (hr : Monotone r) (hratio : ∀ᵐ x ∂μ, fb x / fa x = r (T x))
    {c : S} {γ : ℝ} (hφ : AEStronglyMeasurable (thresholdTest T c γ) μ) {ψ : X → ℝ}
    (hψ : IsStatisticalTest ψ) :
    ∫ x, ψ x ∂Pb - max (r c) 0 * ∫ x, ψ x ∂Pa ≤
      ∫ x, thresholdTest T c γ x ∂Pb - max (r c) 0 * ∫ x, thresholdTest T c γ x ∂Pa := by
  set φ := thresholdTest T c γ with hφ_def
  have hbd (x : X) : ‖φ x‖ ≤ max 1 |γ| := by
    rcases lt_trichotomy (T x) c with h | h | h <;> simp [hφ_def, h]
  have hφi {P : Measure X} [IsFiniteMeasure P] (hP : P ≪ μ) : Integrable φ P :=
    .of_bound (hφ.mono_ac hP) _ (ae_of_all _ hbd)
  -- both differences of integrals are integrals of `(φ - ψ) * f` against `μ`
  have hdiff {P : Measure X} [IsFiniteMeasure P] {f : X → ℝ} (h : HasDensity P μ f) :
      ∫ x, φ x ∂P - ∫ x, ψ x ∂P = ∫ x, (φ x - ψ x) * f x ∂μ := by
    rw [← integral_sub (hφi h.absolutelyContinuous) (hψ.integrable P), h.integral_mul_eq]
  have hint {P : Measure X} [IsFiniteMeasure P] {f : X → ℝ} (h : HasDensity P μ f) :
      Integrable (fun x ↦ (φ x - ψ x) * f x) μ := by
    simpa only [smul_eq_mul, mul_comm, Pi.sub_apply] using
      h.integrable_iff.1 ((hφi h.absolutelyContinuous).sub (hψ.integrable P))
  rw [← sub_nonneg, show ∀ a b c d k : ℝ, c - k * d - (a - k * b) = (c - a) - k * (d - b) by
    intros; ring, hdiff ha, hdiff hb, ← integral_const_mul, ← integral_sub (hint hb)
    ((hint ha).const_mul _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hpos, hratio, hb.ae_nonneg] with x hx hrx hbx
  rw [Pi.zero_apply, show (φ x - ψ x) * fb x - max (r c) 0 * ((φ x - ψ x) * fa x) =
    (φ x - ψ x) * (fb x - max (r c) 0 * fa x) by ring]
  refine sub_mul_sub_nonneg_of_lt_imp (hψ.nonneg x) (hψ.le_one x) ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₁ : max (r c) 0 < r (T x) := by rwa [← hrx, lt_div_iff₀ hx]
    exact thresholdTest_of_lt (hr.reflect_lt ((le_max_left _ _).trans_lt h₁)) γ
  · have h₁ : r (T x) < max (r c) 0 := by rwa [← hrx, div_lt_iff₀ hx]
    have h₀ : 0 ≤ r (T x) := hrx ▸ div_nonneg hbx hx.le
    exact thresholdTest_of_gt (hr.reflect_lt ((lt_max_iff.mp h₁).resolve_right (not_lt_of_ge h₀))) γ

/-- A threshold function that is not almost everywhere strongly measurable with respect to `μ`
is nonnegative `Pb`-almost everywhere when `Pb` has density `fb` with respect to `μ`, `fa` is
positive `μ`-almost everywhere with `fb / fa = r ∘ T` for a nondecreasing `r`, `μ`-almost
everywhere, and the threshold function is almost everywhere strongly measurable with respect to
`Pb`. -/
private theorem ae_nonneg_thresholdTest_of_not_aestronglyMeasurable {μ Pb : Measure X}
    {fa fb : X → ℝ} (hb : HasDensity Pb μ fb) (hpos : ∀ᵐ x ∂μ, 0 < fa x) {T : X → S}
    {r : S → ℝ} (hr : Monotone r) (hratio : ∀ᵐ x ∂μ, fb x / fa x = r (T x)) {c : S} {γ : ℝ}
    (hφ : ¬AEStronglyMeasurable (thresholdTest T c γ) μ)
    (hφb : AEStronglyMeasurable (thresholdTest T c γ) Pb) :
    0 ≤ᵐ[Pb] thresholdTest T c γ := by
  rcases le_or_gt (r c) 0 with hrc | hrc
  · -- every observation of positive density exceeds the threshold
    filter_upwards [hb.ae_pos, hb.absolutelyContinuous hpos, hb.absolutelyContinuous hratio]
      with x hbx hx hrx
    rw [thresholdTest_of_lt (hr.reflect_lt (hrc.trans_lt (hrx ▸ div_pos hbx hx))) γ]
    exact zero_le_one
  · -- the threshold function vanishes where `fb = 0`, so it is `μ`-measurable: a contradiction
    refine absurd ⟨{x | 0 < fb x}.indicator (hφb.mk _),
      hφb.stronglyMeasurable_mk.indicator (measurableSet_lt measurable_const hb.measurable),
      ?_⟩ hφ
    have hmk : ∀ᵐ x ∂μ, 0 < fb x → thresholdTest T c γ x = hφb.mk _ x := by
      rw [ae_iff]
      convert hb.measure_apply_eq_zero_iff.1 (ae_iff.1 hφb.ae_eq_mk) using 2
      ext x
      simp
    filter_upwards [hmk, hratio, hb.ae_nonneg] with x hx hrx (hbx : 0 ≤ fb x)
    rcases hbx.lt_or_eq with hbx | hbx
    · simp [indicator_of_mem (show x ∈ {x | 0 < fb x} from hbx), hx hbx]
    · rw [← hbx, zero_div] at hrx
      simp [← hbx, thresholdTest_of_gt (hr.reflect_lt (hrx ▸ hrc)) γ]

/-- **The Neyman–Pearson step of the Karlin–Rubin theorem.** Let `Pa`, `Pb` be finite measures
with densities `fa`, `fb` with respect to `μ`, with `fa` positive and `fb / fa = r ∘ T` for a
nondecreasing `r`, `μ`-almost everywhere. Then the threshold function `thresholdTest T c γ`, for
any `γ`, is at least as powerful under `Pb` as every test whose integral under `Pa` does not
exceed its own. -/
theorem integral_le_integral_thresholdTest_of_monotone_likelihood_ratio
    {μ Pa Pb : Measure X} [IsFiniteMeasure Pa] [IsFiniteMeasure Pb] {fa fb : X → ℝ}
    (ha : HasDensity Pa μ fa) (hb : HasDensity Pb μ fb) (hpos : ∀ᵐ x ∂μ, 0 < fa x)
    {T : X → S} {r : S → ℝ} (hr : Monotone r) (hratio : ∀ᵐ x ∂μ, fb x / fa x = r (T x))
    {c : S} {γ : ℝ} {ψ : X → ℝ} (hψ : IsStatisticalTest ψ)
    (hle : ∫ x, ψ x ∂Pa ≤ ∫ x, thresholdTest T c γ x ∂Pa) :
    ∫ x, ψ x ∂Pb ≤ ∫ x, thresholdTest T c γ x ∂Pb := by
  by_cases hφ : AEStronglyMeasurable (thresholdTest T c γ) μ
  · have key := integral_sub_mul_integral_le_of_monotone_likelihood_ratio ha hb hpos hr hratio
      hφ hψ
    nlinarith [mul_le_mul_of_nonneg_left hle (le_max_right (r c) 0)]
  · -- the integral under `Pa` is the junk value `0`, so `ψ` vanishes
    rw [integral_non_aestronglyMeasurable fun h ↦
      hφ (h.mono_ac (ha.absolutelyContinuous' hpos))] at hle
    rw [ha.integral_eq_zero_of_integral_eq_zero hpos hb.absolutelyContinuous
      (ae_of_all _ hψ.nonneg) (hψ.integrable _) (le_antisymm hle (integral_nonneg hψ.nonneg))]
    by_cases hφb : AEStronglyMeasurable (thresholdTest T c γ) Pb
    · exact integral_nonneg_of_ae
        (ae_nonneg_thresholdTest_of_not_aestronglyMeasurable hb hpos hr hratio hφ hφb)
    · rw [integral_non_aestronglyMeasurable hφb]

/-- **The reversed Neyman–Pearson step of the Karlin–Rubin theorem.** Let `Pa`, `Pb` be finite
measures with densities `fa`, `fb` with respect to `μ`, both positive, with `fb / fa = r ∘ T` for
a nondecreasing `r`, `μ`-almost everywhere. A threshold function `thresholdTest T c γ`, for any
`γ`, whose integral under `Pb` is at most that of a test `ψ` also has integral at most that of
`ψ` under `Pa`. -/
theorem integral_thresholdTest_le_of_monotone_likelihood_ratio
    {μ Pa Pb : Measure X} [IsFiniteMeasure Pa] [IsFiniteMeasure Pb] {fa fb : X → ℝ}
    (ha : HasDensity Pa μ fa) (hb : HasDensity Pb μ fb) (hposa : ∀ᵐ x ∂μ, 0 < fa x)
    (hposb : ∀ᵐ x ∂μ, 0 < fb x) {T : X → S} {r : S → ℝ} (hr : Monotone r)
    (hratio : ∀ᵐ x ∂μ, fb x / fa x = r (T x)) {c : S} {γ : ℝ} {ψ : X → ℝ}
    (hψ : IsStatisticalTest ψ) (hle : ∫ x, thresholdTest T c γ x ∂Pb ≤ ∫ x, ψ x ∂Pb) :
    ∫ x, thresholdTest T c γ x ∂Pa ≤ ∫ x, ψ x ∂Pa := by
  rcases lt_or_ge 0 (r c) with hrc | hrc
  · by_cases hφ : AEStronglyMeasurable (thresholdTest T c γ) μ
    · have key := integral_sub_mul_integral_le_of_monotone_likelihood_ratio ha hb hposa hr
        hratio hφ hψ
      rw [max_eq_left hrc.le] at key
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_left h hrc]
    · -- the integral under `Pa` is the junk value `0`
      rw [integral_non_aestronglyMeasurable fun h ↦
        hφ (h.mono_ac (ha.absolutelyContinuous' hposa))]
      exact integral_nonneg hψ.nonneg
  · -- every observation exceeds the threshold, so the threshold test is `1` almost everywhere
    have hall : ∀ᵐ x ∂μ, thresholdTest T c γ x = 1 := by
      filter_upwards [hposa, hposb, hratio] with x hxa hxb hrx
      exact thresholdTest_of_lt (hr.reflect_lt (hrc.trans_lt (hrx ▸ div_pos hxb hxa))) γ
    have hone (P : Measure X) [IsFiniteMeasure P] (hP : P ≪ μ) :
        ∫ x, thresholdTest T c γ x ∂P = P.real univ := by
      rw [integral_congr_ae (hP.ae_le hall)]
      simp
    rw [hone Pb hb.absolutelyContinuous] at hle
    have hupper : ∫ x, ψ x ∂Pb ≤ Pb.real univ := by
      simpa using (integral_mono (hψ.integrable Pb) (integrable_const 1) hψ.le_one)
    rw [hone Pa ha.absolutelyContinuous,
      hb.integral_eq_measureReal_univ_of_integral_eq hposb ha.absolutelyContinuous
        (ae_of_all _ hψ.le_one) (le_antisymm hupper hle)]

/-! ### The Karlin–Rubin theorem and essential completeness -/

variable {Θ : Type*} [LinearOrder Θ]

/-- **The Karlin–Rubin theorem.** In a family of probability laws `P θ` with densities `f θ` with
respect to `μ`, positive `μ`-almost everywhere, and with a monotone likelihood ratio in a
measurable statistic `T` (for `a < b`, `f b / f a = r ∘ T` almost everywhere for a nondecreasing
`r`), the threshold test `thresholdTest T c γ` of size `α` at `θ₀` is uniformly most powerful of
level `α` for `θ ≤ θ₀` against `θ > θ₀`, and its power function is nondecreasing. -/
theorem isUniformlyMostPowerfulTest_of_monotone_likelihood_ratio [TopologicalSpace S]
    [OrderClosedTopology S] [MeasurableSpace S] [OpensMeasurableSpace S] (P : Θ → Measure X)
    (μ : Measure X) [∀ θ, IsProbabilityMeasure (P θ)] (f : Θ → X → ℝ)
    (hf : ∀ θ, HasDensity (P θ) μ (f θ)) (hpos : ∀ θ, ∀ᵐ x ∂μ, 0 < f θ x) (T : X → S)
    (hT : Measurable T)
    (hmlr : ∀ a b, a < b → ∃ r : S → ℝ, Monotone r ∧ ∀ᵐ x ∂μ, f b x / f a x = r (T x))
    (θ₀ : Θ) (c : S) (γ α : ℝ) (hγ : γ ∈ Icc 0 1)
    (hsize : ∫ x, thresholdTest T c γ x ∂P θ₀ = α) :
    IsUniformlyMostPowerfulTest P (Iic θ₀) (Ioi θ₀) α (thresholdTest T c γ) ∧
      Monotone (testPower P (thresholdTest T c γ)) := by
  have hφ := isStatisticalTest_thresholdTest hT c hγ
  have step (a b : Θ) (hab : a < b) (ψ : X → ℝ) (hψ : IsStatisticalTest ψ)
      (hle : testPower P ψ a ≤ testPower P (thresholdTest T c γ) a) :
      testPower P ψ b ≤ testPower P (thresholdTest T c γ) b := by
    obtain ⟨r, hr, hratio⟩ := hmlr a b hab
    rw [testPower_def, testPower_def] at hle ⊢
    exact integral_le_integral_thresholdTest_of_monotone_likelihood_ratio (hf a) (hf b)
      (hpos a) hr hratio hψ hle
  -- the power is nondecreasing: compare with the constant test of the same size at `a`
  have hmono : Monotone (testPower P (thresholdTest T c γ)) := fun a b hab ↦ by
    rcases hab.lt_or_eq with hab | rfl
    · simpa [testPower_def] using step a b hab _
        (.const (hφ.integral_mem_Icc (P a))) (by simp [testPower_def])
    · exact le_rfl
  have hθ₀ : testPower P (thresholdTest T c γ) θ₀ = α := (testPower_def _ _ _).trans hsize
  refine ⟨.mk (.mk hφ fun θ hθ ↦ hθ₀ ▸ hmono hθ) fun ψ hψ θ hθ ↦ ?_, hmono⟩
  exact step θ₀ θ hθ ψ hψ.isStatisticalTest ((hψ.testPower_le (mem_Iic.2 le_rfl)).trans hθ₀.ge)

/-- The case of probability laws of `TauCeti.exists_thresholdTest_testPower_comparison`. -/
private theorem exists_thresholdTest_testPower_comparison_of_isProbabilityMeasure
    (P : Θ → Measure X) (μ : Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] (f : Θ → X → ℝ) (hf : ∀ θ, HasDensity (P θ) μ (f θ))
    (hpos : ∀ θ, ∀ᵐ x ∂μ, 0 < f θ x) (T : X → ℝ) (hT : Measurable T)
    (hmlr : ∀ a b, a < b → ∃ r : ℝ → ℝ, Monotone r ∧ ∀ᵐ x ∂μ, f b x / f a x = r (T x))
    (θ₀ : Θ) (ψ : X → ℝ) (hψ : IsStatisticalTest ψ) :
    ∃ c : EReal, ∃ γ ∈ Icc (0 : ℝ) 1,
      (∀ θ < θ₀, testPower P (thresholdTest (fun x ↦ (T x : EReal)) c γ) θ ≤ testPower P ψ θ) ∧
      testPower P (thresholdTest (fun x ↦ (T x : EReal)) c γ) θ₀ = testPower P ψ θ₀ ∧
      ∀ θ > θ₀, testPower P ψ θ ≤ testPower P (thresholdTest (fun x ↦ (T x : EReal)) c γ) θ := by
  have hb := hψ.integral_mem_Icc (P θ₀)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  simp only [testPower_def]
  rcases hb.1.lt_or_eq with hb₀ | hb₀
  · rcases hb.2.lt_or_eq with hb₁ | hb₁
    · -- a real threshold of the same size at `θ₀`, compared by the two Neyman–Pearson steps
      obtain ⟨γ, hγ, hsize⟩ := exists_integral_thresholdTest_quantile_eq (P := P θ₀)
        hT.aemeasurable ⟨hb₀, hb₁⟩
      set c := ((P θ₀).map T).quantile (1 - ∫ x, ψ x ∂P θ₀)
      have hreal : thresholdTest (fun x ↦ (T x : EReal)) (c : EReal) γ = thresholdTest T c γ := by
        funext x
        simp only [thresholdTest_apply, EReal.coe_lt_coe_iff, EReal.coe_eq_coe_iff]
      refine ⟨c, γ, hγ, fun θ hθ ↦ ?_, by rw [hreal, hsize], fun θ hθ ↦ ?_⟩ <;> rw [hreal]
      · obtain ⟨r, hr, hratio⟩ := hmlr θ θ₀ hθ
        exact integral_thresholdTest_le_of_monotone_likelihood_ratio (hf θ) (hf θ₀) (hpos θ)
          (hpos θ₀) hr hratio hψ hsize.le
      · obtain ⟨r, hr, hratio⟩ := hmlr θ₀ θ hθ
        exact integral_le_integral_thresholdTest_of_monotone_likelihood_ratio (hf θ₀) (hf θ)
          (hpos θ₀) hr hratio hψ hsize.ge
    · -- size one: always reject; `1 - ψ` vanishes under `P θ₀`, hence under every `P θ`
      have h1 (θ : Θ) : ∫ x, thresholdTest (fun x ↦ (T x : EReal)) ⊥ 0 x ∂P θ = 1 := by
        simp [EReal.bot_lt_coe]
      refine ⟨⊥, 0, h01, fun θ _ ↦ ?_, by rw [h1, hb₁],
        fun θ _ ↦ by rw [h1]; exact (hψ.integral_mem_Icc _).2⟩
      rw [h1, (hf θ₀).integral_eq_measureReal_univ_of_integral_eq (hpos θ₀)
        (hf θ).absolutelyContinuous (ae_of_all _ hψ.le_one) (by simpa using hb₁),
        probReal_univ]
  · -- size zero: never reject; `ψ` vanishes under `P θ₀`, hence under every `P θ`
    have h0 (θ : Θ) : ∫ x, thresholdTest (fun x ↦ (T x : EReal)) ⊤ 0 x ∂P θ = 0 := by
      simp
    refine ⟨⊤, 0, h01, fun θ _ ↦ by rw [h0]; exact (hψ.integral_mem_Icc _).1, by rw [h0, hb₀],
      fun θ _ ↦ ?_⟩
    rw [h0, (hf θ₀).integral_eq_zero_of_integral_eq_zero (hpos θ₀) (hf θ).absolutelyContinuous
      (ae_of_all _ hψ.nonneg) (hψ.integrable _) hb₀.symm]

/-- **One-sided threshold tests match every test.** In a family of finite laws with densities
positive almost everywhere and a monotone likelihood ratio in a measurable real statistic `T`,
every test `ψ` is matched by a threshold test in `T`, with a threshold `c` in `EReal` and
`γ ∈ [0, 1]`, of no larger power below `θ₀`, the same power at `θ₀` and no smaller power above
`θ₀`. -/
theorem exists_thresholdTest_testPower_comparison (P : Θ → Measure X) (μ : Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] (f : Θ → X → ℝ) (hf : ∀ θ, HasDensity (P θ) μ (f θ))
    (hpos : ∀ θ, ∀ᵐ x ∂μ, 0 < f θ x) (T : X → ℝ) (hT : Measurable T)
    (hmlr : ∀ a b, a < b → ∃ r : ℝ → ℝ, Monotone r ∧ ∀ᵐ x ∂μ, f b x / f a x = r (T x))
    (θ₀ : Θ) (ψ : X → ℝ) (hψ : IsStatisticalTest ψ) :
    ∃ c : EReal, ∃ γ ∈ Icc (0 : ℝ) 1,
      (∀ θ < θ₀, testPower P (thresholdTest (fun x ↦ (T x : EReal)) c γ) θ ≤ testPower P ψ θ) ∧
      testPower P (thresholdTest (fun x ↦ (T x : EReal)) c γ) θ₀ = testPower P ψ θ₀ ∧
      ∀ θ > θ₀, testPower P ψ θ ≤ testPower P (thresholdTest (fun x ↦ (T x : EReal)) c γ) θ := by
  by_cases hμ : μ = 0
  · -- every law vanishes, and so does every power
    have hP (θ : Θ) : P θ = 0 :=
      Measure.measure_univ_eq_zero.1 ((hf θ).absolutelyContinuous (by simp [hμ]))
    exact ⟨⊤, 0, ⟨le_rfl, zero_le_one⟩, by simp [testPower_def, hP]⟩
  -- otherwise every law has positive mass: normalize the laws to probabilities
  have hm (θ : Θ) : P θ univ ≠ 0 := fun h ↦
    hμ (Measure.measure_univ_eq_zero.1 ((hf θ).absolutelyContinuous' (hpos θ) h))
  have hk (θ : Θ) : 0 < ((P θ univ)⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (ENNReal.inv_ne_top.2 (hm θ))
  have : ∀ θ, IsProbabilityMeasure ((P θ univ)⁻¹ • P θ) := fun θ ↦
    ⟨by simp [ENNReal.inv_mul_cancel (hm θ) (measure_ne_top _ _)]⟩
  have hpow (φ : X → ℝ) (θ : Θ) :
      testPower P φ θ = (P θ).real univ * testPower (fun θ ↦ (P θ univ)⁻¹ • P θ) φ θ := by
    rw [testPower_def, testPower_def, integral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.toReal_inv, measureReal_def,
      mul_inv_cancel₀ (ENNReal.toReal_pos (hm θ) (measure_ne_top _ _)).ne', one_mul]
  obtain ⟨c, γ, hγ, hlo, heq, hhi⟩ :=
    exists_thresholdTest_testPower_comparison_of_isProbabilityMeasure _ μ
      (fun θ x ↦ ((P θ univ)⁻¹).toReal * f θ x)
      (fun θ ↦ (hf θ).smul (ENNReal.inv_ne_top.2 (hm θ)))
      (fun θ ↦ (hpos θ).mono fun x hx ↦ mul_pos (hk θ) hx) T hT
      (fun a b hab ↦ by
        obtain ⟨r, hr, hratio⟩ := hmlr a b hab
        exact ⟨fun s ↦ ((P b univ)⁻¹).toReal / ((P a univ)⁻¹).toReal * r s,
          hr.const_mul (div_pos (hk b) (hk a)).le,
          hratio.mono fun x hx ↦ by rw [mul_div_mul_comm, hx]⟩) θ₀ ψ hψ
  refine ⟨c, γ, hγ, fun θ hθ ↦ ?_, by rw [hpow, hpow, heq], fun θ hθ ↦ ?_⟩ <;> rw [hpow, hpow]
  · exact mul_le_mul_of_nonneg_left (hlo θ hθ) measureReal_nonneg
  · exact mul_le_mul_of_nonneg_left (hhi θ hθ) measureReal_nonneg

/-- **Essential completeness of the one-sided tests.** In a family of finite laws with densities
positive almost everywhere and a monotone likelihood ratio in a measurable real statistic `T`,
consider a loss `L θ` of rejecting minus accepting that is positive below `θ₀` and
negative above `θ₀`. For every test `ψ`, there is a single threshold test in `T`, with a
threshold `c` in `EReal` and `γ ∈ [0, 1]`, such that for every `θ`,
`L θ · power(threshold test) ≤ L θ · power(ψ)`. -/
theorem exists_one_sided_test_risk_le (P : Θ → Measure X) (μ : Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] (f : Θ → X → ℝ) (hf : ∀ θ, HasDensity (P θ) μ (f θ))
    (hpos : ∀ θ, ∀ᵐ x ∂μ, 0 < f θ x) (T : X → ℝ) (hT : Measurable T)
    (hmlr : ∀ a b, a < b → ∃ r : ℝ → ℝ, Monotone r ∧ ∀ᵐ x ∂μ, f b x / f a x = r (T x))
    (θ₀ : Θ) (L : Θ → ℝ) (hLlt : ∀ θ < θ₀, 0 < L θ) (hLgt : ∀ θ > θ₀, L θ < 0)
    (ψ : X → ℝ) (hψ : IsStatisticalTest ψ) :
    ∃ c : EReal, ∃ γ ∈ Icc (0 : ℝ) 1, ∀ θ,
      L θ * testPower P (thresholdTest (fun x ↦ (T x : EReal)) c γ) θ ≤
        L θ * testPower P ψ θ := by
  obtain ⟨c, γ, hγ, hlo, heq, hhi⟩ :=
    exists_thresholdTest_testPower_comparison P μ f hf hpos T hT hmlr θ₀ ψ hψ
  refine ⟨c, γ, hγ, fun θ ↦ ?_⟩
  rcases lt_trichotomy θ θ₀ with h | rfl | h
  · exact mul_le_mul_of_nonneg_left (hlo θ h) (hLlt θ h).le
  · rw [heq]
  · exact mul_le_mul_of_nonpos_left (hhi θ h) (hLgt θ h).le

end TauCeti
