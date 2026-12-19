/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.WeakLaw
import TauCeti.MeasureTheory.Integral.TruncatedLog
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Wald's consistency theorem for maximum likelihood

Let `Θ` be a compact metric space of parameters and `p θ` positive measurable densities with
respect to a measure `ν` on `X`, each of total mass at most `1`, identifiable (distinct parameters
give distinct laws `ν.withDensity (p θ)`), with `θ ↦ log p θ x` upper semicontinuous for
`ν`-almost every `x`. Suppose that every `θ` has an `r₀ > 0` such that for every ball `U` about
`θ` of radius at most `r₀` the supremum `sup_{θ' ∈ U} log (p θ' / p θ₀)` is measurable and has
integrable positive part under the true law `P₀ = ν.withDensity (p θ₀)`. If the estimators
`θhat n` of samples `x` of size `n` nearly maximize the log-likelihood,
`∑ᵢ log p θ₀ (xᵢ) ≤ ∑ᵢ log p (θhat n x) (xᵢ) + R n x` with `R n / n → 0` in probability, then
`θhat n → θ₀` in probability under the i.i.d. laws `Measure.pi fun _ : Fin n ↦ P₀`
(`TauCeti.tendstoInProbability_mle_of_isCompact`). No measurability of `θhat n` or `R n` is
needed: convergence in probability is measured by the outer measure.

The supremum over a ball is the real supremum, whose junk value `0` on families unbounded above
never enters: upper semicontinuity on the compact `Θ` bounds `θ ↦ log p θ x` above for almost
every `x`. Its positive part is computed in `ℝ≥0∞` so that its integrability is a genuine
condition.

The proof follows Wald. For `θ ≠ θ₀`, the information inequality in the truncated form
`MeasureTheory.Integrable.integral_max_log_neg_one_lt_zero` gives
`∫ max (log (p θ / p θ₀)) (-1) dP₀ < 0`; this needs no integrability of `log p θ` or `log p θ₀`.
Upper semicontinuity and monotone convergence carry the strict inequality to the supremum over a
small ball about `θ`. Finitely many such balls cover the compact set `{θ | ε ≤ dist θ θ₀}`, and
the weak law of large numbers `TauCeti.tendstoInProbability_sampleMean_pi` applied to the
finitely many majorants shows that the likelihood ratio on each ball is eventually too small for
`θhat n` to lie there. If `P₀` has mass less than `1`, the laws `Measure.pi fun _ : Fin n ↦ P₀`
have total mass tending to `0` and the conclusion holds trivially.

## Main results

* `TauCeti.tendstoInProbability_mle_of_isCompact`: Wald's consistency theorem.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §5.2,
  Theorem 5.14, p. 48.
* A. Wald, Note on the consistency of the maximum likelihood estimate, *Ann. Math. Statist.* 20
  (1949), 595–601.

The local bracketing argument adapts `CKSD.exists_ball_measurable_dominating_integral_lt` and the
covering argument of `CKSD.tendstoInMeasure_mle_of_compact` from B. Braams, `lean-CKSD`,
`CKSD/Asymptotics/MEstimation/Consistency.lean` <https://github.com/bjbraams/lean-CKSD>, which
treats continuous densities with an integrable envelope on a fixed probability space.
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped Topology ENNReal

namespace TauCeti

variable {X Θ : Type*} [MeasurableSpace X] {ν : Measure X} {p : Θ → X → ℝ} {θ₀ θ : Θ}

/-- The truncated log-likelihood ratio `max (log (p θ / p θ₀)) (-1)` of a positive density `p θ`
of mass at most `1` against a positive density `p θ₀` of a probability measure `P₀` is
`P₀`-integrable and, if the two laws differ, has negative `P₀`-integral. -/
private theorem integrable_and_integral_max_log_sub_lt_zero (hm : Measurable (p θ))
    (hm₀ : Measurable (p θ₀)) (hpos : ∀ x, 0 < p θ x) (hpos₀ : ∀ x, 0 < p θ₀ x)
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) univ ≤ 1)
    (hne : ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) ≠
      ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) :
    Integrable (fun x ↦ max (Real.log (p θ x) - Real.log (p θ₀ x)) (-1))
        (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) ∧
      ∫ x, max (Real.log (p θ x) - Real.log (p θ₀ x)) (-1)
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) < 0 := by
  set P₀ := ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x) with hP₀
  have hm' : Measurable fun x ↦ ENNReal.ofReal (p θ₀ x) := hm₀.ennreal_ofReal
  have hlt : ∀ᵐ x ∂ν, ENNReal.ofReal (p θ₀ x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  -- The likelihood ratio `y = p θ / p θ₀` has `p θ₀ y = p θ`.
  have hy (x : X) : (ENNReal.ofReal (p θ₀ x)).toReal • (p θ x / p θ₀ x) = p θ x := by
    rw [ENNReal.toReal_ofReal (hpos₀ x).le, smul_eq_mul, mul_div_cancel₀ _ (hpos₀ x).ne']
  have hmass : ∫⁻ x, ENNReal.ofReal (p θ x) ∂ν ≤ 1 := by
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hnorm
  have hint : Integrable (p θ) ν := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (hpos x).le)).2
      (hmass.trans_lt ENNReal.one_lt_top)⟩
  have hyint : Integrable (fun x ↦ p θ x / p θ₀ x) P₀ := by
    rw [hP₀, integrable_withDensity_iff_integrable_smul' hm' hlt]
    simpa only [hy] using hint
  have hlog (x : X) : Real.log (p θ x / p θ₀ x) = Real.log (p θ x) - Real.log (p θ₀ x) :=
    Real.log_div (hpos x).ne' (hpos₀ x).ne'
  simp only [← hlog]
  refine ⟨hyint.max_log_neg_one, hyint.integral_max_log_neg_one_lt_zero
    (ae_of_all _ fun x ↦ div_pos (hpos x) (hpos₀ x)) ?_ fun h ↦ hne ?_⟩
  · rw [hP₀, integral_withDensity_eq_integral_toReal_smul hm' hlt]
    simp only [hy, probReal_univ]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hpos x).le)
      hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass)
  · refine withDensity_congr_ae ?_
    rw [hP₀, EventuallyEq, ae_withDensity_iff hm'] at h
    filter_upwards [h] with x hx
    have h1 := hx (ENNReal.ofReal_pos.2 (hpos₀ x)).ne'
    rw [Pi.one_apply, div_eq_one_iff_eq (hpos₀ x).ne'] at h1
    rw [h1]

omit [MeasurableSpace X] in
/-- Where `θ ↦ log p θ x` is upper semicontinuous on the compact `Θ`, the log-likelihood ratios
`log (p θ' x / p θ₀ x)` are bounded above over any set of parameters `θ'`. -/
private theorem bddAbove_range_log_sub [TopologicalSpace Θ] [CompactSpace Θ] {x : X}
    (hx : UpperSemicontinuous fun θ ↦ Real.log (p θ x)) (s : Set Θ) :
    BddAbove (range fun θ' : s ↦ Real.log (p θ' x) - Real.log (p θ₀ x)) := by
  obtain ⟨M, hM⟩ := (hx.upperSemicontinuousOn univ).bddAbove_of_isCompact isCompact_univ
  refine ⟨M - Real.log (p θ₀ x), ?_⟩
  rintro _ ⟨θ', rfl⟩
  exact sub_le_sub_right (hM ⟨θ', mem_univ _, rfl⟩) _

/-- On a ball whose log-likelihood-ratio supremum is measurable with integrable positive part,
the supremum truncated from below at `-1` is integrable under a finite measure. -/
private theorem integrable_max_iSup_ball [PseudoMetricSpace Θ] {μ : Measure X}
    [IsFiniteMeasure μ] {r : ℝ}
    (hball : Measurable (fun x ↦ ⨆ θ' : Metric.ball θ r,
        Real.log (p (θ' : Θ) x) - Real.log (p θ₀ x)) ∧
      ∫⁻ x, ⨆ θ' : Metric.ball θ r, ENNReal.ofReal (Real.log (p (θ' : Θ) x) - Real.log (p θ₀ x))
        ∂μ < ⊤) :
    Integrable (fun x ↦ max (⨆ θ' : Metric.ball θ r,
      Real.log (p θ' x) - Real.log (p θ₀ x)) (-1)) μ := by
  refine ⟨(hball.1.max measurable_const).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.2 ?_⟩
  set F : X → ℝ≥0∞ := fun x ↦ ⨆ θ' : Metric.ball θ r,
    ENNReal.ofReal (Real.log (p θ' x) - Real.log (p θ₀ x))
  -- The norm is at most the positive part plus `1`; the positive part of a real supremum is at
  -- most the supremum of the positive parts, also for the junk value `0` of the real supremum.
  have hb (x : X) : ‖max (⨆ θ' : Metric.ball θ r,
      Real.log (p θ' x) - Real.log (p θ₀ x)) (-1)‖ₑ ≤ F x + 1 := by
    set S := ⨆ θ' : Metric.ball θ r, Real.log (p θ' x) - Real.log (p θ₀ x)
    have hS : ENNReal.ofReal S ≤ F x := by
      rcases eq_or_ne (F x) ⊤ with hFx | hFx
      · exact hFx ▸ le_top
      refine ENNReal.ofReal_le_of_le_toReal (Real.iSup_le (fun θ' ↦ ?_) ENNReal.toReal_nonneg)
      exact (ENNReal.ofReal_le_iff_le_toReal hFx).1
        (le_iSup (fun θ' : Metric.ball θ r ↦ ENNReal.ofReal
          (Real.log (p θ' x) - Real.log (p θ₀ x))) θ')
    rw [Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |max S (-1)| ≤ ENNReal.ofReal (max S 0 + 1) := by
          refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
          · linarith [le_max_right S 0, le_max_right S (-1)]
          · exact max_le (by linarith [le_max_left S 0]) (by linarith [le_max_right S 0])
      _ ≤ ENNReal.ofReal (max S 0) + ENNReal.ofReal 1 := ENNReal.ofReal_add_le
      _ ≤ F x + 1 := by simpa using hS
  calc _ ≤ ∫⁻ x, (F x + 1) ∂μ := lintegral_mono hb
    _ = (∫⁻ x, F x ∂μ) + μ univ := by rw [lintegral_add_right _ measurable_const, lintegral_const,
        one_mul]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hball.2, measure_lt_top μ univ⟩

/-- For `θ ≠ θ₀`, on some ball about `θ` of radius at most `r₀` the log-likelihood ratios
`log (p θ' / p θ₀)` are bounded `P₀`-almost everywhere by one `P₀`-integrable function of negative
integral, namely the supremum over the ball truncated from below at `-1`. -/
private theorem exists_ball_integral_lt_zero [MetricSpace Θ] [CompactSpace Θ]
    (hm : Measurable (p θ)) (hm₀ : Measurable (p θ₀)) (hpos : ∀ x, 0 < p θ x)
    (hpos₀ : ∀ x, 0 < p θ₀ x)
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) univ ≤ 1)
    (hne : ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) ≠
      ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))
    (husc : ∀ᵐ x ∂ν, UpperSemicontinuous fun θ ↦ Real.log (p θ x)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ r ∈ Ioc 0 r₀, Measurable (fun x ↦ ⨆ θ' : Metric.ball θ r,
        Real.log (p (θ' : Θ) x) - Real.log (p θ₀ x)) ∧
      ∫⁻ x, ⨆ θ' : Metric.ball θ r, ENNReal.ofReal (Real.log (p (θ' : Θ) x) - Real.log (p θ₀ x))
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) < ⊤) :
    ∃ r > 0, ∃ W : X → ℝ, Integrable W (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) ∧
      ∫ x, W x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) < 0 ∧
      ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)),
        ∀ θ' ∈ Metric.ball θ r, Real.log (p θ' x) - Real.log (p θ₀ x) ≤ W x := by
  set P₀ := ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)
  set r : ℕ → ℝ := fun k ↦ r₀ / (k + 1) with hr
  have hr0 (k : ℕ) : 0 < r k := by positivity
  have hrr₀ (k : ℕ) : r k ∈ Ioc 0 r₀ :=
    ⟨hr0 k, div_le_self hr₀.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])⟩
  have hr_anti : Antitone r := fun k m hkm ↦
    div_le_div_of_nonneg_left hr₀.le (by positivity) (by gcongr)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    simpa [hr, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r₀
  set Z : ℕ → X → ℝ := fun k x ↦ max (⨆ θ' : Metric.ball θ (r k),
    Real.log (p θ' x) - Real.log (p θ₀ x)) (-1)
  have husc₀ : ∀ᵐ x ∂P₀, UpperSemicontinuous fun θ ↦ Real.log (p θ x) :=
    (withDensity_absolutelyContinuous ν _).ae_le husc
  have hle (x : X) (hx : UpperSemicontinuous fun θ ↦ Real.log (p θ x)) (k : ℕ) (θ' : Θ)
      (hθ' : θ' ∈ Metric.ball θ (r k)) :
      Real.log (p θ' x) - Real.log (p θ₀ x) ≤ ⨆ θ' : Metric.ball θ (r k),
        Real.log (p θ' x) - Real.log (p θ₀ x) :=
    le_ciSup (f := fun θ' : Metric.ball θ (r k) ↦ Real.log (p θ' x) - Real.log (p θ₀ x))
      (bddAbove_range_log_sub hx _) ⟨θ', hθ'⟩
  have hZi (k : ℕ) : Integrable (Z k) P₀ :=
    integrable_max_iSup_ball (hball _ (hrr₀ k))
  -- As the balls shrink, the truncated suprema decrease to the truncated ratio at `θ`.
  have hanti : ∀ᵐ x ∂P₀, Antitone fun k ↦ Z k x := by
    filter_upwards [husc₀] with x hx k m hkm
    have : Nonempty (Metric.ball θ (r m)) := ⟨⟨θ, Metric.mem_ball_self (hr0 m)⟩⟩
    exact max_le_max (ciSup_le fun t ↦
      hle x hx k t (Metric.ball_subset_ball (hr_anti hkm) t.property)) le_rfl
  have hshrink : Tendsto (fun k ↦ Metric.ball θ (r k)) atTop (𝓝 θ).smallSets :=
    tendsto_smallSets_iff.2 fun t ht ↦ by
      obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 ht
      filter_upwards [hr_lim.eventually (gt_mem_nhds hδ)] with k hk
      exact (Metric.ball_subset_ball hk.le).trans hδt
  have hlim : ∀ᵐ x ∂P₀, Tendsto (fun k ↦ Z k x) atTop
      (𝓝 (max (Real.log (p θ x) - Real.log (p θ₀ x)) (-1))) := by
    filter_upwards [husc₀] with x hx
    have hθ : UpperSemicontinuousAt (fun θ' ↦ Real.log (p θ' x) - Real.log (p θ₀ x)) θ := by
      simpa only [sub_eq_add_neg] using
        (hx.upperSemicontinuousAt θ).add upperSemicontinuousAt_const
    exact (UpperSemicontinuousAt.tendsto_iSup_of_tendsto_smallSets hθ hshrink
      (Eventually.of_forall fun k ↦ Metric.mem_ball_self (hr0 k))).max tendsto_const_nhds
  obtain ⟨hgi, hglt⟩ :=
    integrable_and_integral_max_log_sub_lt_zero hm hm₀ hpos hpos₀ hnorm hne
  obtain ⟨k, hk⟩ := ((integral_tendsto_of_tendsto_of_antitone hZi hgi hanti hlim).eventually
    (gt_mem_nhds hglt)).exists
  refine ⟨r k, hr0 k, Z k, hZi k, hk, ?_⟩
  filter_upwards [husc₀] with x hx θ' hθ'
  exact (hle x hx k θ' hθ').trans (le_max_left _ _)

/-- The covering step of Wald's proof. Suppose finitely many balls about the points of `t` carry
`P₀`-integrable majorants `W θ` of negative mean for the log-likelihood ratios, and the
estimator `θhat n` lies in one of the balls on the events `E n`. Then near-maximisation of the
likelihood makes the probability of `E n` tend to `0`. -/
private theorem tendsto_measure_of_mem_ball [PseudoMetricSpace Θ] {P₀ : Measure X}
    [IsProbabilityMeasure P₀] {t : Finset Θ} {ρ : Θ → ℝ} {W : Θ → X → ℝ}
    (hWi : ∀ θ ∈ t, Integrable (W θ) P₀) (hWlt : ∀ θ ∈ t, ∫ x, W θ x ∂P₀ < 0)
    (hWle : ∀ θ ∈ t, ∀ᵐ x ∂P₀, ∀ θ' ∈ Metric.ball θ (ρ θ),
      Real.log (p θ' x) - Real.log (p θ₀ x) ≤ W θ x)
    {θhat : ∀ n, (Fin n → X) → Θ} {R : ∀ n, (Fin n → X) → ℝ}
    (hR : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P₀)
      (fun (n : ℕ) x ↦ R n x / n) atTop 0)
    (hmax : ∀ n x, ∑ i, Real.log (p θ₀ (x i)) ≤ ∑ i, Real.log (p (θhat n x) (x i)) + R n x)
    {E : ∀ n, Set (Fin n → X)} (hE : ∀ n, ∀ y ∈ E n, ∃ θ ∈ t, θhat n y ∈ Metric.ball θ (ρ θ)) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P₀) (E n)) atTop (𝓝 0) := by
  set γ : Θ → ℝ := fun θ ↦ -(∫ x, W θ x ∂P₀) / 2 with hγ
  have hγ0 (θ : Θ) (hθ : θ ∈ t) : 0 < γ θ := by
    have := hWlt θ hθ
    simp only [hγ]
    linarith
  -- The weak law for each majorant and the condition on `R` control the bad events.
  have hbound : Tendsto (fun n : ℕ ↦ ∑ θ ∈ t,
      ((Measure.pi fun _ : Fin n ↦ P₀)
        {y | γ θ ≤ dist ((n : ℝ)⁻¹ • ∑ i, W θ (y i)) (∫ x, W θ x ∂P₀)} +
      (Measure.pi fun _ : Fin n ↦ P₀) {y | γ θ ≤ dist (R n y / n) 0})) atTop (𝓝 0) := by
    simpa only [add_zero, Finset.sum_const_zero] using tendsto_finsetSum t fun θ hθ ↦
      (tendstoInProbability_iff_dist.1 (tendstoInProbability_sampleMean_pi P₀
        (hWi θ hθ)) _ (hγ0 θ hθ)).add (tendstoInProbability_iff_dist.1 hR _ (hγ0 θ hθ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ zero_le) fun n ↦ ?_
  -- Almost every sample has all its points where the majorants dominate on the balls.
  have hgood : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ P₀), ∀ i, ∀ θ ∈ t,
      ∀ θ' ∈ Metric.ball θ (ρ θ), Real.log (p θ' (y i)) - Real.log (p θ₀ (y i)) ≤ W θ (y i) :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P₀) i).quasiMeasurePreserving.ae
      ((eventually_all_finset t).2 hWle)
  refine (measure_mono fun y hy ↦ ?_).trans ((measure_union_le _ _).trans
    (add_le_add (ae_iff.1 hgood).le (measure_biUnion_finset_le _ _)))
    |>.trans (by rw [zero_add]; exact Finset.sum_le_sum fun θ _ ↦ measure_union_le _ _)
  by_cases hy' : ∀ i, ∀ θ ∈ t, ∀ θ' ∈ Metric.ball θ (ρ θ),
      Real.log (p θ' (y i)) - Real.log (p θ₀ (y i)) ≤ W θ (y i)
  · obtain ⟨θ, hθt, hθ⟩ := hE n y hy
    refine Or.inr (mem_iUnion₂.2 ⟨θ, hθt, ?_⟩)
    by_contra hAB
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.dist_eq, sub_zero] at hAB
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hy' i θ hθt _ hθ
    rw [Finset.sum_sub_distrib] at hsum
    have h0 : 0 ≤ (n : ℝ)⁻¹ • ∑ i, W θ (y i) + R n y / n := by
      rw [smul_eq_mul, div_eq_inv_mul, ← mul_add]
      exact mul_nonneg (inv_nonneg.2 n.cast_nonneg) (by linarith [hmax n y])
    have hγθ : γ θ = -(∫ x, W θ x ∂P₀) / 2 := by simp only [hγ]
    linarith [(abs_lt.1 hAB.1).2, (abs_lt.1 hAB.2).2]
  · exact Or.inl hy'

/-- **Wald's consistency theorem for maximum likelihood.** Let `Θ` be a compact metric space and
`p θ` positive measurable densities with respect to `ν`, each of total mass at most `1`, with
distinct laws `ν.withDensity (p θ)` for distinct `θ` and with `θ ↦ log p θ x` upper semicontinuous
for `ν`-almost every `x`. Suppose that for every `θ` there is `r₀ > 0` such that for each ball
about `θ` of radius `r ∈ (0, r₀]` the supremum of `log (p θ' / p θ₀)` over the ball is measurable
and its positive part, computed in `ℝ≥0∞`, has finite integral under `P₀ = ν.withDensity (p θ₀)`.
If the estimators `θhat n` of samples of size `n` satisfy
`∑ᵢ log p θ₀ (xᵢ) ≤ ∑ᵢ log p (θhat n x) (xᵢ) + R n x` with `R n / n → 0` in probability, then
`θhat n → θ₀` in probability under the laws `Measure.pi fun _ : Fin n ↦ P₀`. No measurability of
`θhat n` or `R n` is assumed. -/
theorem tendstoInProbability_mle_of_isCompact [MetricSpace Θ] [CompactSpace Θ]
    (p : Θ → X → ℝ) (hp : ∀ θ, Measurable (p θ) ∧ ∀ x, 0 < p θ x) (θ₀ : Θ)
    (hnorm : ∀ θ, ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) univ ≤ 1)
    (hident : ∀ θ, ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) =
      ν.withDensity (fun x ↦ ENNReal.ofReal (p θ₀ x)) → θ = θ₀)
    (husc : ∀ᵐ x ∂ν, UpperSemicontinuous fun θ ↦ Real.log (p θ x))
    (hball : ∀ θ : Θ, ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, Measurable (fun x ↦ ⨆ θ' : Metric.ball θ r,
        Real.log (p (θ' : Θ) x) - Real.log (p θ₀ x)) ∧
      ∫⁻ x, ⨆ θ' : Metric.ball θ r, ENNReal.ofReal (Real.log (p (θ' : Θ) x) - Real.log (p θ₀ x))
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) < ⊤)
    (θhat : ∀ n, (Fin n → X) → Θ) (R : ∀ n, (Fin n → X) → ℝ)
    (hR : TendstoInProbability
      (fun n ↦ Measure.pi fun _ : Fin n ↦ ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))
      (fun (n : ℕ) x ↦ R n x / n) atTop 0)
    (hmax : ∀ n x, ∑ i, Real.log (p θ₀ (x i)) ≤ ∑ i, Real.log (p (θhat n x) (x i)) + R n x) :
    TendstoInProbability
      (fun n ↦ Measure.pi fun _ : Fin n ↦ ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) θhat
      atTop θ₀ := by
  set P₀ := ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x) with hP₀
  rcases (hnorm θ₀).lt_or_eq with hlt | heq
  · -- The laws of the samples have total mass `P₀(X) ^ n`, which tends to `0`.
    have : IsFiniteMeasure P₀ := ⟨(hnorm θ₀).trans_lt ENNReal.one_lt_top⟩
    refine tendstoInProbability_iff_dist.2 fun ε _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) (fun _ ↦ zero_le)
      fun n ↦ (measure_mono (subset_univ _)).trans_eq ?_
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : IsProbabilityMeasure P₀ := ⟨heq⟩
  have hloc (θ : Θ) (hθ : θ ≠ θ₀) : ∃ r > 0, ∃ W : X → ℝ, Integrable W P₀ ∧
      ∫ x, W x ∂P₀ < 0 ∧ ∀ᵐ x ∂P₀, ∀ θ' ∈ Metric.ball θ r,
        Real.log (p θ' x) - Real.log (p θ₀ x) ≤ W x := by
    obtain ⟨r₀, hr₀, hb⟩ := hball θ
    exact exists_ball_integral_lt_zero (hp θ).1 (hp θ₀).1 (hp θ).2 (hp θ₀).2 (hnorm θ)
      (fun h ↦ hθ (hident θ h)) husc hr₀ hb
  choose! ρ hρ W hWi hWlt hWle using hloc
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  -- Cover `{θ | ε ≤ dist θ θ₀}` by finitely many of the balls.
  have hK0 (θ : Θ) (hθ : θ ∈ {θ : Θ | ε ≤ dist θ θ₀}) : θ ≠ θ₀ := by
    rintro rfl
    rw [mem_ofPred_eq, dist_self] at hθ
    linarith
  obtain ⟨t, htK, hcover⟩ := (isClosed_le continuous_const
    (continuous_id.dist continuous_const)).isCompact.elim_nhds_subcover
      (fun θ ↦ Metric.ball θ (ρ θ)) fun θ hθ ↦ Metric.ball_mem_nhds θ (hρ θ (hK0 θ hθ))
  have ht (θ : Θ) (hθ : θ ∈ t) : θ ≠ θ₀ := hK0 θ (htK θ hθ)
  exact tendsto_measure_of_mem_ball (fun θ hθ ↦ hWi θ (ht θ hθ))
    (fun θ hθ ↦ hWlt θ (ht θ hθ)) (fun θ hθ ↦ hWle θ (ht θ hθ)) hR hmax
    fun n y hy ↦ by simpa only [mem_iUnion, exists_prop] using hcover hy

end TauCeti
