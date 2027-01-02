/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StrongLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Log.Max
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Wald's consistency theorem for maximum likelihood

Let `Θ` be a compact pseudometric space of parameters and `p θ` nonnegative, `ν`-a.e. measurable
densities on `X`, each of total mass at most `1`, identifiable at `θ₀` (no other parameter has the
law `P₀ = ν.withDensity (p θ₀)`). The map `θ ↦ p θ x` is upper semicontinuous for `P₀`-almost every
`x`. Each `θ ≠ θ₀` admits `r₀ > 0` such that for each ball `U` about `θ` of radius `≤ r₀`, the
supremum of the likelihood ratio `p θ' x / p θ₀ x` over `θ' ∈ U` is a.e. measurable and the positive
part of its logarithm has finite integral under the true law `P₀`. If the estimators `θhat n` of
samples `x` of size `n` nearly maximize the likelihood almost surely,
`∏ᵢ p θ₀ (xᵢ) ≤ exp (R n x) * ∏ᵢ p (θhat n x) (xᵢ)` with `R n / n → 0` in probability, then
`θhat n → θ₀` in probability under the i.i.d. laws `Measure.pi fun _ : Fin n ↦ P₀`
(`TauCeti.tendstoInProbability_mle_of_isCompact_of_nonneg`). No measurability of `θhat n` or `R n`
is needed: convergence in probability is measured by the outer measure.

A density may vanish on a set of positive `P₀`-measure, where the log-likelihood is `-∞`; this
happens for the uniform distributions on `[0, θ]`. The hypotheses are therefore placed on the
densities and not on `Real.log (p θ x)`, since `Real.log 0 = 0`. If every `p θ` is positive
`P₀`-almost everywhere, they can be placed on the real log-likelihood
(`TauCeti.tendstoInProbability_mle_of_isCompact`).

The supremum over a ball is the real supremum, whose junk value `0` on families unbounded above
never enters: upper semicontinuity on the compact `Θ` bounds `θ ↦ p θ x` above for almost every `x`.
The positive part of its logarithm is computed in `ℝ≥0∞` so that its integrability is a genuine
condition. There the value `Real.log 0 = 0` does no harm, as the positive part of `-∞` is `0`.

The proof follows Wald, applied to the midpoints `(p θ + p θ₀) / 2`, which are positive
`P₀`-almost everywhere. By the inequality between geometric and arithmetic mean, an estimator that
nearly maximizes the likelihood also nearly maximizes that of the midpoints. For `θ ≠ θ₀`, the
information inequality in the truncated form
`MeasureTheory.integral_max_log_sub_neg_one_lt_zero_withDensity` gives
`∫ max (log (q / p θ₀)) (-1) dP₀ < 0` for the midpoint `q = (p θ + p θ₀) / 2`; this needs no
integrability of `log q` or `log p θ₀`. Upper semicontinuity and monotone convergence carry the
strict inequality to the supremum over a small ball about `θ`. Finitely many such balls cover the
compact set `{θ | ε ≤ dist θ θ₀}`, and the weak law of large numbers
`TauCeti.Probability.tendstoInProbability_sampleMean_pi` applied to the finitely many majorants
shows that the likelihood ratio on each ball is eventually too small for `θhat n` to lie there. If
`P₀` has mass less than `1`, the laws `Measure.pi fun _ : Fin n ↦ P₀` have total mass tending to `0`
and the conclusion holds trivially.

## Main results

* `TauCeti.tendstoInProbability_mle_of_isCompact_of_nonneg`: Wald's consistency theorem, for
  nonnegative densities.
* `TauCeti.tendstoInProbability_mle_of_isCompact`: the case of densities that are positive almost
  everywhere under the true law, with hypotheses on the log-likelihood.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §5.2,
  Theorem 5.14, p. 48.
* A. Wald, Note on the consistency of the maximum likelihood estimate, *Ann. Math. Statist.* 20
  (1949), 595–601.
* C. J. Geyer, *The Wald Consistency Theorem*, Stat 8112 lecture notes, University of Minnesota,
  2012, §§1–2, 5–6 and 9–10, for densities that may vanish.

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

/-- Let `f₀` be the density of a probability measure `P₀`, and suppose that the law with density
`p θ` differs from `P₀`. On some ball about `θ` of radius at most `r₀` the differences
`log (p θ' x) - log (f₀ x)` are bounded `P₀`-a.e. by one `P₀`-integrable function of negative
integral, namely the supremum over the ball truncated from below at `-1`. -/
private theorem exists_ball_integral_lt_zero [PseudoMetricSpace Θ] [CompactSpace Θ]
    {f₀ : X → ℝ} (hm : AEMeasurable (p θ) ν) (hm₀ : AEMeasurable f₀ ν)
    (hpos : ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)), 0 < p θ x)
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) univ ≤ 1)
    (hne : ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) ≠
      ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    (husc : ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)),
      UpperSemicontinuous fun θ ↦ Real.log (p θ x))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ r ∈ Ioc 0 r₀, AEMeasurable (fun x ↦ ⨆ θ' : Metric.ball θ r,
        Real.log (p (θ' : Θ) x) - Real.log (f₀ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ∧
      ∫⁻ x, ⨆ θ' : Metric.ball θ r, ENNReal.ofReal (Real.log (p (θ' : Θ) x) - Real.log (f₀ x))
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) < ⊤) :
    ∃ r > 0, ∃ W : X → ℝ, Integrable W (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ∧
      ∫ x, W x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) < 0 ∧
      ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)),
        ∀ θ' ∈ Metric.ball θ r, Real.log (p θ' x) - Real.log (f₀ x) ≤ W x := by
  set P₀ := ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  obtain ⟨r, hr_anti, hr_mem, hr_lim⟩ := exists_seq_strictAnti_tendsto' hr₀
  set Z : ℕ → X → ℝ := fun k x ↦ max (⨆ θ' : Metric.ball θ (r k),
    Real.log (p θ' x) - Real.log (f₀ x)) (-1)
  have hle (x : X) (hx : UpperSemicontinuous fun θ ↦ Real.log (p θ x)) (k : ℕ) (θ' : Θ)
      (hθ' : θ' ∈ Metric.ball θ (r k)) :
      Real.log (p θ' x) - Real.log (f₀ x) ≤ ⨆ θ' : Metric.ball θ (r k),
        Real.log (p θ' x) - Real.log (f₀ x) :=
    le_ciSup (f := fun θ' : Metric.ball θ (r k) ↦ Real.log (p θ' x) - Real.log (f₀ x))
      ((hx.bddAbove_range.range_comp_right Subtype.val).range_comp_left
        (g := fun y ↦ y - Real.log (f₀ x)) (fun _ _ h ↦ sub_le_sub_right h _)) ⟨θ', hθ'⟩
  have hZi (k : ℕ) : Integrable (Z k) P₀ :=
    let hb := hball _ (Ioo_subset_Ioc_self (hr_mem k))
    integrable_max_ciSup_const (f := fun (t : Metric.ball θ (r k)) x ↦
      Real.log (p t x) - Real.log (f₀ x))
      hb.1 hb.2 (-1)
  -- As the balls shrink, the truncated suprema decrease to the truncated ratio at `θ`.
  have hanti : ∀ᵐ x ∂P₀, Antitone fun k ↦ Z k x := by
    filter_upwards [husc] with x hx k m hkm
    have : Nonempty (Metric.ball θ (r m)) := ⟨⟨θ, Metric.mem_ball_self (hr_mem m).1⟩⟩
    exact max_le_max (ciSup_le fun t ↦
      hle x hx k t (Metric.ball_subset_ball (hr_anti.antitone hkm) t.property)) le_rfl
  have hshrink : Tendsto (fun k ↦ Metric.ball θ (r k)) atTop (𝓝 θ).smallSets :=
    (TauCeti.tendsto_ball_smallSets θ).comp hr_lim
  have hlim : ∀ᵐ x ∂P₀, Tendsto (fun k ↦ Z k x) atTop
      (𝓝 (max (Real.log (p θ x) - Real.log (f₀ x)) (-1))) := by
    filter_upwards [husc] with x hx
    have hθ : UpperSemicontinuousAt (fun θ' ↦ Real.log (p θ' x) - Real.log (f₀ x)) θ := by
      simpa only [sub_eq_add_neg] using
        (hx.upperSemicontinuousAt θ).add upperSemicontinuousAt_const
    exact (UpperSemicontinuousAt.tendsto_ciSup_of_tendsto_smallSets hθ hshrink
      (Eventually.of_forall fun k ↦ Metric.mem_ball_self (hr_mem k).1)).max tendsto_const_nhds
  have hgi := integrable_max_log_sub_withDensity hm hm₀ hpos
    (hnorm.trans_lt ENNReal.one_lt_top) (-1)
  have hglt := integral_max_log_sub_neg_one_lt_zero_withDensity hm hm₀ hpos
    (hnorm.trans_eq measure_univ.symm) hne
  obtain ⟨k, hk⟩ := ((integral_tendsto_of_tendsto_of_antitone hZi hgi hanti hlim).eventually
    (gt_mem_nhds hglt)).exists
  refine ⟨r k, (hr_mem k).1, Z k, hZi k, hk, ?_⟩
  filter_upwards [husc] with x hx θ' hθ'
  exact (hle x hx k θ' hθ').trans (le_max_left _ _)

/-- The covering step of Wald's proof. Suppose finitely many balls about the points of `t` carry
`P₀`-integrable majorants `W θ` of negative mean for the log-likelihood ratios to `f₀`, and the
estimator `θhat n` lies in one of the balls on the events `E n`. Then near-maximisation of the
likelihood makes the probability of `E n` tend to `0`. -/
private theorem tendsto_measure_of_mem_ball [PseudoMetricSpace Θ] {P₀ : Measure X} {f₀ : X → ℝ}
    [IsProbabilityMeasure P₀] {t : Finset Θ} {ρ : Θ → ℝ} {W : Θ → X → ℝ}
    (hWi : ∀ θ ∈ t, Integrable (W θ) P₀) (hWlt : ∀ θ ∈ t, ∫ x, W θ x ∂P₀ < 0)
    (hWle : ∀ θ ∈ t, ∀ᵐ x ∂P₀, ∀ θ' ∈ Metric.ball θ (ρ θ),
      Real.log (p θ' x) - Real.log (f₀ x) ≤ W θ x)
    {θhat : ∀ n, (Fin n → X) → Θ} {R : ∀ n, (Fin n → X) → ℝ}
    (hR : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P₀)
      (fun (n : ℕ) x ↦ R n x / n) atTop 0)
    (hmax : ∀ n, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P₀),
      ∑ i, Real.log (f₀ (x i)) ≤ ∑ i, Real.log (p (θhat n x) (x i)) + R n x)
    {E : ∀ n, Set (Fin n → X)} (hE : ∀ n, ∀ y ∈ E n, ∃ θ ∈ t, θhat n y ∈ Metric.ball θ (ρ θ)) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P₀) (E n)) atTop (𝓝 0) := by
  refine tendsto_measure_of_subset_biUnion_finset t
    (A := fun θ n ↦ {y | θhat n y ∈ Metric.ball θ (ρ θ)}) ?_
    (.of_forall fun n y hy ↦ by
      obtain ⟨θ, hθ, hyθ⟩ := hE n y hy
      exact mem_iUnion₂.2 ⟨θ, hθ, hyθ⟩)
  intro θ hθ
  have hlim := (Probability.tendstoInProbability_sampleMean_pi P₀ (hWi θ hθ)).add hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInProbability_iff_dist.1 hlim _ (neg_pos.2 (hWlt θ hθ)))
    (fun _ ↦ zero_le) fun n ↦ measure_mono_ae ?_
  -- On this ball the sample mean plus the error is nonnegative, but its limit is negative.
  filter_upwards [Measure.ae_pi_of_ae (μ := fun _ : Fin n ↦ P₀)
    (fun _ ↦ hWle θ hθ), hmax n] with y hy hmax_y hmem
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hy i _ hmem
  rw [Finset.sum_sub_distrib] at hsum
  have h0 : 0 ≤ (n : ℝ)⁻¹ • ∑ i, W θ (y i) + R n y / n := by
    rw [smul_eq_mul, div_eq_inv_mul, ← mul_add]
    exact mul_nonneg (inv_nonneg.2 n.cast_nonneg) (by linarith)
  simp only [Real.dist_eq, add_zero]
  exact le_trans (by linarith) (le_abs_self _)

/-- The midpoint of two nonnegative densities is the density of half the sum of their laws. -/
private theorem withDensity_ofReal_midpoint {f g : X → ℝ} (hf : AEMeasurable f ν)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) :
    ν.withDensity (fun x ↦ ENNReal.ofReal ((f x + g x) / 2)) =
      (2⁻¹ : ℝ≥0∞) • (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) +
        ν.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  have h (x : X) : ENNReal.ofReal ((f x + g x) / 2) =
      2⁻¹ * (ENNReal.ofReal (f x) + ENNReal.ofReal (g x)) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (hf0 x) (hg0 x),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  simp only [h]
  exact (withDensity_smul' _ _ (by simp)).trans
    (congrArg _ (withDensity_add_left₀ hf.ennreal_ofReal _))

/-- For `c > 0`, the function `t ↦ log ((t⁺ + c) / 2)` is continuous. -/
private theorem continuous_log_midpoint {c : ℝ} (hc : 0 < c) :
    Continuous fun t : ℝ ↦ Real.log ((max t 0 + c) / 2) :=
  Continuous.log (by fun_prop) fun t ↦ by positivity

/-- For `c > 0`, the function `t ↦ log ((t⁺ + c) / 2)` is monotone. -/
private theorem monotone_log_midpoint {c : ℝ} (hc : 0 < c) :
    Monotone fun t : ℝ ↦ Real.log ((max t 0 + c) / 2) :=
  fun _ _ h ↦ Real.log_le_log (by positivity) (by gcongr)

/-- The hypotheses on the supremum of the likelihood ratio over a set `U` of parameters pass from
`p θ` to the midpoints `(p θ + f₀) / 2`. -/
private theorem aemeasurable_iSup_log_midpoint {U : Set Θ} [Nonempty U] {P₀ : Measure X}
    {f₀ : X → ℝ} (h0 : ∀ θ x, 0 ≤ p θ x) (hpos : ∀ᵐ x ∂P₀, 0 < f₀ x)
    (hbdd : ∀ᵐ x ∂P₀, BddAbove (range fun θ ↦ p θ x))
    (hm : AEMeasurable (fun x ↦ ⨆ θ : U, p (θ : Θ) x / f₀ x) P₀)
    (hint : ∫⁻ x, ⨆ θ : U, ENNReal.ofReal (Real.log (p (θ : Θ) x / f₀ x)) ∂P₀ < ⊤) :
    AEMeasurable (fun x ↦ ⨆ θ : U, Real.log ((p (θ : Θ) x + f₀ x) / 2) - Real.log (f₀ x)) P₀ ∧
      ∫⁻ x, ⨆ θ : U, ENNReal.ofReal (Real.log ((p (θ : Θ) x + f₀ x) / 2) - Real.log (f₀ x))
        ∂P₀ < ⊤ := by
  have hφc := continuous_log_midpoint one_pos
  have hEq (x : X) (hx : 0 < f₀ x) (θ : Θ) : Real.log ((p θ x + f₀ x) / 2) - Real.log (f₀ x) =
      Real.log ((max (p θ x / f₀ x) 0 + 1) / 2) := by
    have := h0 θ x
    rw [← Real.log_div (by positivity) hx.ne', max_eq_left (by positivity)]
    congr 1
    field_simp
  refine ⟨(hφc.measurable.comp_aemeasurable hm).congr ?_, (lintegral_mono_ae ?_).trans_lt hint⟩
  · filter_upwards [hpos, hbdd] with x hx hb
    simp only [Function.comp_apply, hEq x hx]
    refine (monotone_log_midpoint one_pos).map_ciSup_of_continuousAt hφc.continuousAt ?_
    obtain ⟨B, hB⟩ := hb
    exact ⟨B / f₀ x, by rintro _ ⟨t, rfl⟩; exact div_le_div_of_nonneg_right (hB ⟨t, rfl⟩) hx.le⟩
  · filter_upwards [hpos] with x hx
    refine iSup_mono fun t ↦ ?_
    have hs : 0 ≤ p (t : Θ) x / f₀ x := div_nonneg (h0 _ _) hx.le
    rw [hEq x hx, max_eq_left hs]
    rcases le_total (p (t : Θ) x / f₀ x) 1 with h | h
    · rw [ENNReal.ofReal_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
      exact zero_le
    · exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) (by linarith))

/-- If a likelihood nearly maximizes, so does the likelihood of the midpoints, with half the error.
This is the inequality `√(a b) ≤ (a + b) / 2` between geometric and arithmetic mean. -/
private theorem sum_log_le_sum_log_midpoint {ι : Type*} [Fintype ι] {a b : ι → ℝ} {R : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (h : ∏ i, b i ≤ Real.exp R * ∏ i, a i) :
    ∑ i, Real.log (b i) ≤ ∑ i, Real.log ((a i + b i) / 2) + 2⁻¹ * R := by
  have hP : 0 < ∏ i, b i := Finset.prod_pos fun i _ ↦ hb i
  have hQ : 0 < ∏ i, a i := pos_of_mul_pos_right (hP.trans_le h) (Real.exp_pos _).le
  have ha' (i : ι) : 0 < a i := (ha i).lt_of_ne' fun h ↦
    hQ.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hl := Real.log_le_log hP h
  rw [Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp,
    Real.log_prod fun i _ ↦ (hb i).ne', Real.log_prod fun i _ ↦ (ha' i).ne'] at hl
  have hi (i : ι) : 2⁻¹ * (Real.log (a i) + Real.log (b i)) ≤ Real.log ((a i + b i) / 2) := by
    have := Real.log_le_log (mul_pos (ha' i) (hb i))
      (show a i * b i ≤ ((a i + b i) / 2) ^ 2 by linarith [four_mul_le_sq_add (a i) (b i)])
    rw [Real.log_mul (ha' i).ne' (hb i).ne', Real.log_pow] at this
    push_cast at this
    linarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

/-- The local step of Wald's proof for nonnegative densities: for `θ ≠ θ₀`, the differences
`log ((p θ' x + p θ₀ x) / 2) - log (p θ₀ x)` with `θ'` in some ball about `θ` are bounded
`P₀`-a.e. by one `P₀`-integrable function of negative integral. -/
private theorem exists_ball_log_midpoint_integral_lt_zero [PseudoMetricSpace Θ] [CompactSpace Θ]
    (hp : ∀ θ, AEMeasurable (p θ) ν) (h0 : ∀ θ x, 0 ≤ p θ x)
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) univ ≤ 1)
    (hne : ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) ≠
      ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))
    (husc : ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)),
      UpperSemicontinuous fun θ ↦ p θ x)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ r ∈ Ioc 0 r₀, AEMeasurable (fun x ↦ ⨆ θ' : Metric.ball θ r, p (θ' : Θ) x / p θ₀ x)
        (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) ∧
      ∫⁻ x, ⨆ θ' : Metric.ball θ r, ENNReal.ofReal (Real.log (p (θ' : Θ) x / p θ₀ x))
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) < ⊤) :
    ∃ r > 0, ∃ W : X → ℝ, Integrable W (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) ∧
      ∫ x, W x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) < 0 ∧
      ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)), ∀ θ' ∈ Metric.ball θ r,
        Real.log ((p θ' x + p θ₀ x) / 2) - Real.log (p θ₀ x) ≤ W x := by
  have hpos := ae_pos_withDensity_ofReal (hp θ₀)
  have hmid := withDensity_ofReal_midpoint (hp θ) (h0 θ) (h0 θ₀)
  refine exists_ball_integral_lt_zero (p := fun θ x ↦ (p θ x + p θ₀ x) / 2)
    (((hp θ).add (hp θ₀)).div_const 2) (hp θ₀) ?_ ?_ (fun h ↦ hne ?_) ?_ hr₀ fun r hr ↦ ?_
  · filter_upwards [hpos] with x hx
    have := h0 θ x
    positivity
  · rw [hmid, smul_apply, add_apply, smul_eq_mul]
    calc _ ≤ (2⁻¹ : ℝ≥0∞) * (1 + 1) := by gcongr; exact prob_le_one
      _ = 1 := by rw [one_add_one_eq_two]; exact ENNReal.inv_mul_cancel (by simp) (by simp)
  · -- If the midpoint has the law `P₀`, so does `p θ`.
    rw [hmid] at h
    refine (Measure.add_left_inj (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) _ _).1 ?_
    have h2 := congrArg (fun μ : Measure X ↦ (2 : ℝ≥0∞) • μ) h
    simp only [smul_smul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul] at h2
    rw [h2, two_smul]
  · filter_upwards [hpos, husc] with x hx hu
    simpa only [Function.comp_def, max_eq_left (h0 _ x)] using
      (continuous_log_midpoint hx).comp_upperSemicontinuous hu (monotone_log_midpoint hx)
  · have : Nonempty (Metric.ball θ r) := ⟨⟨θ, Metric.mem_ball_self hr.1⟩⟩
    exact aemeasurable_iSup_log_midpoint h0 hpos (husc.mono fun _ h ↦ h.bddAbove_range)
      (hball r hr).1 (hball r hr).2

/-- **Wald's consistency theorem for maximum likelihood.** Let `Θ` be a compact pseudometric space
and `p θ` nonnegative densities of mass at most `1`, `ν`-a.e. measurable, with
`ν.withDensity (p θ) ≠ ν.withDensity (p θ₀)` for every `θ ≠ θ₀` and `θ ↦ p θ x` upper semicontinuous
for `P₀`-almost every `x`, where `P₀ = ν.withDensity (p θ₀)`. Each `θ ≠ θ₀` admits `r₀ > 0` such
that for each ball about `θ` of radius `r ∈ (0, r₀]` the supremum of `p θ' x / p θ₀ x` over the ball
is a.e. measurable and the positive part of its logarithm, computed in `ℝ≥0∞`, has finite integral
under `P₀`.
If the estimators `θhat n` of samples of size `n` almost surely satisfy
`∏ᵢ p θ₀ (xᵢ) ≤ exp (R n x) * ∏ᵢ p (θhat n x) (xᵢ)` with `R n / n → 0` in probability, then
`θhat n → θ₀` in probability under the laws `Measure.pi fun _ : Fin n ↦ P₀`. No measurability of
`θhat n` or `R n` is assumed.

A density `p θ` may vanish on a set of positive `P₀`-measure, where the log-likelihood is `-∞`. -/
theorem tendstoInProbability_mle_of_isCompact_of_nonneg [PseudoMetricSpace Θ] [CompactSpace Θ]
    (p : Θ → X → ℝ) (θ₀ : Θ) (hp : ∀ θ, AEMeasurable (p θ) ν) (h0 : ∀ θ x, 0 ≤ p θ x)
    (hnorm : ∀ θ, ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) univ ≤ 1)
    (hident : ∀ θ, ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) =
      ν.withDensity (fun x ↦ ENNReal.ofReal (p θ₀ x)) → θ = θ₀)
    (husc : ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)),
      UpperSemicontinuous fun θ ↦ p θ x)
    (hball : ∀ θ : Θ, θ ≠ θ₀ → ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
      AEMeasurable (fun x ↦ ⨆ θ' : Metric.ball θ r, p (θ' : Θ) x / p θ₀ x)
        (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) ∧
      ∫⁻ x, ⨆ θ' : Metric.ball θ r, ENNReal.ofReal (Real.log (p (θ' : Θ) x / p θ₀ x))
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) < ⊤)
    (θhat : ∀ n, (Fin n → X) → Θ) (R : ∀ n, (Fin n → X) → ℝ)
    (hR : TendstoInProbability
      (fun n ↦ Measure.pi fun _ : Fin n ↦ ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))
      (fun (n : ℕ) x ↦ R n x / n) atTop 0)
    (hmax : ∀ n, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦
        ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)),
      ∏ i, p θ₀ (x i) ≤ Real.exp (R n x) * ∏ i, p (θhat n x) (x i)) :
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
        Real.log ((p θ' x + p θ₀ x) / 2) - Real.log (p θ₀ x) ≤ W x := by
    obtain ⟨r₀, hr₀, hb⟩ := hball θ hθ
    exact exists_ball_log_midpoint_integral_lt_zero hp h0 (hnorm θ)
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
  have hR' : TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P₀)
      (fun (n : ℕ) x ↦ 2⁻¹ * R n x / n) atTop 0 := by
    simpa [mul_div_assoc] using hR.const_smul (2⁻¹ : ℝ)
  refine tendsto_measure_of_mem_ball (p := fun θ x ↦ (p θ x + p θ₀ x) / 2)
    (fun θ hθ ↦ hWi θ (ht θ hθ)) (fun θ hθ ↦ hWlt θ (ht θ hθ)) (fun θ hθ ↦ hWle θ (ht θ hθ)) hR'
    (fun n ↦ ?_) fun n y hy ↦ by simpa only [mem_iUnion, exists_prop] using hcover hy
  filter_upwards [hmax n, Measure.ae_pi_of_ae fun _ : Fin n ↦ ae_pos_withDensity_ofReal (hp θ₀)]
    with x hx hx0
  exact sum_log_le_sum_log_midpoint (fun i ↦ h0 _ _) hx0 hx

/-- **Wald's consistency theorem for maximum likelihood, for densities positive under the true
law.** Let `Θ` be a compact pseudometric space and `p θ` densities of mass at most `1`, `ν`-a.e.
measurable and, for every `θ`, `P₀`-a.e. positive, with
`ν.withDensity (p θ) ≠ ν.withDensity (p θ₀)` for every `θ ≠ θ₀` and `θ ↦ log p θ x` upper
semicontinuous for `P₀`-almost every `x`. Each `θ ≠ θ₀` admits `r₀ > 0` such that for each ball
about `θ` of radius `r ∈ (0, r₀]` the supremum of `log (p θ' x) - log (p θ₀ x)` over the ball
is a.e. measurable and its positive part, computed in `ℝ≥0∞`, has finite integral under
`P₀ = ν.withDensity (p θ₀)`.
If the estimators `θhat n` of samples of size `n` almost surely satisfy
`∑ᵢ log p θ₀ (xᵢ) ≤ ∑ᵢ log p (θhat n x) (xᵢ) + R n x` with `R n / n → 0` in probability, then
`θhat n → θ₀` in probability under the laws `Measure.pi fun _ : Fin n ↦ P₀`. No measurability of
`θhat n` or `R n` is assumed.

The positivity hypothesis `hp` excludes models in which some `p θ` vanishes on a set of positive
`P₀`-measure, where the log-likelihood is `-∞`; they are covered by
`TauCeti.tendstoInProbability_mle_of_isCompact_of_nonneg`. -/
theorem tendstoInProbability_mle_of_isCompact [PseudoMetricSpace Θ] [CompactSpace Θ]
    (p : Θ → X → ℝ) (θ₀ : Θ)
    (hp : ∀ θ, AEMeasurable (p θ) ν ∧
      ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)), 0 < p θ x)
    (hnorm : ∀ θ, ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) univ ≤ 1)
    (hident : ∀ θ, ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) =
      ν.withDensity (fun x ↦ ENNReal.ofReal (p θ₀ x)) → θ = θ₀)
    (husc : ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)),
      UpperSemicontinuous fun θ ↦ Real.log (p θ x))
    (hball : ∀ θ : Θ, θ ≠ θ₀ → ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
      AEMeasurable (fun x ↦ ⨆ θ' : Metric.ball θ r,
        Real.log (p (θ' : Θ) x) - Real.log (p θ₀ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) ∧
      ∫⁻ x, ⨆ θ' : Metric.ball θ r, ENNReal.ofReal (Real.log (p (θ' : Θ) x) - Real.log (p θ₀ x))
        ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) < ⊤)
    (θhat : ∀ n, (Fin n → X) → Θ) (R : ∀ n, (Fin n → X) → ℝ)
    (hR : TendstoInProbability
      (fun n ↦ Measure.pi fun _ : Fin n ↦ ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))
      (fun (n : ℕ) x ↦ R n x / n) atTop 0)
    (hmax : ∀ n, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦
        ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)),
      ∑ i, Real.log (p θ₀ (x i)) ≤ ∑ i, Real.log (p (θhat n x) (x i)) + R n x) :
    TendstoInProbability
      (fun n ↦ Measure.pi fun _ : Fin n ↦ ν.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) θhat
      atTop θ₀ := by
  -- Replace `p θ` by a nonnegative version that agrees with it almost everywhere under `ν`, and
  -- whose logarithm is `log (p θ x)` at every `θ` once `0 < p θ₀ x`.
  let q : Θ → X → ℝ := fun θ x ↦ if 0 < p θ₀ x then Real.exp (Real.log (p θ x)) else max (p θ x) 0
  have hqp (θ : Θ) : (fun x ↦ max (p θ x) 0) =ᵐ[ν] q θ := by
    filter_upwards [(ae_withDensity_iff' (hp θ₀).1.ennreal_ofReal).1 (hp θ).2] with x hx
    by_cases h : 0 < p θ₀ x
    · have hpx := hx (by simpa using h)
      simp only [q, ite_eq_left h, Real.exp_log hpx, max_eq_left hpx.le]
    · simp only [q, ite_eq_right h]
  have hlaw (θ : Θ) : ν.withDensity (fun x ↦ ENNReal.ofReal (q θ x)) =
      ν.withDensity fun x ↦ ENNReal.ofReal (p θ x) := by
    refine withDensity_congr_ae ((hqp θ).mono fun x hx ↦ ?_)
    simp only [← hx, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have hq (x : X) (hx : 0 < p θ₀ x) (θ : Θ) : q θ x = Real.exp (Real.log (p θ x)) := ite_eq_left hx
  have hpos := ae_pos_withDensity_ofReal (hp θ₀).1
  simp only [← hlaw] at hnorm hident husc hball hR hmax hpos ⊢
  refine tendstoInProbability_mle_of_isCompact_of_nonneg q θ₀
    (fun θ ↦ ((hp θ).1.max aemeasurable_const).congr (hqp θ)) (fun θ x ↦ ?_) hnorm hident ?_
    (fun θ hθ ↦ ?_) θhat R hR fun n ↦ ?_
  · by_cases h : 0 < p θ₀ x
    · exact (hq x h θ).symm ▸ (Real.exp_pos _).le
    · simp only [q, ite_eq_right h, le_max_right]
  · filter_upwards [hpos, husc] with x hx hu
    simpa only [hq x hx, Function.comp_def] using
      Real.continuous_exp.comp_upperSemicontinuous hu Real.exp_monotone
  · obtain ⟨r₀, hr₀, hb⟩ := hball θ hθ
    refine ⟨r₀, hr₀, fun r hr ↦ ⟨(Real.measurable_exp.comp_aemeasurable (hb r hr).1).congr ?_, ?_⟩⟩
    · have : Nonempty (Metric.ball θ r) := ⟨⟨θ, Metric.mem_ball_self hr.1⟩⟩
      filter_upwards [hpos, husc] with x hx hu
      simp only [Function.comp_apply, hq x hx, ← Real.exp_sub]
      refine Real.exp_monotone.map_ciSup_of_continuousAt Real.continuous_exp.continuousAt ?_
      exact (hu.bddAbove_range.range_comp_right Subtype.val).range_comp_left
        (g := fun y ↦ y - Real.log (p θ₀ x)) fun _ _ h ↦ sub_le_sub_right h _
    · refine (lintegral_congr_ae ?_).trans_lt (hb r hr).2
      filter_upwards [hpos] with x hx
      simp only [hq x hx, ← Real.exp_sub, Real.log_exp]
  · filter_upwards [hmax n, Measure.ae_pi_of_ae fun _ : Fin n ↦ hpos] with x hx hx0
    simp only [hq _ (hx0 _), ← Real.exp_sum, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

end TauCeti
