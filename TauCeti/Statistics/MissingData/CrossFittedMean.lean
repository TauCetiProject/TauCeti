/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.MissingData.AugmentedIPW
public import TauCeti.Statistics.Semiparametric.CrossFitting
import TauCeti.Probability.Kernel.Disintegration.AEStronglyMeasurable

/-!
# Cross-fitted estimation of a missing mean

Let `(R, X, Y)` have the law `Q`, missing at random with propensity `π₀`, and let `m₀(X)` be the
regression of `Y` on `X`. The cross-fitted estimator of `E Y` averages the augmented
inverse-probability-weighted estimating function `φ_{m,π}(r, x, y) = m(x) + r (y - m(x)) / π(x)`
over the observed data, where the nuisances `m̂` and `π̂` for the observations of a fold are fitted
to the observed data outside that fold.

If the fitted propensities are bounded below by a constant `δ > 0`, both fitted nuisances are
consistent in `L²`, and the product of their errors is `o_P(n^{-1/2})`, then the estimator is
asymptotically linear: up to `o_P(1)`, `√n (μ̂ - E Y)` is `n^{-1/2} ∑ᵢ (φ_{m₀,π₀}(Oᵢ) - E Y)`, as if
the nuisances were known.

This is the cross-fitting lemma `TauCeti.crossFittedAverage_asymptotically_linear`. Its condition on
the bias is the product bound `TauCeti.abs_integral_aipwScore_sub_le`. Its `L²` condition is the
continuity at `(m₀, π₀)` of the estimating function in the nuisances, which is proved here. Since
`φ_{m,π} - φ_{m₀,π₀} = (m - m₀)(1 - R/π) + R (Y - m₀)(1/π - 1/π₀)` and the last factor is at most
`δ⁻¹` and at most `δ⁻² |π - π₀|`, a truncation of the residual `Y - m₀(X)` is enough; no upper bound
on the propensities is needed.

## Main results

* `TauCeti.exists_eLpNorm_aipwScore_sub_lt`: the estimating function depends continuously in `L²`
  on the nuisances, at `(m₀, π₀)`.
* `TauCeti.crossFittedAverage_aipwScore_asymptotically_linear`: asymptotic linearity of the
  cross-fitted estimator.

## References

* V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
  Double/debiased machine learning for treatment and structural parameters, *The Econometrics
  Journal* 21 (2018), C1–C68.

The theorem corresponds to `crossFittedAverage_missingMean_asymptotically_linear` of B. Braams,
`lean-CKSD`, <https://github.com/bjbraams/lean-CKSD>, `CKSD/Asymptotics/CrossFitting.lean`, which
assumes the `L²` condition on the estimating function.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {X : Type*}

/-- The pointwise bound of the difference of two estimating functions, with the residual
`y - m₀(x)` truncated at the level `M`. -/
private theorem abs_aipwScore_observe_sub_le {m π m₀ π₀ : X → ℝ} {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 ≤ M) {w : Bool × X × ℝ} (hπ : δ ≤ π w.2.1) (hπ₀ : δ ≤ π₀ w.2.1) :
    |aipwScore m π (observe w) - aipwScore m₀ π₀ (observe w)| ≤
      (1 + δ⁻¹) * ‖m w.2.1 - m₀ w.2.1‖ + M * (δ⁻¹ * δ⁻¹) * ‖π w.2.1 - π₀ w.2.1‖ +
        δ⁻¹ * ‖{w : Bool × X × ℝ | M ≤ ‖w.2.2 - m₀ w.2.1‖₊}.indicator
          (fun w ↦ w.2.2 - m₀ w.2.1) w‖ := by
  obtain ⟨r, x, y⟩ := w
  dsimp only at hπ hπ₀
  have hp : 0 < π x := hδ.trans_le hπ
  have hp₀ : 0 < π₀ x := hδ.trans_le hπ₀
  have hδi : 0 ≤ δ⁻¹ := (inv_pos.2 hδ).le
  cases r with
  | false =>
    rw [observe_false, aipwScore_false, aipwScore_false, ← Real.norm_eq_abs, add_assoc]
    exact (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hδi)).trans
      (le_add_of_nonneg_right (by positivity))
  | true =>
    have h : aipwScore m π (observe (true, x, y)) - aipwScore m₀ π₀ (observe (true, x, y)) =
        (1 - (π x)⁻¹) * (m x - m₀ x) + ((π x)⁻¹ - (π₀ x)⁻¹) * (y - m₀ x) := by
      rw [observe_true, aipwScore_true, aipwScore_true]
      ring
    have hi := inv_anti₀ hδ hπ
    have hi₀ := inv_anti₀ hδ hπ₀
    rw [h, ← Real.norm_eq_abs, add_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one, norm_inv, Real.norm_of_nonneg hp.le]
      gcongr
    · rw [norm_mul]
      by_cases hy : M ≤ ‖y - m₀ x‖₊
      · rw [Set.indicator_of_mem (by exact hy)]
        refine le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact abs_sub_le_of_nonneg_of_le (inv_pos.2 hp).le hi (inv_pos.2 hp₀).le hi₀
      · have hd : ‖(π x)⁻¹ - (π₀ x)⁻¹‖ ≤ δ⁻¹ * δ⁻¹ * ‖π x - π₀ x‖ := by
          rw [inv_sub_inv hp.ne' hp₀.ne', div_eq_mul_inv, mul_inv, norm_mul, mul_comm, norm_sub_rev,
            norm_mul, norm_inv, norm_inv, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hp₀.le]
          gcongr
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        calc ‖(π x)⁻¹ - (π₀ x)⁻¹‖ * ‖y - m₀ x‖ ≤ δ⁻¹ * δ⁻¹ * ‖π x - π₀ x‖ * M := by
              gcongr
              exact (not_le.1 hy).le
          _ = M * (δ⁻¹ * δ⁻¹) * ‖π x - π₀ x‖ := by ring

variable [MeasurableSpace X] {Q : Measure (Bool × X × ℝ)} {m₀ π₀ : X → ℝ} {δ : ℝ}

/-- If `max (δ - π₀(X)) 0` has `L²` norm `0`, then `π₀(X) ≥ δ` almost surely. -/
private theorem ae_le_of_eLpNorm_max_sub_eq_zero
    (h : eLpNorm (fun w : Bool × X × ℝ ↦ max (δ - π₀ w.2.1) 0) 2 Q = 0) :
    ∀ᵐ w ∂Q, δ ≤ π₀ w.2.1 := by
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h] with w hw
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq hw)

/-- The amount by which `π₀(X)` falls short of a lower bound of `π(X)` is at most the `L²` distance
of `π(X)` and `π₀(X)`. -/
private theorem eLpNorm_max_sub_le
    (hπ₀ : AEMeasurable (fun w : Bool × X × ℝ ↦ π₀ w.2.1) Q) {π : X → ℝ}
    (hπδ : ∀ᵐ w ∂Q, δ ≤ π w.2.1) :
    eLpNorm (fun w : Bool × X × ℝ ↦ max (δ - π₀ w.2.1) 0) 2 Q ≤
      eLpNorm (fun w : Bool × X × ℝ ↦ π w.2.1 - π₀ w.2.1) 2 Q := by
  refine eLpNorm_mono_ae ((hπ₀.const_sub δ).max aemeasurable_const).aestronglyMeasurable
    (hπδ.mono fun w hw ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_sub_right hw _).trans (Real.le_norm_self _)) (norm_nonneg _)

/-- If functions `π ≥ δ` tend to `π₀` in `L²(Q)`, in probability, then `π₀(X) ≥ δ` almost
surely. -/
private theorem ae_le_of_tendsto_measure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hπ₀ : AEMeasurable (fun w : Bool × X × ℝ ↦ π₀ w.2.1) Q)
    {π : ℕ → Ω → X → ℝ} (hπδ : ∀ n ω x, δ ≤ π n ω x)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ μ {ω | ε ≤
      eLpNorm (fun w : Bool × X × ℝ ↦ π n ω w.2.1 - π₀ w.2.1) 2 Q}) atTop (𝓝 0)) :
    ∀ᵐ w ∂Q, δ ≤ π₀ w.2.1 := by
  refine ae_le_of_eLpNorm_max_sub_eq_zero (by_contra fun hne ↦ ?_)
  obtain ⟨n, hn⟩ := ((h _ (pos_iff_ne_zero.2 hne)).eventually_lt_const zero_lt_one).exists
  refine hn.ne ((congrArg μ (Set.eq_univ_of_forall fun ω ↦ ?_)).trans measure_univ)
  exact eLpNorm_max_sub_le hπ₀ (ae_of_all _ fun w ↦ hπδ n ω _)

/-- A function of finite `L²` norm is almost everywhere measurable. -/
private theorem aemeasurable_of_eLpNorm_two_lt {f : Bool × X × ℝ → ℝ} {η : ℝ≥0∞}
    (h : eLpNorm f 2 Q < η) : AEMeasurable f Q :=
  ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (h.trans_le le_top)).aestronglyMeasurable.aemeasurable

/-- The difference of two estimating functions is almost everywhere measurable if the residual
`Y - m₀(X)`, the propensity `π₀(X)` and the differences of the nuisances are. -/
private theorem aestronglyMeasurable_aipwScore_sub {m π : X → ℝ}
    (hres : AEMeasurable (fun w : Bool × X × ℝ ↦ w.2.2 - m₀ w.2.1) Q)
    (hπ₀ : AEMeasurable (fun w : Bool × X × ℝ ↦ π₀ w.2.1) Q)
    (hm : AEMeasurable (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) Q)
    (hπ : AEMeasurable (fun w : Bool × X × ℝ ↦ π w.2.1 - π₀ w.2.1) Q) :
    AEStronglyMeasurable
      (fun w ↦ aipwScore m π (observe w) - aipwScore m₀ π₀ (observe w)) Q := by
  refine ((hm.add ((((hres.sub hm).div (hπ.add hπ₀)).sub (hres.div hπ₀)).indicator
    (measurable_fst (measurableSet_singleton true)))).congr
      (ae_of_all _ fun w ↦ ?_)).aestronglyMeasurable
  obtain ⟨_ | _, x, y⟩ := w <;> simp [Set.indicator]
  ring

/-- **Continuity of the estimating function in the nuisances.** Let the residual `Y - m₀(X)` be
square integrable and `δ > 0`. Then `φ_{m,π}` is close to `φ_{m₀,π₀}` in `L²(Q)` when `m(X)` and
`π(X)` are close to `m₀(X)` and `π₀(X)` in `L²(Q)` and `π(X) ≥ δ` almost surely. -/
theorem exists_eLpNorm_aipwScore_sub_lt
    (hπ₀ : AEMeasurable (fun w : Bool × X × ℝ ↦ π₀ w.2.1) Q)
    (hres : MemLp (fun w : Bool × X × ℝ ↦ w.2.2 - m₀ w.2.1) 2 Q) (hδ : 0 < δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ m π : X → ℝ, (∀ᵐ w ∂Q, δ ≤ π w.2.1) →
      eLpNorm (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) 2 Q < η →
      eLpNorm (fun w : Bool × X × ℝ ↦ π w.2.1 - π₀ w.2.1) 2 Q < η →
        eLpNorm (fun w ↦ aipwScore m π (observe w) - aipwScore m₀ π₀ (observe w)) 2 Q < ε := by
  -- if `π₀(X) ≥ δ` fails, then no `π(X) ≥ δ` is close to `π₀(X)`
  by_cases h0 : eLpNorm (fun w : Bool × X × ℝ ↦ max (δ - π₀ w.2.1) 0) 2 Q = 0
  swap
  · exact ⟨_, pos_iff_ne_zero.2 h0, fun _ _ hπδ _ hv ↦
      absurd (eLpNorm_max_sub_le hπ₀ hπδ) hv.not_ge⟩
  have hπ₀δ := ae_le_of_eLpNorm_max_sub_eq_zero h0
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr3 : (r : ℝ≥0∞) / 3 ≠ 0 := (ENNReal.div_pos hr.ne' (by simp)).ne'
  -- truncate the residual at a level `M` with a small tail
  obtain ⟨M, hM, htail⟩ := hres.eLpNorm_indicator_norm_ge_pos_le
    (ENNReal.div_pos hr3 (ENNReal.ofReal_ne_top (r := δ⁻¹)))
  refine ⟨min (r / 3 / ENNReal.ofReal (1 + δ⁻¹)) (r / 3 / ENNReal.ofReal (M * (δ⁻¹ * δ⁻¹))),
    lt_min (ENNReal.div_pos hr3 ENNReal.ofReal_ne_top) (ENNReal.div_pos hr3 ENNReal.ofReal_ne_top),
    fun m π hπδ hu hv ↦ lt_of_le_of_lt ?_ hrε⟩
  have hum := aemeasurable_of_eLpNorm_two_lt hu
  have hvm := aemeasurable_of_eLpNorm_two_lt hv
  have hδi : 0 < δ⁻¹ := inv_pos.2 hδ
  set T := {w : Bool × X × ℝ | M ≤ ‖w.2.2 - m₀ w.2.1‖₊}.indicator fun w ↦ w.2.2 - m₀ w.2.1
  have hr := hres.aestronglyMeasurable
  have hT : AEStronglyMeasurable T Q := hr.indicator₀
    (nullMeasurableSet_le aemeasurable_const hr.aemeasurable.nnNorm.coe_nnreal_real)
  have hmul {c : ℝ} (hc : 0 ≤ c) {f : Bool × X × ℝ → ℝ} (hf : AEStronglyMeasurable f Q)
      (h : eLpNorm f 2 Q ≤ r / 3 / ENNReal.ofReal c) :
      eLpNorm (fun w ↦ c * ‖f w‖) 2 Q ≤ r / 3 := by
    rw [← eLpNorm_norm f hf] at h
    refine (eLpNorm_const_smul c (fun w ↦ ‖f w‖) 2 Q).trans_le ?_
    rw [Real.eNorm_of_nonneg hc]
    exact (mul_le_mul_right h _).trans ENNReal.mul_div_le
  refine (eLpNorm_mono_ae_real
    (aestronglyMeasurable_aipwScore_sub hr.aemeasurable hπ₀ hum hvm) ?_).trans
    ((eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add
      (hmul (by positivity) hum.aestronglyMeasurable (hu.le.trans (min_le_left _ _)))
      (hmul (by positivity) hvm.aestronglyMeasurable (hv.le.trans (min_le_right _ _)))))
      (hmul hδi.le hT htail)).trans_eq (ENNReal.add_thirds _)))
  filter_upwards [hπδ, hπ₀δ] with w h h₀
  exact abs_aipwScore_observe_sub_le hδ hM.le h h₀

/-- The estimating function with the true nuisances has the mean `E Y` if the lower bound of the
propensity holds almost surely. -/
private theorem integral_aipwScore_eq_of_ae [IsFiniteMeasure Q]
    (hmar : IsMissingAtRandom Q π₀) (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q)
    (hm₀ : Measurable m₀) (hm₀i : Integrable (fun w : Bool × X × ℝ ↦ m₀ w.2.1) Q)
    (hreg : ∀ A : Set X, MeasurableSet A →
      ∫ w in {w | w.2.1 ∈ A}, w.2.2 ∂Q = ∫ w in {w | w.2.1 ∈ A}, m₀ w.2.1 ∂Q)
    (hδ : 0 < δ) (hπ₀δ : ∀ᵐ w ∂Q, δ ≤ π₀ w.2.1) :
    ∫ w, aipwScore m₀ π₀ (observe w) ∂Q = ∫ w, w.2.2 ∂Q := by
  have hπ₀ := hmar.measurable
  -- `max δ π₀` has the lower bound everywhere, and it is almost surely equal to `π₀`
  refine (integral_congr_ae ?_).trans
    ((integral_aipwScore_eq Q π₀ m₀ hmar hY hm₀ hreg hm₀i).2 (fun x ↦ max δ (π₀ x))
      (by fun_prop) δ hδ fun x ↦ le_max_left _ _)
  filter_upwards [hπ₀δ] with w hw
  simp only [aipwScore_observe, max_eq_right hw]

/-- The product bound on the bias, for a multiple `t` of the bias that is at least `ε`. -/
private theorem ofReal_mul_le_of_le_mul_abs_integral_aipwScore_sub [IsFiniteMeasure Q]
    (hmar : IsMissingAtRandom Q π₀) (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q)
    (hm₀ : Measurable m₀) (hm₀i : Integrable (fun w : Bool × X × ℝ ↦ m₀ w.2.1) Q)
    (hreg : ∀ A : Set X, MeasurableSet A →
      ∫ w in {w | w.2.1 ∈ A}, w.2.2 ∂Q = ∫ w in {w | w.2.1 ∈ A}, m₀ w.2.1 ∂Q)
    {m π : X → ℝ} (hπ : Measurable π) (hδ : 0 < δ) (hπδ : ∀ x, δ ≤ π x)
    (hu : eLpNorm (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) 2 Q ≠ ∞) {t ε : ℝ} (ht : 0 ≤ t)
    (h : ε ≤ t * |∫ w, aipwScore m π (observe w) ∂Q - ∫ w, w.2.2 ∂Q|) :
    ENNReal.ofReal (δ * ε) ≤
      ENNReal.ofReal t * eLpNorm (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) 2 Q *
        eLpNorm (fun w : Bool × X × ℝ ↦ π w.2.1 - π₀ w.2.1) 2 Q := by
  have hu2 : MemLp (fun w : Bool × X × ℝ ↦ m w.2.1 - m₀ w.2.1) 2 Q :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hu)
  have hbias := abs_integral_aipwScore_sub_le Q π₀ m₀ m π hmar hY hm₀ hreg
    (((hu2.integrable one_le_two).add hm₀i).congr (ae_of_all _ fun w ↦ sub_add_cancel _ _))
    hπ δ hδ hπδ hm₀i
  have hδδ : ENNReal.ofReal δ * ENNReal.ofReal δ⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hδ.le, mul_inv_cancel₀ hδ.ne', ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul hδ.le]
  grw [h, ENNReal.ofReal_mul ht, hbias]
  refine le_of_eq (Eq.trans ?_ (one_mul _))
  rw [← hδδ]
  ring

/-- A function `f` with `f(X)` almost everywhere measurable for `Q` has a measurable version `g`,
and the `L²` distances to `f(X)` and `g(X)` are equal. -/
private theorem exists_measurable_ae_eq [IsFiniteMeasure Q] {f : X → ℝ}
    (hf : AEStronglyMeasurable (fun w : Bool × X × ℝ ↦ f w.2.1) Q) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ᵐ w ∂Q, f w.2.1 = g w.2.1) ∧
      ∀ h : X → ℝ, eLpNorm (fun w : Bool × X × ℝ ↦ h w.2.1 - f w.2.1) 2 Q =
        eLpNorm (fun w : Bool × X × ℝ ↦ h w.2.1 - g w.2.1) 2 Q := by
  -- the equivalence that moves `X` to the front
  let e : Bool × X × ℝ ≃ᵐ X × Bool × ℝ :=
    (MeasurableEquiv.prodAssoc.symm.trans (.prodCongr .prodComm (.refl ℝ))).trans .prodAssoc
  have h := aestronglyMeasurable_comp_fst_iff.1
    ((e.measurableEmbedding.aestronglyMeasurable_map_iff (g := fun p ↦ f p.1)).2 hf)
  have hfg : ∀ᵐ w ∂Q, f w.2.1 = h.mk f w.2.1 :=
    ae_of_ae_map e.measurable.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h.ae_eq_mk)
  exact ⟨h.mk f, h.stronglyMeasurable_mk.measurable, hfg,
    fun _ ↦ eLpNorm_congr_ae (hfg.mono fun w hw ↦ by simp only [hw])⟩

/-- **Asymptotic linearity of the cross-fitted estimator of a missing mean.** Let the full data
`(Rᵢ, Xᵢ, Yᵢ)` be i.i.d. with law `Q`, missing at random with propensity `π₀`, let `m₀(X)` be the
regression of `Y` on `X`, and let the residual `Y - m₀(X)` be square integrable. The nuisances
`(m̂, π̂) = fit n k` of fold `k` are computed from the observed data outside the fold, with `π̂ ≥ δ`
for a constant `δ > 0`. If on every fold the `L²` errors of `m̂` and `π̂` tend to `0` in probability
and their product is `o_P(n^{-1/2})`, then the average of the estimating function `φ_{m̂,π̂}`
satisfies `√n (average - E Y) = n^{-1/2} ∑ᵢ (φ_{m₀,π₀}(Oᵢ) - E Y) + o_P(1)`, where `Oᵢ` is the
observed part of `(Rᵢ, Xᵢ, Yᵢ)`. -/
theorem crossFittedAverage_aipwScore_asymptotically_linear {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : ℕ → Ω → Bool × X × ℝ} (hiid : IsIndependentIdenticallyDistributed μ W Q)
    (hmar : IsMissingAtRandom Q π₀) (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q)
    (hres : MemLp (fun w : Bool × X × ℝ ↦ w.2.2 - m₀ w.2.1) 2 Q)
    (hreg : ∀ A : Set X, MeasurableSet A →
      ∫ w in {w | w.2.1 ∈ A}, w.2.2 ∂Q = ∫ w in {w | w.2.1 ∈ A}, m₀ w.2.1 ∂Q)
    {K : ℕ} (s : ∀ n, SampleSplit n K)
    (fit : ∀ n (k : Fin K), ((s n).training k → Bool × X × ℝ) → (X → ℝ) × (X → ℝ))
    (hfitm : ∀ n (k : Fin K),
      Measurable fun p : ((s n).training k → Bool × X × ℝ) × X ↦ (fit n k p.1).1 p.2)
    (hfitπ : ∀ n (k : Fin K),
      Measurable fun p : ((s n).training k → Bool × X × ℝ) × X ↦ (fit n k p.1).2 p.2)
    (hδ : 0 < δ) (hπδ : ∀ n k p x, δ ≤ (fit n k p).2 x)
    (hmconv : ∀ k : Fin K, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ μ {ω | ε ≤
      eLpNorm (fun w : Bool × X × ℝ ↦
        (fit n k fun j ↦ observe (W j.val ω)).1 w.2.1 - m₀ w.2.1) 2 Q}) atTop (𝓝 0))
    (hπconv : ∀ k : Fin K, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ μ {ω | ε ≤
      eLpNorm (fun w : Bool × X × ℝ ↦
        (fit n k fun j ↦ observe (W j.val ω)).2 w.2.1 - π₀ w.2.1) 2 Q}) atTop (𝓝 0))
    (hrate : ∀ k : Fin K, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun (n : ℕ) ↦ μ {ω | ε ≤
      ENNReal.ofReal √n *
        eLpNorm (fun w : Bool × X × ℝ ↦
          (fit n k fun j ↦ observe (W j.val ω)).1 w.2.1 - m₀ w.2.1) 2 Q *
        eLpNorm (fun w : Bool × X × ℝ ↦
          (fit n k fun j ↦ observe (W j.val ω)).2 w.2.1 - π₀ w.2.1) 2 Q}) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦
      √n * (crossFittedAverage (s n) (fit n) (fun h ↦ aipwScore h.1 h.2)
          (fun i ↦ observe (W i ω)) - ∫ w, w.2.2 ∂Q)
        - (√n)⁻¹ * ∑ i : Fin n, (aipwScore m₀ π₀ (observe (W i ω)) - ∫ w, w.2.2 ∂Q)) atTop
      (fun _ ↦ 0) := by
  have := hiid.isProbabilityMeasure 0
  have hπ₀X : AEMeasurable (fun w : Bool × X × ℝ ↦ π₀ w.2.1) Q :=
    (hmar.measurable.comp (by fun_prop)).aemeasurable
  have hm₀i : Integrable (fun w : Bool × X × ℝ ↦ m₀ w.2.1) Q :=
    (hY.sub (hres.integrable one_le_two)).congr (ae_of_all _ fun w ↦ sub_sub_cancel _ _)
  have := hiid.iIndepFun.isProbabilityMeasure
  -- replace `m₀` by a measurable version
  wlog hm₀ : Measurable m₀ generalizing m₀
  · obtain ⟨m₁, hm₁, h, hL⟩ := exists_measurable_ae_eq hm₀i.aestronglyMeasurable
    simp only [hL] at hmconv hrate
    refine (this (hres.ae_eq (h.mono fun w hw ↦ by simp only [hw]))
      (fun A hA ↦ (hreg A hA).trans (integral_congr_ae (ae_restrict_of_ae h)))
      hmconv hrate (hm₀i.congr h) hm₁).congr_left fun n ↦ ?_
    filter_upwards [ae_all_iff.2 fun i ↦ ae_of_ae_map (hiid.measurable i).aemeasurable
      ((hiid.map_eq i).symm ▸ h)] with ω hω
    simp only [aipwScore_observe, hω]
  have hπ₀δ := ae_le_of_tendsto_measure hπ₀X (fun n _ ↦ hπδ n ((s 1).fold 0) _)
    (hπconv ((s 1).fold 0))
  have hmean := integral_aipwScore_eq_of_ae hmar hY hm₀ hm₀i hreg hδ hπ₀δ
  have hobs (n : ℕ) (k : Fin K) : Measurable fun p : ((s n).training k → Bool × X × ℝ) ×
      (Bool × X × ℝ) ↦ ((fun j ↦ observe (p.1 j), (observe p.2).2.1) :
        ((s n).training k → Bool × X × ℝ) × X) := by fun_prop
  have h := crossFittedAverage_asymptotically_linear hiid
    (fun h w ↦ aipwScore h.1 h.2 (observe w)) (m₀, π₀)
    (integrable_aipwScore_observe hY hm₀i hπ₀X hδ hπ₀δ) s
    (fun n k z ↦ fit n k fun j ↦ observe (z j)) ?_ ?_ ?_
  · simpa only [crossFittedAverage_def, hmean] using h
  · intro n k
    exact ((hfitm n k).comp (hobs n k)).aipwScore ((hfitπ n k).comp (hobs n k)) (by fun_prop)
  · intro k ε hε
    obtain ⟨η, hη, hlt⟩ := exists_eLpNorm_aipwScore_sub_lt hπ₀X hres hδ hε
    have hlim := (hmconv k η hη).add (hπconv k η hη)
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt'
    exact hω.not_gt (hlt _ _ (ae_of_all _ fun w ↦ hπδ n k _ _) hlt'.1 hlt'.2)
  · refine fun k ↦ tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
    have hlim := (hrate k (ENNReal.ofReal (δ * ε)) (ENNReal.ofReal_pos.2 (mul_pos hδ hε))).add
      (hmconv k ∞ ENNReal.zero_lt_top)
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero, top_le_iff] at hω ⊢
    refine or_iff_not_imp_right.2 fun hu ↦ ?_
    rw [hmean, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at hω
    exact ofReal_mul_le_of_le_mul_abs_integral_aipwScore_sub hmar hY hm₀ hm₀i hreg
      ((hfitπ n k).comp measurable_prodMk_left) hδ (hπδ n k _) hu (Real.sqrt_nonneg _) hω

end TauCeti
