/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.MissingData.AugmentedIPW
public import TauCeti.Statistics.Semiparametric.CrossFitting
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.LpSeminorm
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Cross-fitted estimation of a missing mean

Let `(R, X, Y)` have the law `Q`, missing at random with propensity `π₀`, and let `m₀(X)` be the
regression of `Y` on `X`. The cross-fitted estimator of `E Y` averages the augmented
inverse-probability-weighted estimating function `φ_{m,π}(r, x, y) = m(x) + r (y - m(x)) / π(x)`
over the observed data, where the nuisances `m̂` and `π̂` for the observations of a fold are fitted
to the observed data outside that fold. The splits are deterministic with a fixed number `K`
of folds independent of `n`.

Assume i.i.d. full observations, integrable `Y`, square-integrable residual `Y - m₀(X)` and
joint measurability of each fit in the training data and covariate. Suppose that with probability
tending to one the fitted propensities are bounded below by a constant `δ > 0` for almost every
covariate. If both fitted nuisances are consistent in `L²` and the product of their errors
in conjugate norms
is `o_P(n^{-1/2})`, then the estimator is
asymptotically linear: up to `o_P(1)`, `√n (μ̂ - E Y)` is `n^{-1/2} ∑ᵢ (φ_{m₀,π₀}(Oᵢ) - E Y)`, as if
the nuisances were known.

This is the cross-fitting lemma `TauCeti.crossFittedAverage_asymptotically_linear`. Its condition on
the bias is the product bound `TauCeti.abs_integral_aipwScore_sub_le`. Its `L²` condition is the
continuity at `(m₀, π₀)` of the estimating function in the nuisances, proved in
`AEMeasurable.exists_eLpNorm_aipwScore_sub_lt`. Since
`φ_{m,π} - φ_{m₀,π₀} = (m - m₀)(1 - R/π) + R (Y - m₀)(1/π - 1/π₀)` and the last factor is at most
`δ⁻¹` and at most `δ⁻² |π - π₀|`, a truncation of the residual `Y - m₀(X)` is enough; no upper bound
on the propensities is needed.

## Main results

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

variable [MeasurableSpace X] {Q : Measure (Bool × X × ℝ)} {m₀ π₀ : X → ℝ} {δ : ℝ}

/-- **Asymptotic linearity of the cross-fitted estimator of a missing mean.** Let the full data
`(Rᵢ, Xᵢ, Yᵢ)` be i.i.d. with law `Q`, missing at random with propensity `π₀`, let `m₀(X)` be the
regression of integrable `Y` on `X`, and let `Y - m₀(X)` be square integrable.
Use deterministic splits with a fixed number `K` of folds independent of `n`.
The nuisance estimates `(m̂, π̂) = fit n k` are jointly measurable in the observed training data
outside fold `k` and the covariate, with `π̂ ≥ δ` for almost every covariate
with probability tending to one on each fold, for a constant `δ > 0`.
If on every fold the `L²` errors of `m̂` and `π̂` tend to `0` in probability
and `‖m̂ - m₀‖_q ‖π̂ - π₀‖_p = o_P(n^{-1/2})` for Hölder conjugates `p, q`, then the average of
the estimating function `φ_{m̂,π̂}`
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
    (hδ : 0 < δ) (hπδ : ∀ k, Tendsto (fun n ↦ μ {ω | ¬ ∀ᵐ w ∂Q,
      δ ≤ (fit n k fun j ↦ observe (W j.val ω)).2 w.2.1}) atTop (𝓝 0))
    (hmconv : ∀ k : Fin K, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ μ {ω | ε ≤
      eLpNorm (fun w : Bool × X × ℝ ↦
        (fit n k fun j ↦ observe (W j.val ω)).1 w.2.1 - m₀ w.2.1) 2 Q}) atTop (𝓝 0))
    (hπconv : ∀ k : Fin K, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ μ {ω | ε ≤
      eLpNorm (fun w : Bool × X × ℝ ↦
        (fit n k fun j ↦ observe (W j.val ω)).2 w.2.1 - π₀ w.2.1) 2 Q}) atTop (𝓝 0))
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hrate : ∀ k : Fin K, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun (n : ℕ) ↦ μ {ω | ε ≤
      ENNReal.ofReal √n *
        eLpNorm (fun w : Bool × X × ℝ ↦
          (fit n k fun j ↦ observe (W j.val ω)).1 w.2.1 - m₀ w.2.1) q Q *
        eLpNorm (fun w : Bool × X × ℝ ↦
          (fit n k fun j ↦ observe (W j.val ω)).2 w.2.1 - π₀ w.2.1) p Q}) atTop (𝓝 0)) :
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
  have hπ₀δ := ae_le_of_tendsto_measure_eLpNorm_sub two_ne_zero
    (hπδ ((s 1).fold 0)) (hπconv ((s 1).fold 0))
  have hmean := (integral_aipwScore_eq Q π₀ hmar hY).1
    (hπ₀δ.mono fun _ hw ↦ hδ.trans_le hw) m₀ hm₀i
  have hobs (n : ℕ) (k : Fin K) : Measurable fun p : ((s n).training k → Bool × X × ℝ) ×
      (Bool × X × ℝ) ↦ ((fun j ↦ observe (p.1 j), (observe p.2).2.1) :
        ((s n).training k → Bool × X × ℝ) × X) := by fun_prop
  have hunion {A B : ℕ → Set Ω} (ha : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0))
      (hb : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ μ (A n ∪ B n)) atTop (𝓝 0) :=
    tendsto_measure_of_ae_subset_union ha hb (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ id)
  have h := crossFittedAverage_asymptotically_linear hiid
    (fun h w ↦ aipwScore h.1 h.2 (observe w)) (m₀, π₀)
    (hY.aipwScore_observe hm₀i hπ₀X hδ hπ₀δ) s
    (fun n k z ↦ fit n k fun j ↦ observe (z j)) ?_ ?_ ?_
  · simpa only [crossFittedAverage_def, hmean] using h
  · intro n k
    exact ((hfitm n k).comp (hobs n k)).aipwScore ((hfitπ n k).comp (hobs n k)) (by fun_prop)
  · intro k ε hε
    obtain ⟨η, hη, hlt⟩ := hπ₀X.exists_eLpNorm_aipwScore_sub_lt hres hδ hε
    refine tendsto_measure_of_ae_subset_union (hπδ k)
      (hunion (hmconv k η hη) (hπconv k η hη))
      (.of_forall fun n ↦ ae_of_all _ fun ω hω ↦ or_iff_not_imp_left.2 fun hpos ↦ ?_)
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt'
    exact hω.not_gt (hlt _ _ (not_not.mp hpos) hlt'.1 hlt'.2)
  · refine fun k ↦ tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
    refine tendsto_measure_of_ae_subset_union (hπδ k) (hunion
      (hrate k (ENNReal.ofReal (δ * ε)) (ENNReal.ofReal_pos.2 (mul_pos hδ hε)))
      (hmconv k ∞ ENNReal.zero_lt_top))
      (.of_forall fun n ↦ ae_of_all _ fun ω hω ↦ or_iff_not_imp_left.2 fun hpos ↦ ?_)
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero, top_le_iff] at hω ⊢
    refine or_iff_not_imp_right.2 fun hu ↦ ?_
    rw [hmean, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at hω
    exact hmar.ofReal_mul_le_of_le_mul_abs_integral_aipwScore_sub (p := p) (q := q)
      hY hm₀i hreg
      (((hfitπ n k).comp measurable_prodMk_left).comp
        (measurable_fst.comp measurable_snd)).aemeasurable
      hδ (not_not.mp hpos) (hm₀i.of_eLpNorm_sub_lt_top one_le_two (lt_top_iff_ne_top.2 hu)) hω

end TauCeti
