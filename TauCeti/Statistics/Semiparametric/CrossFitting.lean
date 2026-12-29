/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Independence.IdenticallyDistributed
import Mathlib.Probability.Independence.Process.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Moments.Sample.Chebyshev

/-!
# Sample splitting and the cross-fitting lemma

A *sample split* labels the observations `1, …, n` by `K` folds. In *cross-fitting* the nuisance
parameter of an estimating function `φ` is estimated, for the observations of a fold, from the
observations outside that fold, the *training sample* of the fold. The fitted nuisance is then
independent of the observations at which it is used.

The cross-fitting lemma says that this replaces empirical process conditions on the estimated
functions by two conditions for each fold, both with the fitted nuisance held fixed: the fitted
function converges to the true one in `L²(P)`, in probability, and the bias of its mean is
`o_P(n^{-1/2})`. Then the cross-fitted average has the same expansion, up to `o_P(n^{-1/2})`, as the
average with the true nuisance. The number of folds is fixed, the split is not random, and there is
no condition on the sizes of the folds.

For the proof, the difference of the two averages is split by folds. The centred sum over a fold
is small by Chebyshev's inequality given the training sample, and the remaining part is at most the
bias.

## Main definitions

* `TauCeti.SampleSplit n K`: a labelling of `Fin n` by `K` folds.
* `TauCeti.SampleSplit.training s k`: the indices of the observations outside fold `k`.
* `TauCeti.crossFittedAverage s fit φ o`: the average of `φ` over the sample `o`, where each
  observation is evaluated with the nuisance fitted to the training sample of its fold.

## Main results

* `TauCeti.SampleSplit.indepFun_training`, `TauCeti.indepFun_restrict_training`: the training sample
  of a fold is independent of the observations in the fold, for independent observations and for the
  coordinates of a product measure.
* `TauCeti.crossFittedAverage_asymptotically_linear`: the cross-fitting lemma.

## References

* V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
  Double/debiased machine learning for treatment and structural parameters, *The Econometrics
  Journal* 21 (2018), C1–C68.

The proof of the cross-fitting lemma is adapted from B. Braams, `lean-CKSD`,
<https://github.com/bjbraams/lean-CKSD>, `CKSD/Asymptotics/CrossFitting.lean`
(`crossFittedAverage_missingMean_asymptotically_linear`), which treats the estimating function of a
mean with missing observations.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Sample splits -/

/-- A labelling of the observations `Fin n` by `K` folds. -/
@[ext]
structure SampleSplit (n K : ℕ) where
  /-- The fold of each observation. -/
  fold : Fin n → Fin K

namespace SampleSplit

variable {n K : ℕ} (s : SampleSplit n K) (k : Fin K)

/-- The training indices of fold `k`: the observations outside it. -/
abbrev training : Type :=
  {i : Fin n // s.fold i ≠ k}

/-- For independent observations, the training sample of fold `k` is independent of the
observations in fold `k`. -/
theorem indepFun_training {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    {μ : Measure Ω} {X : Fin n → Ω → O} (hX : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ) :
    IndepFun (fun ω (j : s.training k) ↦ X j.val ω)
      (fun ω (j : {i : Fin n // s.fold i = k}) ↦ X j.val ω) μ :=
  hX.indepFun_set₀ (I := {i | s.fold i ≠ k}) (J := {i | s.fold i = k})
    (Set.disjoint_left.2 fun _ hi hi' ↦ hi hi') hm

end SampleSplit

/-- Restriction to the training indices of a fold is measurable, and under the product law the
training sample of fold `k` is independent of the observations in fold `k`. -/
theorem indepFun_restrict_training {O : Type*} [MeasurableSpace O] (P : Measure O)
    [IsProbabilityMeasure P] {n K : ℕ} (s : SampleSplit n K) (k : Fin K) :
    Measurable (fun (x : Fin n → O) (j : s.training k) ↦ x j.val) ∧
      IndepFun (fun (x : Fin n → O) (j : s.training k) ↦ x j.val)
        (fun (x : Fin n → O) (j : {i : Fin n // s.fold i = k}) ↦ x j.val)
        (Measure.pi fun _ : Fin n ↦ P) :=
  ⟨.of_eval fun j ↦ measurable_pi_apply j.val,
    s.indepFun_training k P.isIndependentIdenticallyDistributed_eval_pi.iIndepFun
      fun i ↦ (measurable_pi_apply i).aemeasurable⟩

/-! ### Cross-fitted averages -/

/-- The cross-fitted average `n⁻¹ ∑ᵢ φ (fit kᵢ oᵢ') (o i)` of an estimating function `φ`:
observation `i`, in the fold `kᵢ`, is evaluated with the nuisance fitted on the training sample
`oᵢ'` of that fold. It is `0` for `n = 0`. -/
noncomputable def crossFittedAverage {O H : Type*} {n K : ℕ} (s : SampleSplit n K)
    (fit : ∀ k : Fin K, (s.training k → O) → H) (φ : H → O → ℝ) (o : Fin n → O) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, φ (fit (s.fold i) fun j ↦ o j.val) (o i)

/-- The defining equation of `TauCeti.crossFittedAverage`. -/
theorem crossFittedAverage_def {O H : Type*} {n K : ℕ} (s : SampleSplit n K)
    (fit : ∀ k : Fin K, (s.training k → O) → H) (φ : H → O → ℝ) (o : Fin n → O) :
    crossFittedAverage s fit φ o = (n : ℝ)⁻¹ * ∑ i, φ (fit (s.fold i) fun j ↦ o j.val) (o i) :=
  (rfl)

/-- If the nuisance does not depend on the training sample, then the cross-fitted average is the
sample mean. -/
@[simp]
theorem crossFittedAverage_const {O H : Type*} {n K : ℕ} (s : SampleSplit n K) (h : H)
    (φ : H → O → ℝ) (o : Fin n → O) :
    crossFittedAverage s (fun _ _ ↦ h) φ o = (n : ℝ)⁻¹ * ∑ i, φ h (o i) :=
  crossFittedAverage_def s _ φ o

/-! ### The cross-fitting lemma -/

/-- The decomposition by folds of the difference between a cross-fitted average and the average with
the true nuisance. Here `G k i` is the difference of the fitted function of fold `k` and the true
one at observation `i`, and `c k` is arbitrary; it will be the mean of this difference. -/
private theorem inv_sqrt_mul_sum_eq {n K : ℕ} (s : SampleSplit n K) (G : Fin K → Fin n → ℝ)
    (c : Fin K → ℝ) :
    (√n)⁻¹ * ∑ i, G (s.fold i) i =
      ∑ k, ((√n)⁻¹ * ∑ i : {i : Fin n // s.fold i = k}, (G k i - c k) +
        (√n)⁻¹ * (Fintype.card {i : Fin n // s.fold i = k} * c k)) := by
  have h (k : Fin K) : ∑ i : {i : Fin n // s.fold i = k}, (G k i - c k) +
      Fintype.card {i : Fin n // s.fold i = k} * c k =
        ∑ i : {i : Fin n // s.fold i = k}, G (s.fold i) i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_add_cancel]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [i.property]
  simp only [← mul_add, h, ← Finset.mul_sum]
  rw [Fintype.sum_fiberwise s.fold fun i ↦ G (s.fold i) i]

/-- Centring and scaling the cross-fitted average and the average of a function `g` by the same
constant `c` leaves the scaled sum of the differences. -/
private theorem sqrt_mul_crossFittedAverage_sub {O H : Type*} {n K : ℕ} (s : SampleSplit n K)
    (fit : ∀ k : Fin K, (s.training k → O) → H) (φ : H → O → ℝ) (g : O → ℝ) (o : Fin n → O)
    (c : ℝ) :
    √n * (crossFittedAverage s fit φ o - c) - (√n)⁻¹ * ∑ i, (g (o i) - c) =
      (√n)⁻¹ * ∑ i, (φ (fit (s.fold i) fun j ↦ o j.val) (o i) - g (o i)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
  simp only [crossFittedAverage_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  generalize √(n : ℝ) = r at hs hsq ⊢
  rw [hsq]
  field_simp
  ring

variable {Ω O H : Type*} [MeasurableSpace Ω] [MeasurableSpace O] {μ : Measure Ω}
  {P : Measure O} {W : ℕ → Ω → O} {K : ℕ}

/-- The centred sum over a fold, divided by `√n`, tends to `0` in probability if the `L²(P)` norm of
the function that is summed does. -/
private theorem tendstoInMeasure_fold_sum (hiid : IsIndependentIdenticallyDistributed μ W P)
    (s : ∀ n, SampleSplit n K) (k : Fin K) {G : ∀ n, ((s n).training k → O) → O → ℝ}
    (hG : ∀ n, Measurable (Function.uncurry (G n)))
    (hL2 : ∀ η : ℝ≥0, 0 < η → Tendsto (fun n ↦
      μ {ω | η < eLpNorm (G n fun j ↦ W j.val ω) 2 P}) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ i : {i : Fin n // (s n).fold i = k},
      (G n (fun j ↦ W j.val ω) (W i ω) - ∫ o, G n (fun j ↦ W j.val ω) o ∂P)) atTop
      (fun _ ↦ 0) := by
  -- Chebyshev's inequality for the fold, given the training sample
  have hbound {ε : ℝ} (hε : 0 < ε) (η : ℝ≥0) {n : ℕ} (hn : 0 < n) :
      μ {ω | ε ≤ ‖(√n)⁻¹ * ∑ i : {i : Fin n // (s n).fold i = k},
        (G n (fun j ↦ W j.val ω) (W i ω) - ∫ o, G n (fun j ↦ W j.val ω) o ∂P) - 0‖} ≤
      μ {ω | η < eLpNorm (G n fun j ↦ W j.val ω) 2 P} +
        (η : ℝ≥0∞) ^ 2 / ENNReal.ofReal ε ^ 2 := by
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    have hn' := hiid.precomp (g := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective
    have h := (hn'.precomp (g := fun i : {i : Fin n // (s n).fold i = k} ↦ i.val)
      Subtype.val_injective).measure_le_abs_sum_sub_integral_le
        (Measurable.of_eval fun j ↦ hiid.measurable _).aemeasurable
        ((s n).indepFun_training k hn'.iIndepFun fun i ↦ (hn'.measurable i).aemeasurable) (hG n)
        (mul_pos hε hs) η
    refine (measure_mono fun ω hω ↦ ?_).trans (h.trans (add_le_add_right ?_ _))
    · rwa [Set.mem_ofPred_eq, sub_zero, norm_mul, norm_inv, Real.norm_of_nonneg hs.le,
        inv_mul_eq_div, le_div_iff₀ hs] at hω
    · -- the fold has at most `n` members
      have hsq : ENNReal.ofReal (ε * √n) ^ 2 = n * ENNReal.ofReal ε ^ 2 := by
        rw [ENNReal.ofReal_mul' (Real.sqrt_nonneg _), mul_pow, ← ENNReal.ofReal_pow
          (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n), ENNReal.ofReal_natCast, mul_comm]
      have hcard : (Fintype.card {i : Fin n // (s n).fold i = k} : ℝ≥0∞) ≤ n := by
        exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
      rw [hsq]
      calc (Fintype.card {i : Fin n // (s n).fold i = k} : ℝ≥0∞) * (η : ℝ≥0∞) ^ 2 /
            (n * ENNReal.ofReal ε ^ 2)
          ≤ n * (η : ℝ≥0∞) ^ 2 / (n * ENNReal.ofReal ε ^ 2) := by gcongr
        _ = (η : ℝ≥0∞) ^ 2 / ENNReal.ofReal ε ^ 2 :=
          ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n)
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ tendsto_measure_of_le_ofReal_div_sq_add
    (ε := ε) (B := fun δ n ↦ μ {ω | (√δ).toNNReal < eLpNorm (G n fun j ↦ W j.val ω) 2 P})
    (fun δ hδ ↦ hL2 _ (Real.toNNReal_pos.2 (Real.sqrt_pos.2 hδ))) ?_
  intro δ hδ n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hε.not_ge]
  have hsq : ENNReal.ofReal δ = ENNReal.ofReal (√δ) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hδ.le]
  rw [add_comm, ENNReal.ofReal_div_of_pos (pow_pos hε 2), ENNReal.ofReal_pow hε.le, hsq]
  exact hbound hε (√δ).toNNReal hn

/-- Weighting by the relative size of a fold, which is at most `1`, preserves the condition on the
bias. -/
private theorem tendstoInMeasure_card_mul (s : ∀ n, SampleSplit n K) (k : Fin K) {b : ℕ → Ω → ℝ}
    (hb : TendstoInMeasure μ (fun (n : ℕ) ω ↦ √n * b n ω) atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦
      (√n)⁻¹ * (Fintype.card {i : Fin n // (s n).fold i = k} * b n ω)) atTop (fun _ ↦ 0) := by
  refine TendstoInMeasure.of_norm_le_mul (K := 1) (g := fun n ω ↦ ‖√n * b n ω‖) ?_
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_)
  · simpa only [norm_zero, Pi.zero_def] using hb.uniformContinuous_comp uniformContinuous_norm
  simp only [one_mul, norm_mul, norm_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine inv_mul_le_of_le_mul₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)

/-- **The cross-fitting lemma.** Let `W` be i.i.d. with law `P` and let `φ h₀` be integrable.
Suppose that for every fold, with the fitted nuisance held fixed, the fitted function converges to
`φ h₀` in `L²(P)`, in probability, and the difference of the means is `o_P(n^{-1/2})`. Then the
cross-fitted average has the expansion
`√n (crossFittedAverage - ∫ φ h₀ dP) = n^{-1/2} ∑ᵢ (φ h₀ (Wᵢ) - ∫ φ h₀ dP) + o_P(1)` of the average
with the true nuisance `h₀`. There is no condition on the sizes of the folds. The `L²(P)` distance
in `hL2` is an extended real number; it may be infinite, on events of vanishing probability. -/
theorem crossFittedAverage_asymptotically_linear
    (hiid : IsIndependentIdenticallyDistributed μ W P) (φ : H → O → ℝ) (h₀ : H)
    (hφ₀ : Integrable (φ h₀) P) (s : ∀ n, SampleSplit n K)
    (fit : ∀ n (k : Fin K), ((s n).training k → O) → H)
    (hfit : ∀ n (k : Fin K), Measurable fun p : ((s n).training k → O) × O ↦ φ (fit n k p.1) p.2)
    (hL2 : ∀ k : Fin K, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ μ {ω | ε ≤
      eLpNorm (fun o ↦ φ (fit n k fun j ↦ W j.val ω) o - φ h₀ o) 2 P}) atTop (𝓝 0))
    (hbias : ∀ k : Fin K, TendstoInMeasure μ (fun (n : ℕ) ω ↦ √n *
      (∫ o, φ (fit n k fun j ↦ W j.val ω) o ∂P - ∫ o, φ h₀ o ∂P)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦
      √n * (crossFittedAverage (s n) (fit n) φ (fun i ↦ W i ω) - ∫ o, φ h₀ o ∂P)
        - (√n)⁻¹ * ∑ i : Fin n, (φ h₀ (W i ω) - ∫ o, φ h₀ o ∂P)) atTop
      (fun _ ↦ 0) := by
  -- replace `φ h₀` by a measurable function `g`
  obtain ⟨g, hgm, hg⟩ := hφ₀.aestronglyMeasurable
  set G : ∀ n (k : Fin K), ((s n).training k → O) → O → ℝ := fun n k z o ↦ φ (fit n k z) o - g o
  have hGm (n : ℕ) (k : Fin K) : Measurable (Function.uncurry (G n k)) :=
    (hfit n k).sub (hgm.measurable.comp measurable_snd)
  have hGnorm (n : ℕ) (k : Fin K) (z : (s n).training k → O) :
      eLpNorm (fun o ↦ φ (fit n k z) o - φ h₀ o) 2 P = eLpNorm (G n k z) 2 P :=
    eLpNorm_congr_ae (hg.mono fun o ho ↦ by simp only [G, ho])
  simp only [hGnorm] at hL2
  have hA (k : Fin K) := tendstoInMeasure_fold_sum hiid s k (fun n ↦ hGm n k) fun η hη ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL2 k η (by exact_mod_cast hη))
      (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢
        exact hω.le
  have hB (k : Fin K) := tendstoInMeasure_card_mul s k (hbias k)
  have h := TendstoInMeasure.finset_sum Finset.univ fun k _ ↦ (hA k).add (hB k)
  simp only [add_zero, Finset.sum_const_zero] at h
  have := hiid.isProbabilityMeasure 0
  -- The two averages differ by the sum of the fold terms where all `L²(P)` distances are finite
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  have hlim := (tendstoInMeasure_iff_norm.1 h ε hε).add
    (tendsto_finsetSum Finset.univ fun k _ ↦ hL2 k ∞ ENNReal.zero_lt_top)
  rw [Finset.sum_const_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ ((measure_mono_ae ?_).trans (measure_union_le _ _)).trans
      (add_le_add_right (measure_biUnion_finset_le Finset.univ _) _)
  have hgW : ∀ᵐ ω ∂μ, ∀ i : Fin n, φ h₀ (W i ω) = g (W i ω) := ae_all_iff.2 fun i ↦
    ae_of_ae_map (hiid.measurable i).aemeasurable ((hiid.map_eq i).symm ▸ hg)
  filter_upwards [hgW] with ω h₁ hω
  refine or_iff_not_imp_right.2 fun h₂ ↦ ?_
  simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, top_le_iff, exists_true_left,
    not_exists] at h₂
  refine le_of_le_of_eq hω (congrArg (‖· - 0‖) ?_)
  have hint (k : Fin K) : ∫ o, G n k (fun j ↦ W j.val ω) o ∂P =
      ∫ o, φ (fit n k fun j ↦ W j.val ω) o ∂P - ∫ o, φ h₀ o ∂P := by
    have hG2 : MemLp (G n k fun j ↦ W j.val ω) 2 P :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 (h₂ k))
    have hg2 : Integrable g P := hφ₀.congr hg
    have hf : Integrable (φ (fit n k fun j ↦ W j.val ω)) P :=
      ((hG2.integrable one_le_two).add hg2).congr (.of_forall fun o ↦ sub_add_cancel _ (g o))
    rw [integral_congr_ae hg, ← integral_sub hf hg2]
  simp only [hint]
  rw [sqrt_mul_crossFittedAverage_sub,
    ← inv_sqrt_mul_sum_eq (s n) fun k i ↦ G n k (fun j ↦ W j.val ω) (W i ω)]
  simp only [h₁, G]

end TauCeti
