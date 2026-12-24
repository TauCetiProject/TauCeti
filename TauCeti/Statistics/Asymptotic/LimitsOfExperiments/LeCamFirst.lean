/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Contiguity
public import TauCeti.MeasureTheory.Measure.LikelihoodRatioLaw
public import TauCeti.MeasureTheory.Integral.PositiveTruncation
public import TauCeti.Probability.Distributions.LogNormal.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Moment
import TauCeti.Topology.Compactness.Compact

/-!
# Le Cam's first lemma

Let `P n`, `Q n` be probability measures on measurable spaces `Ω n`. Le Cam's first lemma says that
`Q` is contiguous with respect to `P` if and only if every cluster point, for convergence in law, of
the laws of the likelihood ratios `dQ n / dP n` under `P n` has mean `1`. In general such a cluster
point is a law on `[0, ∞)` of mean at most `1`. The measures `Q n` need not be absolutely continuous
with respect to `P n`.

The direction from the cluster points to contiguity is proved for families along an arbitrary
filter. The other direction is proved for sequences.

## Main results

* `TauCeti.IsContiguous.exists_eventually_lt_integral_positiveTruncation`: under contiguity,
  the truncated means eventually exceed any fixed threshold below one.
* `TauCeti.isContiguous_iff_forall_mapClusterPt_integral_eq_one`: Le Cam's first lemma.
* `TauCeti.isContiguous_of_forall_mapClusterPt_integral_eq_one`: the sufficient condition along an
  arbitrary filter.
* `TauCeti.isContiguous_of_tendsto_likelihoodRatioLaw`,
  `TauCeti.isContiguous_of_tendsto_likelihoodRatioLaw_logNormalMeasure`: contiguity when the laws
  converge to a law of mean `1`, in particular to the law of `exp Y` with `Y` normal of mean
  `-v / 2` and variance `v`.

The estimate behind the sufficient condition is adapted from
`isContiguous_of_integral_likelihood_ratio_limit_eq_one` in `CKSD/Asymptotics/LAN/LeCam.lean` of
B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>).

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 6.4,
  p. 88.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

open MeasureTheory.Measure

/-! ### Truncated means -/

section

variable {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]

/-- The truncated mean of a likelihood ratio, as an integral over the sample space. -/
private theorem integral_positiveTruncation_likelihoodRatioLaw (k : ℕ) :
    ∫ x, positiveTruncation k x ∂(P.likelihoodRatioLaw Q : Measure ℝ) =
      ∫ ω, min (Q.rnDeriv P ω).toReal k ∂P := by
  rw [coe_likelihoodRatioLaw, integral_map
    (measurable_rnDeriv Q P).ennreal_toReal.aemeasurable (by fun_prop)]
  simp only [positiveTruncation_of_nonneg ENNReal.toReal_nonneg]

variable [IsProbabilityMeasure Q]

private theorem integral_positiveTruncation_likelihoodRatioLaw_le_one (k : ℕ) :
    ∫ x, positiveTruncation k x ∂(P.likelihoodRatioLaw Q : Measure ℝ) ≤ 1 := by
  rw [integral_positiveTruncation_likelihoodRatioLaw, ← integral_rnDeriv_add_singularPart P Q]
  exact (integral_mono (integrable_min_toReal_rnDeriv P Q k) integrable_toReal_rnDeriv
    fun ω ↦ min_le_left _ _).trans (le_add_of_nonneg_right measureReal_nonneg)

/-- The `Q`-mass of a set is at most `k` times its `P`-mass, up to the defect `1 - E (dQ/dP ∧ k)`
of the truncated mean. -/
private theorem measureReal_le_mul_add_one_sub (k : ℕ) (A : Set Ω) :
    Q.real A ≤ k * P.real A +
      (1 - ∫ x, positiveTruncation k x ∂(P.likelihoodRatioLaw Q : Measure ℝ)) := by
  have hL : Integrable (fun ω ↦ (Q.rnDeriv P ω).toReal) P := integrable_toReal_rnDeriv
  have hm := integrable_min_toReal_rnDeriv P Q k
  have h1 : ∫ ω in A, min (Q.rnDeriv P ω).toReal k ∂P ≤ k * P.real A := by
    have h := setIntegral_mono (s := A) hm.integrableOn (integrableOn_const (by simp))
      fun ω ↦ min_le_right (Q.rnDeriv P ω).toReal (k : ℝ)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  have h2 := setIntegral_le_integral (s := A) (hL.sub hm)
    (ae_of_all _ fun ω ↦ sub_nonneg.2 (min_le_left (Q.rnDeriv P ω).toReal (k : ℝ)))
  simp only [Pi.sub_apply] at h2
  rw [integral_sub hL.integrableOn hm.integrableOn, integral_sub hL hm] at h2
  rw [measureReal_eq_setIntegral_rnDeriv_add_singularPart P Q A,
    integral_positiveTruncation_likelihoodRatioLaw]
  linarith [integral_rnDeriv_add_singularPart P Q,
    measureReal_mono (μ := Q.singularPart P) (subset_univ A)]

/-- There is a set `A` with `k * P.real A ≤ 1` whose `Q`-mass is at least the defect
`1 - E (dQ/dP ∧ k)` of the truncated mean: the set where `dQ/dP ≥ k`, together with a `P`-null set
that carries the singular part of `Q`. -/
private theorem exists_measurableSet_one_sub_le (k : ℕ) : ∃ A, MeasurableSet A ∧
    k * P.real A ≤ 1 ∧
      1 - ∫ x, positiveTruncation k x ∂(P.likelihoodRatioLaw Q : Measure ℝ) ≤ Q.real A := by
  obtain ⟨S, hS, hS0, hPS⟩ := mutuallySingular_singularPart Q P
  have hLm : Measurable fun ω ↦ (Q.rnDeriv P ω).toReal :=
    (measurable_rnDeriv Q P).ennreal_toReal
  have hL : Integrable (fun ω ↦ (Q.rnDeriv P ω).toReal) P := integrable_toReal_rnDeriv
  have hm := integrable_min_toReal_rnDeriv P Q k
  set T := {ω | (k : ℝ) ≤ (Q.rnDeriv P ω).toReal}
  have hTm : MeasurableSet T := measurableSet_le measurable_const hLm
  refine ⟨T ∪ Sᶜ, hTm.union hS.compl, ?_, ?_⟩
  · have h1 : P.real (T ∪ Sᶜ) ≤ P.real T := by
      refine (measureReal_union_le _ _).trans_eq ?_
      rw [measureReal_def P Sᶜ, hPS, ENNReal.toReal_zero, add_zero]
    have h2 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ ENNReal.toReal_nonneg (a := Q.rnDeriv P ω)) hL k
    calc k * P.real (T ∪ Sᶜ) ≤ k * P.real T := by gcongr
      _ ≤ ∫ ω, (Q.rnDeriv P ω).toReal ∂P := h2
      _ ≤ 1 := by
        rw [← integral_rnDeriv_add_singularPart P Q]
        exact le_add_of_nonneg_right measureReal_nonneg
  · have hc : (T ∪ Sᶜ)ᶜ ⊆ S := fun ω hω ↦ not_not.1 fun h ↦ hω (.inr h)
    have h1 : (Q.singularPart P).real (T ∪ Sᶜ)ᶜ = 0 := by
      rw [measureReal_def, measure_mono_null hc hS0, ENNReal.toReal_zero]
    have h2 : ∫ ω in (T ∪ Sᶜ)ᶜ, (Q.rnDeriv P ω).toReal ∂P ≤
        ∫ ω, min (Q.rnDeriv P ω).toReal k ∂P := by
      refine (setIntegral_congr_fun (hTm.union hS.compl).compl fun ω hω ↦ ?_).trans_le
        (setIntegral_le_integral (s := (T ∪ Sᶜ)ᶜ) hm
          (ae_of_all _ fun ω ↦ le_min ENNReal.toReal_nonneg k.cast_nonneg))
      exact (min_eq_left (not_le.1 fun h ↦ hω (.inl h)).le).symm
    have h3 := measureReal_eq_setIntegral_rnDeriv_add_singularPart P Q (T ∪ Sᶜ)ᶜ
    rw [probReal_compl_eq_one_sub (hTm.union hS.compl), h1, add_zero] at h3
    rw [integral_positiveTruncation_likelihoodRatioLaw]
    linarith

end

/-- The negative half-line is null for a limit of laws of likelihood ratios. -/
private theorem ae_nonneg_of_tendsto_likelihoodRatioLaw {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} [l.NeBot] {P Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {V : ProbabilityMeasure ℝ}
    (hV : Tendsto (fun i ↦ (P i).likelihoodRatioLaw (Q i)) l (𝓝 V)) :
    ∀ᵐ x ∂(V : Measure ℝ), 0 ≤ x := by
  have h0 (i : ι) : ((P i).likelihoodRatioLaw (Q i) : Measure ℝ) (Iio 0) = 0 := by
    rw [coe_likelihoodRatioLaw, map_apply (measurable_rnDeriv _ _).ennreal_toReal
      measurableSet_Iio]
    simp [preimage, not_lt.2 ENNReal.toReal_nonneg]
  have h := ProbabilityMeasure.measure_compl_eq_zero_of_tendsto (K := Ici 0) isClosed_Ici
    (.of_forall fun i ↦ by rw [compl_Ici]; exact h0 i) hV
  simpa only [ae_iff, not_le, compl_Ici, Iio_def] using h

/-- Laws of likelihood ratios of probability measures form a relatively compact set. -/
private theorem isCompact_closure_range_likelihoodRatioLaw {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    IsCompact (closure (range fun i ↦ (P i).likelihoodRatioLaw (Q i))) := by
  refine isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_of_lintegral_edist_rpow_le 0 one_pos ENNReal.one_ne_top ?_)
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [coe_likelihoodRatioLaw, lintegral_map (by fun_prop)
    (measurable_rnDeriv _ _).ennreal_toReal]
  calc ∫⁻ ω, edist ((Q i).rnDeriv (P i) ω).toReal 0 ^ (1 : ℝ) ∂P i
      ≤ ∫⁻ ω, (Q i).rnDeriv (P i) ω ∂P i := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ENNReal.rpow_one, edist_zero_right, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    _ ≤ 1 := (lintegral_rnDeriv_le).trans_eq measure_univ

/-! ### Le Cam's first lemma -/

/-- **Contiguity from the means of the cluster points**: for probability measures `P i`, `Q i` and
any filter `l`, if every cluster point along `l` of the laws of `dQ i / dP i` under `P i` has mean
`1`, then `Q` is contiguous with respect to `P` along `l`. -/
theorem isContiguous_of_forall_mapClusterPt_integral_eq_one {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (h : ∀ V : ProbabilityMeasure ℝ,
      MapClusterPt V l (fun i ↦ (P i).likelihoodRatioLaw (Q i)) → ∫ v, v ∂(V : Measure ℝ) = 1) :
    IsContiguous l P Q := by
  refine isContiguous_iff.2 fun A _ hP ↦ (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  -- Along an ultrafilter the laws converge, to a law `V` of mean one.
  obtain ⟨V, -, hV⟩ := IsCompact.exists_tendsto_of_eventually_mem (U := U)
    (isCompact_closure_range_likelihoodRatioLaw P Q)
    (.of_forall fun i ↦ subset_closure (mem_range_self i))
  have hmean := h V (mapClusterPt_iff_ultrafilter.2 ⟨U, hU, hV⟩)
  have hint : Integrable (fun x ↦ x) (V : Measure ℝ) :=
    .of_integral_ne_zero (by rw [hmean]; exact one_ne_zero)
  have hmax : 1 ≤ ∫ x, max 0 x ∂(V : Measure ℝ) := by
    rw [← hmean]
    exact integral_mono hint ((integrable_const (0 : ℝ)).sup hint) fun x ↦ le_max_right 0 x
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun i ↦ ha.trans_le measureReal_nonneg,
    fun ε hε ↦ ?_⟩
  -- Choose a truncation level whose defect is small for `V`, hence for the laws along `U`.
  obtain ⟨k, hk⟩ := (hint.tendsto_integral_positiveTruncation.eventually_const_lt
    (show 1 - ε / 2 < _ by linarith)).exists
  have hPk : Tendsto (fun i ↦ (k : ℝ) * (P i).real (A i)) U (𝓝 0) := by
    simpa using (hP.mono_left hU).const_mul (k : ℝ)
  filter_upwards [((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hV)
    (positiveTruncation k)).eventually_const_lt hk, hPk.eventually_lt_const (half_pos hε)]
      with i h1 h2
  linarith [measureReal_le_mul_add_one_sub (P i) (Q i) k (A i)]

/-- **Contiguity from convergence of the likelihood ratios in law**: if the laws of `dQ i / dP i`
under `P i` converge along `l` to a law of mean `1`, then `Q` is contiguous with respect to `P`
along `l`. -/
theorem isContiguous_of_tendsto_likelihoodRatioLaw {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] {V : ProbabilityMeasure ℝ}
    (hV : Tendsto (fun i ↦ (P i).likelihoodRatioLaw (Q i)) l (𝓝 V))
    (hmean : ∫ v, v ∂(V : Measure ℝ) = 1) : IsContiguous l P Q :=
  isContiguous_of_forall_mapClusterPt_integral_eq_one fun W hW ↦ by
    obtain ⟨U, hU, hUW⟩ := mapClusterPt_iff_ultrafilter.1 hW
    rwa [tendsto_nhds_unique hUW (hV.mono_left hU)]

/-- **Contiguity from log-normal limits**: if the laws of `dQ i / dP i` under `P i` converge along
`l` to the law of `exp Y` with `Y` normal of mean `-v / 2` and variance `v`, then `Q` is contiguous
with respect to `P` along `l`. -/
theorem isContiguous_of_tendsto_likelihoodRatioLaw_logNormalMeasure {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} {P Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] {v : ℝ≥0}
    (hV : Tendsto (fun i ↦ (P i).likelihoodRatioLaw (Q i)) l
      (𝓝 ⟨Probability.logNormalMeasure (-(v / 2)) v, inferInstance⟩)) : IsContiguous l P Q :=
  isContiguous_of_tendsto_likelihoodRatioLaw hV <| by
    rw [ProbabilityMeasure.coe_mk, Probability.integral_id_logNormalMeasure, neg_add_cancel,
      Real.exp_zero]

/-- Under contiguity of sequences, the truncated means of the likelihood ratios are not bounded away
from one. -/
theorem IsContiguous.exists_eventually_lt_integral_positiveTruncation {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] (h : IsContiguous atTop P Q) {c : ℝ} (hc : c < 1) :
    ∃ k, ∀ᶠ n in atTop,
      c < ∫ x, positiveTruncation k x ∂((P n).likelihoodRatioLaw (Q n) : Measure ℝ) := by
  by_contra! hne
  -- Otherwise there are sets with `P`-mass tending to zero and `Q`-mass at least `1 - c`
  -- along a subsequence `φ`; `κ` is the truncation level used at each index.
  obtain ⟨φ, hφ, hle⟩ := extraction_forall_of_frequently hne
  set κ : ℕ → ℕ := Function.extend φ id id with hκdef
  have hκφ (k : ℕ) : κ (φ k) = k := hφ.injective.extend_apply _ _ k
  have hκ : Tendsto κ atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [eventually_ge_atTop (φ m), eventually_ge_atTop m] with n hn hmn
    by_cases hex : ∃ k, φ k = n
    · obtain ⟨k, rfl⟩ := hex
      rw [hκφ]
      exact hφ.le_iff_le.1 hn
    · rwa [hκdef, Function.extend_apply' _ _ _ hex]
  choose A hA hPA hQA using fun n ↦ exists_measurableSet_one_sub_le (P n) (Q n) (κ n)
  have hP : Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ measureReal_nonneg) ?_
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hκ)
    filter_upwards [hκ.eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < κ n := by exact_mod_cast hn
    rw [Function.comp_apply, ← one_div, le_div_iff₀' this]
    exact hPA n
  obtain ⟨k, hk⟩ := (((isContiguous_iff.1 h A hA hP).comp hφ.tendsto_atTop).eventually_lt_const
    (sub_pos.2 hc)).exists
  have h1 := hQA (φ k)
  rw [hκφ] at h1
  rw [Function.comp_apply] at hk
  linarith [hle k]

/-- **Le Cam's first lemma**: for sequences of probability measures `P n`, `Q n`, the sequence `Q`
is contiguous with respect to `P` if and only if every cluster point of the laws of `dQ n / dP n`
under `P n` has mean `1`. -/
theorem isContiguous_iff_forall_mapClusterPt_integral_eq_one {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] :
    IsContiguous atTop P Q ↔ ∀ V : ProbabilityMeasure ℝ,
      MapClusterPt V atTop (fun n ↦ (P n).likelihoodRatioLaw (Q n)) →
        ∫ v, v ∂(V : Measure ℝ) = 1 := by
  refine ⟨fun h V hV ↦ ?_, isContiguous_of_forall_mapClusterPt_integral_eq_one⟩
  obtain ⟨U, hU, hUV⟩ := mapClusterPt_iff_ultrafilter.1 hV
  have hlim (k : ℕ) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hUV (positiveTruncation k)
  have hle (k : ℕ) : ∫ x, positiveTruncation k x ∂(V : Measure ℝ) ≤ 1 :=
    le_of_tendsto (hlim k)
      (.of_forall fun n ↦ integral_positiveTruncation_likelihoodRatioLaw_le_one (P n) (Q n) k)
  have h0 := ae_nonneg_of_tendsto_likelihoodRatioLaw hUV
  have hint := integrable_of_integral_positiveTruncation_le h0 hle
  have hT := hint.tendsto_integral_positiveTruncation
  rw [integral_congr_ae (h0.mono fun x hx ↦ max_eq_right hx)] at hT
  refine le_antisymm (le_of_tendsto' hT hle) (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  obtain ⟨k, hk⟩ := h.exists_eventually_lt_integral_positiveTruncation hc'
  have hck := ge_of_tendsto (hlim k) ((hk.filter_mono hU).mono fun _ ↦ le_of_lt)
  refine hcc'.trans_le (hck.trans ?_)
  refine integral_mono_ae ((positiveTruncation k).integrable _) hint (h0.mono fun x hx ↦ ?_)
  exact (positiveTruncation_of_nonneg hx k).trans_le (min_le_left _ _)

end TauCeti
