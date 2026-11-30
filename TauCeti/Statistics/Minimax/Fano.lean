/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.Statistics.Minimax.ReductionToTesting

/-!
# Fano's method

For `M` laws `P : Fin M → Measure X`, the uniform mixture is `Pbar = M⁻¹ ∑ j, P j`
(`TauCeti.uniformMixture`), and `TauCeti.mutualInfoUniform P` is the average divergence
`M⁻¹ ∑ j, klDiv (P j) Pbar`. When `M > 0` and every `P j` is a probability measure, this is the
mutual information between an index `J` uniform on `Fin M` and an observation with conditional
law `P J` given `J`; for other finite measures it is only an average divergence, and for the
empty family (`M = 0`) it is `0`. Since `P j ≤ M • Pbar`, each divergence is finite for finite
measures and at most `log M` for probability measures.

**Fano's inequality** bounds below the error of every test, randomized or not: for `M ≥ 2` and
every Markov kernel `ψ : Kernel X (Fin M)`, the average error `M⁻¹ ∑ j, (ψ ∘ₘ P j).real {j}ᶜ` is
at least `1 - (I + log 2) / log M`, where `I` is the mutual information. More generally the
mutual information may be replaced by the average divergence from any reference probability
measure `Q` from which every divergence is finite. The proof: with `a j` the probability of
`{j}` under `ψ ∘ₘ P j` and `b j` that under `ψ ∘ₘ Q`, data processing gives
`klBin (a j) (b j) ≤ klDiv (P j) Q`; joint convexity of the binary divergence `klBin` and
`∑ j, b j = 1` give `klBin abar (1 / M) ≤ M⁻¹ ∑ j, klDiv (P j) Q` for the mean `abar` of the
`a j`; and `klBin abar (1 / M) ≥ abar log M - log 2`. Absolute continuity of `P j` with respect
to `Q` rules out the junk values of `klBin` at reference mass `0` or `1`.

The **compensation identity** `M⁻¹ ∑ j, klDiv (P j) Q = I + klDiv Pbar Q`, valid in `ℝ≥0∞` for
every probability measure `Q`, shows that the uniform mixture is the reference law that
minimizes the average divergence.

With the reduction of estimation to testing (`TauCeti.Statistics.Minimax.ReductionToTesting`)
these bounds become lower bounds for the probability that an estimator misses `2 s`-separated
parameters by at least `s`.

## Main definitions

* `TauCeti.uniformMixture`: the uniform mixture of finitely many measures.
* `TauCeti.mutualInfoUniform`: the average divergence from the uniform mixture, which for
  `M > 0` probability laws is the mutual information between a uniform index and the
  observation.

## Main results

* `TauCeti.integrable_uniformMixture_iff`, `TauCeti.integral_uniformMixture`: integration against
  a uniform mixture.
* `TauCeti.klDiv_uniformMixture_ne_top`, `TauCeti.mutualInfoUniform_ne_top`: for finite
  measures each divergence from the mixture, and hence their average, is finite.
* `TauCeti.klDiv_uniformMixture_le_log`, `TauCeti.mutualInfoUniform_le_log`: each divergence
  from the mixture, and hence the mutual information, is at most `log M`.
* `TauCeti.inv_mul_sum_klDiv_eq`: the compensation identity.
* `TauCeti.mutualInfoUniform_le`: the mutual information is at most the average divergence from
  any probability measure.
* `TauCeti.fano_average_of_klDiv_ne_top`: Fano's inequality for the average error, with a
  reference law.
* `TauCeti.fano_average`, `TauCeti.fano`: Fano's inequality for the average and for the maximal
  error.
* `TauCeti.max_measure_ge_of_fano`: Fano's method for estimators.
* `TauCeti.max_measure_ge_of_packing`: the packing form of Fano's method, with the first law as
  reference.

## References

* M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press (2019), (15.30)
  and (15.31), p. 501.
* R. J. Samworth and R. D. Shah, *Modern Statistical Methods and Theory*, Cambridge University
  Press (2026), Theorem 8.11, p. 234, and Corollary 8.12, p. 236.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), (2.69),
  Theorem 2.5, p. 99, and Corollary 2.6, p. 114.

A related statement for deterministic estimators, Fano's method with a reference law, is
`CKSD.one_sub_div_log_le_sSup_measureReal` in lean-CKSD,
`CKSD/Nonparametric/LowerBounds/Testing.lean`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y]

/-- The uniform mixture `M⁻¹ ∑ j, P j` of finitely many measures. For `M = 0` it is the zero
measure. -/
noncomputable def uniformMixture {M : ℕ} (P : Fin M → Measure X) : Measure X :=
  (M : ℝ≥0∞)⁻¹ • ∑ j, P j

/-- The average divergence `M⁻¹ ∑ j, klDiv (P j) Pbar` of the measures `P j` from their uniform
mixture `Pbar`. When `M > 0` and every `P j` is a probability measure, it is the mutual
information between an index `J` uniform on `Fin M` and an observation with conditional law `P J`
given `J`. Outside that case it is only an average divergence; for `M = 0` it is `0`. -/
noncomputable def mutualInfoUniform {M : ℕ} (P : Fin M → Measure X) : ℝ≥0∞ :=
  (M : ℝ≥0∞)⁻¹ * ∑ j, klDiv (P j) (uniformMixture P)

section uniformMixture

variable {M : ℕ} (P : Fin M → Measure X)

/-- The defining formula of the uniform mixture. -/
theorem uniformMixture_def : uniformMixture P = (M : ℝ≥0∞)⁻¹ • ∑ j, P j := by
  rw [uniformMixture]

/-- The mass of a set under the uniform mixture. -/
theorem uniformMixture_apply (s : Set X) :
    uniformMixture P s = (M : ℝ≥0∞)⁻¹ * ∑ j, P j s := by
  simp only [uniformMixture_def, smul_apply, sum_apply, smul_eq_mul]

/-- The uniform mixture of copies of one measure is that measure. -/
@[simp]
theorem uniformMixture_const [NeZero M] (μ : Measure X) :
    uniformMixture (fun _ : Fin M ↦ μ) = μ := by
  ext s -
  rw [uniformMixture_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (NeZero.ne _) (ENNReal.natCast_ne_top M), one_mul]

/-- A uniform mixture of finite measures is a finite measure. -/
instance [∀ j, IsFiniteMeasure (P j)] : IsFiniteMeasure (uniformMixture P) := by
  refine ⟨?_⟩
  rw [uniformMixture_apply]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by exact_mod_cast hM))
    (ENNReal.sum_lt_top.2 fun j _ ↦ measure_lt_top (P j) _)

/-- A uniform mixture of probability measures is a probability measure. -/
instance [NeZero M] [∀ j, IsProbabilityMeasure (P j)] :
    IsProbabilityMeasure (uniformMixture P) :=
  ⟨by simp [uniformMixture_apply, ENNReal.inv_mul_cancel (NeZero.ne _)]⟩

/-- Each component of a uniform mixture of `M` measures is at most `M` times the mixture. -/
theorem le_smul_uniformMixture (j : Fin M) : P j ≤ (M : ℝ≥0) • uniformMixture P := by
  intro s
  have hM : (M : ℝ≥0∞) ≠ 0 := by simpa using (Fin.pos j).ne'
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, uniformMixture_apply, ENNReal.coe_natCast,
    ← mul_assoc,
    ENNReal.mul_inv_cancel hM (ENNReal.natCast_ne_top M), one_mul]
  exact Finset.single_le_sum (f := fun i ↦ P i s) (fun _ _ ↦ zero_le) (Finset.mem_univ j)

/-- Each component of a uniform mixture is absolutely continuous with respect to it. -/
theorem absolutelyContinuous_uniformMixture (j : Fin M) : P j ≪ uniformMixture P :=
  fun s hs ↦ le_antisymm (by simpa [hs] using le_smul_uniformMixture P j s) zero_le

/-- A function is integrable for a uniform mixture iff it is integrable for every component. -/
theorem integrable_uniformMixture_iff {E : Type*} [NormedAddCommGroup E] {f : X → E} :
    Integrable f (uniformMixture P) ↔ ∀ j, Integrable f (P j) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [uniformMixture_def]
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  rw [uniformMixture_def, integrable_smul_measure (ENNReal.inv_ne_zero.2
    (ENNReal.natCast_ne_top M)) (ENNReal.inv_ne_top.2 hM0), integrable_finsetSum_measure]
  simp

/-- The integral against a uniform mixture is the mean of the integrals against the
components. -/
theorem integral_uniformMixture {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : ∀ j, Integrable f (P j)) :
    ∫ x, f x ∂uniformMixture P = (M : ℝ)⁻¹ • ∑ j, ∫ x, f x ∂P j := by
  rw [uniformMixture_def, integral_smul_measure, integral_finsetSum_measure fun j _ ↦ hf j,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

end uniformMixture

section mutualInfoUniform

variable {M : ℕ} (P : Fin M → Measure X)

/-- The defining formula of the mutual information. -/
theorem mutualInfoUniform_def :
    mutualInfoUniform P = (M : ℝ≥0∞)⁻¹ * ∑ j, klDiv (P j) (uniformMixture P) := by
  rw [mutualInfoUniform]

/-- Each component of a uniform mixture of finite measures has finite divergence from the
mixture. -/
theorem klDiv_uniformMixture_ne_top [∀ j, IsFiniteMeasure (P j)] (j : Fin M) :
    klDiv (P j) (uniformMixture P) ≠ ∞ :=
  klDiv_ne_top_of_le_smul (by exact_mod_cast (Fin.pos j)) (le_smul_uniformMixture P j)

/-- The average divergence of finitely many finite measures from their uniform mixture, in
particular the mutual information of finitely many probability measures, is finite. -/
theorem mutualInfoUniform_ne_top [∀ j, IsFiniteMeasure (P j)] : mutualInfoUniform P ≠ ∞ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [mutualInfoUniform_def]
  rw [mutualInfoUniform_def]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hM.ne'))
    (ENNReal.sum_ne_top.2 fun j _ ↦ klDiv_uniformMixture_ne_top P j)

/-- The real average divergence from the mixture is the mean of the real divergences. -/
theorem toReal_mutualInfoUniform [∀ j, IsFiniteMeasure (P j)] :
    (mutualInfoUniform P).toReal = (M : ℝ)⁻¹ * ∑ j, (klDiv (P j) (uniformMixture P)).toReal := by
  rw [mutualInfoUniform_def, ENNReal.toReal_mul,
    ENNReal.toReal_sum fun j _ ↦ klDiv_uniformMixture_ne_top P j, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

variable [∀ j, IsProbabilityMeasure (P j)]

/-- Each component of a uniform mixture of `M` probability measures has divergence at most
`log M` from the mixture. -/
theorem klDiv_uniformMixture_le_log (j : Fin M) :
    klDiv (P j) (uniformMixture P) ≤ ENNReal.ofReal (log M) := by
  have : NeZero M := ⟨(Fin.pos j).ne'⟩
  simpa using klDiv_le_ofReal_log_of_le_smul (le_smul_uniformMixture P j)

/-- The mutual information of `M` laws is at most `log M`. -/
theorem mutualInfoUniform_le_log : mutualInfoUniform P ≤ ENNReal.ofReal (log M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [mutualInfoUniform_def]
  calc mutualInfoUniform P ≤ (M : ℝ≥0∞)⁻¹ * ∑ _j : Fin M, ENNReal.ofReal (log M) := by
        rw [mutualInfoUniform_def]
        gcongr with j
        exact klDiv_uniformMixture_le_log P j
    _ = ENNReal.ofReal (log M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by exact_mod_cast hM.ne') (ENNReal.natCast_ne_top M), one_mul]

/-- Copies of one σ-finite measure carry no information about the index. -/
@[simp]
theorem mutualInfoUniform_const (μ : Measure X) [SigmaFinite μ] :
    mutualInfoUniform (fun _ : Fin M ↦ μ) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [mutualInfoUniform_def]
  have : NeZero M := ⟨hM.ne'⟩
  simp [mutualInfoUniform_def]

/-- **Compensation identity.** For every probability measure `Q`, the average divergence of the
laws from `Q` is the mutual information plus the divergence of the uniform mixture from `Q`. Both
sides may be infinite. -/
theorem inv_mul_sum_klDiv_eq (hM : 1 ≤ M) (Q : Measure X) [IsProbabilityMeasure Q] :
    (M : ℝ≥0∞)⁻¹ * ∑ j, klDiv (P j) Q = mutualInfoUniform P + klDiv (uniformMixture P) Q := by
  have : NeZero M := ⟨by omega⟩
  set Pb := uniformMixture P
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hinv0 : (M : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top M)
  have hPb (j : Fin M) : P j ≪ Pb := absolutelyContinuous_uniformMixture P j
  have hint (j : Fin M) : Integrable (llr (P j) Pb) (P j) :=
    (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_uniformMixture_le_log P j))).2
  have htop (h : ∃ j, klDiv (P j) Q = ∞) : (M : ℝ≥0∞)⁻¹ * ∑ j, klDiv (P j) Q = ∞ := by
    obtain ⟨j, hj⟩ := h
    exact ENNReal.mul_eq_top.2 (.inl ⟨hinv0, ENNReal.sum_eq_top.2 ⟨j, Finset.mem_univ j, hj⟩⟩)
  by_cases hac : Pb ≪ Q
  swap
  · obtain ⟨j, hj⟩ : ∃ j, ¬ P j ≪ Q := by
      by_contra! h
      exact hac fun s hs ↦ by simp [Pb, uniformMixture_apply, h _ hs]
    rw [htop ⟨j, klDiv_of_not_ac hj⟩, klDiv_of_not_ac hac, add_top]
  have hacj (j : Fin M) : P j ≪ Q := (hPb j).trans hac
  have hchain (j : Fin M) := llr_add_llr (hPb j) (hacj j)
  have hiff (j : Fin M) : Integrable (llr (P j) Q) (P j) ↔ Integrable (llr Pb Q) (P j) :=
    ⟨fun h ↦ (integrable_add_iff_integrable_right' (hint j)).1 ((integrable_congr (hchain j)).2 h),
      fun h ↦ (integrable_congr (hchain j)).1 ((hint j).add h)⟩
  have hiffPb : Integrable (llr Pb Q) Pb ↔ ∀ j, Integrable (llr Pb Q) (P j) :=
    integrable_uniformMixture_iff P
  by_cases hintPb : Integrable (llr Pb Q) Pb
  swap
  · obtain ⟨j, hj⟩ : ∃ j, ¬ Integrable (llr Pb Q) (P j) := by simpa [hiffPb] using hintPb
    rw [htop ⟨j, klDiv_of_not_integrable (mt (hiff j).1 hj)⟩, klDiv_of_not_integrable hintPb,
      add_top]
  have hintj (j : Fin M) := hiffPb.1 hintPb j
  have hfin (j : Fin M) : klDiv (P j) Q ≠ ∞ := klDiv_ne_top_iff.2 ⟨hacj j, (hiff j).2 (hintj j)⟩
  have hfinPb : klDiv Pb Q ≠ ∞ := klDiv_ne_top_iff.2 ⟨hac, hintPb⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hM0)
    (ENNReal.sum_ne_top.2 fun j _ ↦ hfin j)) (ENNReal.add_ne_top.2 ⟨mutualInfoUniform_ne_top P,
    hfinPb⟩), ENNReal.toReal_add (mutualInfoUniform_ne_top P) hfinPb, toReal_mutualInfoUniform,
    ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ ↦ hfin j, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  have hj (j : Fin M) :
      (klDiv (P j) Q).toReal = ∫ x, llr (P j) Pb x ∂P j + ∫ x, llr Pb Q x ∂P j := by
    rw [toReal_klDiv_of_measure_eq (hacj j) (by simp), ← integral_add (hint j) (hintj j)]
    exact integral_congr_ae (hchain j).symm
  have hj' (j : Fin M) : (klDiv (P j) (uniformMixture P)).toReal = ∫ x, llr (P j) Pb x ∂P j :=
    toReal_klDiv_of_measure_eq (hPb j) (by simp)
  have hQ : (klDiv Pb Q).toReal = (M : ℝ)⁻¹ * ∑ j, ∫ x, llr Pb Q x ∂P j := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_uniformMixture P hintj, smul_eq_mul]
  simp only [hj, hj', hQ, Finset.sum_add_distrib]
  ring

/-- The mutual information is at most the average divergence of the laws from any probability
measure. -/
theorem mutualInfoUniform_le (Q : Measure X) [IsProbabilityMeasure Q] :
    mutualInfoUniform P ≤ (M : ℝ≥0∞)⁻¹ * ∑ j, klDiv (P j) Q := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [mutualInfoUniform_def]
  rw [inv_mul_sum_klDiv_eq P hM Q]
  exact le_self_add

end mutualInfoUniform

/-- The mean of finitely many reals is at most their supremum. -/
private theorem inv_mul_sum_le_iSup {M : ℕ} (f : Fin M → ℝ) :
    (M : ℝ)⁻¹ * ∑ j, f j ≤ ⨆ j, f j := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hbdd : BddAbove (range f) := (finite_range f).bddAbove
  have hsum : ∑ j, f j ≤ M * ⨆ j, f j := by
    simpa using Finset.sum_le_card_nsmul Finset.univ f _ fun j _ ↦ le_ciSup hbdd j
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [inv_mul_le_iff₀ hM']
  exact hsum

/-- For probability measures `μ ≪ ν` and a measurable set `s`, the pair of masses
`(μ.real s, ν.real s)` lies in the domain of joint convexity of `klBin`. -/
private theorem mem_klBin_domain_of_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ≪ ν) {s : Set α}
    (hs : MeasurableSet s) : (μ.real s, ν.real s) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} := by
  rcases (measureReal_nonneg : 0 ≤ ν.real s).eq_or_lt with hb0 | hb0
  · have h0 : μ.real s = 0 := by simp [Measure.real, h ((measureReal_eq_zero_iff).1 hb0.symm)]
    exact .inr (.inl (Prod.ext h0 hb0.symm))
  rcases (measureReal_le_one : ν.real s ≤ 1).eq_or_lt with hb1 | hb1
  · have h0 : ν sᶜ = 0 := by
      rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub hs]
      exact sub_eq_zero.2 hb1.symm
    have h1 : μ.real sᶜ = 0 := by simp [Measure.real, h h0]
    rw [probReal_compl_eq_one_sub hs] at h1
    exact .inr (.inr (Set.mem_singleton_iff.2 (Prod.ext (by linarith) hb1)))
  exact .inl ⟨⟨measureReal_nonneg, measureReal_le_one⟩, hb0, hb1⟩

/-- **Fano's inequality with a reference law.** For `M ≥ 2` probability measures `P j` and a
probability measure `Q` from which each has finite divergence, every Markov kernel
`ψ : Kernel X (Fin M)`, read as a randomized test of the index, has average error at least
`1 - (M⁻¹ ∑ j, klDiv (P j) Q + log 2) / log M`. -/
theorem fano_average_of_klDiv_ne_top {M : ℕ} (hM : 2 ≤ M) (P : Fin M → Measure X)
    [∀ j, IsProbabilityMeasure (P j)] (Q : Measure X) [IsProbabilityMeasure Q]
    (hQ : ∀ j, klDiv (P j) Q ≠ ∞) (ψ : Kernel X (Fin M)) [IsMarkovKernel ψ] :
    1 - ((M : ℝ)⁻¹ * ∑ j, (klDiv (P j) Q).toReal + log 2) / log M ≤
      (M : ℝ)⁻¹ * ∑ j, (ψ ∘ₘ P j).real {j}ᶜ := by
  set a : Fin M → ℝ := fun j ↦ (ψ ∘ₘ P j).real {j}
  set b : Fin M → ℝ := fun j ↦ (ψ ∘ₘ Q).real {j}
  have hac (j : Fin M) : ψ ∘ₘ P j ≪ ψ ∘ₘ Q := by
    rw [← Measure.snd_compProd, ← Measure.snd_compProd]
    exact ((klDiv_ne_top_iff.1 (hQ j)).1.compProd_left ψ).map measurable_snd
  have hkl (j : Fin M) : klBin (a j) (b j) ≤ (klDiv (P j) Q).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (hQ j)).1
      ((Measure.ofReal_klBin_le_klDiv _ _ {j}).trans (klDiv_comp_right_le _ _ ψ))
  have ha (j : Fin M) : a j ∈ Icc 0 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hdom (j : Fin M) : (a j, b j) ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)} :=
    mem_klBin_domain_of_absolutelyContinuous (hac j) (measurableSet_singleton j)
  have hb : ∑ j, b j = 1 := by
    rw [sum_measureReal_singleton]
    simp
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hjensen := convexOn_klBin.map_sum_le (t := Finset.univ) (w := fun _ ↦ (M : ℝ)⁻¹)
    (p := fun j ↦ (a j, b j)) (fun _ _ ↦ by positivity) (by simp [hM0.ne'])
    (fun j _ ↦ hdom j)
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ← Finset.mul_sum, hb] at hjensen
  set abar := (M : ℝ)⁻¹ * ∑ j, a j
  have habar : abar ∈ Icc 0 1 := by
    refine ⟨by positivity [(ha · |>.1)], ?_⟩
    have : ∑ j, a j ≤ M := by
      simpa using Finset.sum_le_card_nsmul Finset.univ a 1 fun j _ ↦ (ha j).2
    rw [inv_mul_le_iff₀ hM0]
    simpa using this
  have hlow := mul_log_sub_log_two_le_klBin habar M
  rw [one_div, ← mul_one (M : ℝ)⁻¹] at hlow
  have hsum : (M : ℝ)⁻¹ * ∑ j, klBin (a j) (b j) ≤ (M : ℝ)⁻¹ * ∑ j, (klDiv (P j) Q).toReal := by
    gcongr with j
    exact hkl j
  have herr : (M : ℝ)⁻¹ * ∑ j, (ψ ∘ₘ P j).real {j}ᶜ = 1 - abar := by
    simp_rw [probReal_compl_eq_one_sub (measurableSet_singleton _)]
    rw [Finset.sum_sub_distrib, mul_sub]
    simp [hM0.ne', abar, a]
  have hlogM : 0 < log M := log_pos (by exact_mod_cast (by omega : 1 < M))
  rw [herr, sub_le_sub_iff_left, le_div_iff₀ hlogM]
  linarith

/-- **Fano's inequality** for the average error over a uniform index. The mutual information is
at most `log M`, so its `toReal` is not a junk value. -/
theorem fano_average {M : ℕ} (hM : 2 ≤ M) (P : Fin M → Measure X)
    [∀ j, IsProbabilityMeasure (P j)] (ψ : Kernel X (Fin M)) [IsMarkovKernel ψ] :
    1 - ((mutualInfoUniform P).toReal + Real.log 2) / Real.log M ≤
      (M : ℝ)⁻¹ * ∑ j, (ψ ∘ₘ P j).real {j}ᶜ := by
  have : NeZero M := ⟨by omega⟩
  rw [toReal_mutualInfoUniform]
  exact fano_average_of_klDiv_ne_top hM P _ (fun j ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_uniformMixture_le_log P j)) ψ

/-- **Fano's inequality** for the maximal error, a consequence of `fano_average`. -/
theorem fano {M : ℕ} (hM : 2 ≤ M) (P : Fin M → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    (ψ : Kernel X (Fin M)) [IsMarkovKernel ψ] :
    1 - ((mutualInfoUniform P).toReal + Real.log 2) / Real.log M ≤
      ⨆ j, (ψ ∘ₘ P j).real {j}ᶜ :=
  (fano_average hM P ψ).trans (inv_mul_sum_le_iSup _)

/-- **Fano's method for estimation.** For `2 s`-separated parameters and a reference law `Q`
with finite divergences, every estimator `κ` misses some parameter by at least `s` with
probability at least `1 - (M⁻¹ ∑ j, klDiv (P j) Q + log 2) / log M`. Without the finiteness
hypothesis the `toReal` of an infinite divergence would be the junk value `0`. -/
theorem max_measure_ge_of_fano {M : ℕ} (hM : 2 ≤ M) (P : Fin M → Measure X)
    [∀ j, IsProbabilityMeasure (P j)] (θ : Fin M → Y) {s : ℝ}
    (hs : ∀ i j, i ≠ j → 2 * s ≤ dist (θ i) (θ j)) (Q : Measure X) [IsProbabilityMeasure Q]
    (hQ : ∀ j, klDiv (P j) Q ≠ ∞) (κ : Kernel X Y) [IsMarkovKernel κ] :
    1 - ((M : ℝ)⁻¹ * (∑ j, (klDiv (P j) Q).toReal) + Real.log 2) / Real.log M ≤
      ⨆ j, (κ ∘ₘ P j).real {y | s ≤ dist y (θ j)} := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ψ, hψ, hle⟩ := exists_isMarkovKernel_measure_compl_le_measure_dist_ge P θ hs κ
  refine (fano_average_of_klDiv_ne_top hM P Q hQ ψ).trans
    (le_trans ?_ (inv_mul_sum_le_iSup _))
  gcongr with j
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hle j)

/-- **The packing form of Fano's method.** For `M ≥ 1` and `M + 1` laws with `2 s`-separated
parameters whose average divergence from `P 0` is at most `α log M`, every estimator misses some
parameter by at least `s` with probability at least `1 - α - log 2 / log (M + 1)`. -/
theorem max_measure_ge_of_packing {M : ℕ} (hM : 1 ≤ M) (P : Fin (M + 1) → Measure X)
    [∀ j, IsProbabilityMeasure (P j)] (θ : Fin (M + 1) → Y) {s : ℝ}
    (hs : ∀ i j, i ≠ j → 2 * s ≤ dist (θ i) (θ j)) {α : ℝ} (hα0 : 0 ≤ α)
    (hkl : ((M : ℝ≥0∞) + 1)⁻¹ * ∑ j, klDiv (P j) (P 0) ≤ ENNReal.ofReal (α * Real.log M))
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    1 - α - Real.log 2 / Real.log (M + 1) ≤ ⨆ j, (κ ∘ₘ P j).real {y | s ≤ dist y (θ j)} := by
  have hsum : ∑ j, klDiv (P j) (P 0) ≠ ∞ := by
    have h := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
    refine fun htop ↦ h ?_
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (by finiteness))]
  have hQ (j : Fin (M + 1)) : klDiv (P j) (P 0) ≠ ∞ :=
    ENNReal.sum_ne_top.1 hsum j (Finset.mem_univ j)
  have hlogM : 0 ≤ log M := log_nonneg (by exact_mod_cast hM)
  have hlog : 0 < log (M + 1) := log_pos (by norm_cast; omega)
  have hlogle : log M ≤ log (M + 1) :=
    log_le_log (by exact_mod_cast hM) (by linarith)
  have hS : ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ j, (klDiv (P j) (P 0)).toReal ≤ α * log M := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal (mul_nonneg hα0 hlogM), ENNReal.toReal_mul,
      ENNReal.toReal_sum fun j _ ↦ hQ j, ENNReal.toReal_inv, ENNReal.toReal_add
      (ENNReal.natCast_ne_top M) ENNReal.one_ne_top, ENNReal.toReal_natCast,
      ENNReal.toReal_one, ← Nat.cast_add_one] at h
  refine le_trans ?_ (max_measure_ge_of_fano (by omega) P θ hs (P 0) hQ κ)
  rw [Nat.cast_add_one, sub_sub, sub_le_sub_iff_left, add_div]
  rw [Nat.cast_add_one] at hS
  gcongr
  rw [div_le_iff₀ hlog]
  nlinarith

end TauCeti
