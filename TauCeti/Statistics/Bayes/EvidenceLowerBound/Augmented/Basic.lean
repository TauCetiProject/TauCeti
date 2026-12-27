/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The augmented proposal of importance-weighted variational inference

Let `p` be a measure on the latent space `Z` (the model at a fixed observation), `q` a proposal and
`w = dp/dq` the importance weight (`TauCeti.isWeight`). For a probability measure `q`, draw
`n + 1` independent samples `y 0, …, y n` of `q`, select the index `m` with probability
`w(y m) / ∑_j w(y j)`, and return the selected sample `y m` followed by the `n` others in their
order, `Fin.removeNth m y`. This file computes the law of the result: it is the product `q ⊗ qⁿ`
with density

  `(z, z') ↦ w(z) / ((n + 1)⁻¹ (w(z) + ∑_i w(z' i)))`,

read as `0` where the denominator vanishes (`MeasureTheory.Measure.iwJoint`). When all `n + 1`
weights vanish nothing is selected, so for a probability measure `q` the law is a subprobability
measure, of mass the probability that some weight is positive; it is a probability measure when
`q ≪ p` for a σ-finite `p`.

The denominator is the average of the `n + 1` weights, the quantity whose expected logarithm is
the importance-weighted bound `L_(n+1)` (`MeasureTheory.Measure.iwElbo`). This augmented proposal
is the object of Domke and Sheldon's analysis of `L_(n+1)` as an evidence lower bound on the
space of the selected sample and the others.

## Main definitions

* `MeasureTheory.Measure.iwJoint p q n`: the law of the selected sample and the `n` others.

## Main results

* `MeasureTheory.Measure.lintegral_iwJoint`, `MeasureTheory.Measure.integral_iwJoint`: for a
  σ-finite `q`, the integral against `iwJoint p q n` is the integral against `qⁿ⁺¹` of the
  selection probabilities times the integrand at the selected sample and the others; for a
  probability measure `q`, it is the expectation under the selection procedure.
* `MeasureTheory.Measure.iwJoint_eq_bind`: for a σ-finite `q`, `iwJoint p q n` is `qⁿ⁺¹` bound,
  with `Measure.bind`, to the selection kernel; for a probability measure `q`, it is the law of the
  selection procedure.
* `MeasureTheory.Measure.iwJoint_univ`: for a σ-finite `q`, its mass is the `qⁿ⁺¹`-measure of the
  set where some weight is positive.
* `MeasureTheory.Measure.isProbabilityMeasure_iwJoint`: it is a probability measure when `q` is a
  probability measure, `p` is σ-finite and `q ≪ p`.
* `MeasureTheory.Measure.iwJoint_le_smul`, `MeasureTheory.Measure.fst_iwJoint_le_smul`:
  upper bounds on the joint measure and the selected marginal.
* `MeasureTheory.Measure.fst_iwJoint_absolutelyContinuous_left` and
  `MeasureTheory.Measure.fst_iwJoint_absolutelyContinuous_right`: the selected marginal is
  absolutely continuous with respect to both input measures.
* `MeasureTheory.Measure.fst_iwJoint_zero`: a single sample retains its proposal law for
  σ-finite inputs with `q ≪ p`.
* `MeasureTheory.Measure.integral_log_inv_mul_add_sum_isWeight_iwJoint`: the expectation of the
  log average weight is unchanged by selection.

## Implementation notes

The proofs of `MeasureTheory.Measure.lintegral_iwJoint` and
`MeasureTheory.Measure.integral_iwJoint` are a symmetry argument. For each position
`m`, the measurable equivalence `y ↦ (y m, Fin.removeNth m y)`
(`MeasurableEquiv.piFinSuccAbove`) carries `qⁿ⁺¹` to `q ⊗ qⁿ` and preserves the sum of the
weights, so each of the `n + 1` positions contributes the same integral against `q ⊗ qⁿ`.

## References

* Justin Domke and Daniel Sheldon, *Importance weighting and variational inference*,
  NeurIPS 2018; arXiv:1808.09034, Algorithm 1 and Theorem 1, eq. (6), pp. 3–4, proof in
  Appendix A.2, p. 14.
-/

public section

open MeasureTheory Finset TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {Z : Type*} {mZ : MeasurableSpace Z} {p q : Measure Z} {n : ℕ}

/-- The law of the selected sample and the `n` others in importance-weighted sampling: the
product `q ⊗ qⁿ` with density `(z, z') ↦ w(z) / ((n + 1)⁻¹ (w(z) + ∑_i w(z' i)))`, where `w` is
the importance weight `dp/dq`, read as `0` where the denominator vanishes. For a σ-finite `q`,
`MeasureTheory.Measure.iwJoint_eq_bind` writes it as `qⁿ⁺¹` bound to the selection kernel; for a
probability measure `q`, it is the law of selecting one of `n + 1` samples of `q` with probability
proportional to its weight and putting it first. -/
noncomputable def iwJoint (p q : Measure Z) (n : ℕ) : Measure (Z × (Fin n → Z)) :=
  (q.prod (Measure.pi fun _ : Fin n ↦ q)).withDensity fun x ↦
    ENNReal.ofReal (isWeight p q x.1 /
      ((n + 1 : ℝ)⁻¹ * (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i))))

theorem iwJoint_def (p q : Measure Z) (n : ℕ) :
    iwJoint p q n = (q.prod (Measure.pi fun _ : Fin n ↦ q)).withDensity fun x ↦
      ENNReal.ofReal (isWeight p q x.1 /
        ((n + 1 : ℝ)⁻¹ * (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i)))) := (rfl)

/-- The density of `iwJoint p q n` is `n + 1` times the probability `w(z) / (w(z) + ∑_i w(z' i))`
of selecting the first of the samples `z, z' 0, …, z' (n - 1)`. -/
theorem isWeight_div_inv_mul_eq (p q : Measure Z) (x : Z × (Fin n → Z)) :
    isWeight p q x.1 / ((n + 1 : ℝ)⁻¹ * (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i))) =
      (n + 1) * (isWeight p q x.1 / (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i))) := by
  rw [div_mul_eq_div_div, div_inv_eq_mul, mul_div_right_comm, mul_comm]

/-- The extended-real form of `isWeight_div_inv_mul_eq`. -/
private theorem ofReal_isWeight_div_inv_mul (p q : Measure Z) (x : Z × (Fin n → Z)) :
    ENNReal.ofReal (isWeight p q x.1 /
        ((n + 1 : ℝ)⁻¹ * (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i)))) =
      (n + 1) * ENNReal.ofReal (isWeight p q x.1 / (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i)))
      := by
  rw [isWeight_div_inv_mul_eq, ENNReal.ofReal_mul (by positivity)]
  norm_cast

/-- Separating the sample at position `m` preserves the total weight. -/
theorem isWeight_add_sum_removeNth (p q : Measure Z) (y : Fin (n + 1) → Z) (m : Fin (n + 1)) :
    isWeight p q (y m) + ∑ i, isWeight p q (Fin.removeNth m y i) = ∑ j, isWeight p q (y j) := by
  rw [Fin.sum_univ_succAbove _ m]
  simp [Fin.removeNth_apply]

/-- The selection probability `w(y m) / ∑_j w(y j)` of the index `m` among `n + 1` samples is
measurable in the samples. -/
private theorem measurable_isWeight_div_sum (p q : Measure Z) (m : Fin (n + 1)) :
    Measurable fun y : Fin (n + 1) → Z ↦ isWeight p q (y m) / ∑ j, isWeight p q (y j) := by
  fun_prop

/-- `iwJoint p q n` is `n + 1` times `q ⊗ qⁿ` with density the probability
`w(z) / (w(z) + ∑_i w(z' i))` of selecting the first of the samples `z, z' 0, …, z' (n - 1)`. -/
private theorem iwJoint_eq_smul_withDensity (p q : Measure Z) (n : ℕ) :
    iwJoint p q n = (n + 1 : ℝ≥0∞) • (q.prod (Measure.pi fun _ : Fin n ↦ q)).withDensity fun x ↦
      ENNReal.ofReal (isWeight p q x.1 / (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i))) := by
  rw [iwJoint_def, ← withDensity_smul' _ _ (by simp)]
  exact congrArg _ (funext (ofReal_isWeight_div_inv_mul p q))

/-- **Integrals against the augmented proposal.** For a σ-finite measure `q` and `f ≥ 0`
almost everywhere measurable against `iwJoint p q n`, the integral of `f` against `iwJoint p q n`
is the integral against `qⁿ⁺¹` of `y ↦ ∑_m (w(y m) / ∑_j w(y j)) f(y m, Fin.removeNth m y)`. For a
probability measure `q`, this is the expectation of `f` at the selected sample and the others under
the selection procedure. -/
theorem lintegral_iwJoint [SigmaFinite q] {f : Z × (Fin n → Z) → ℝ≥0∞}
    (hf : AEMeasurable f (iwJoint p q n)) :
    ∫⁻ x, f x ∂iwJoint p q n =
      ∫⁻ y, ∑ m, ENNReal.ofReal (isWeight p q (y m) / ∑ j, isWeight p q (y j)) *
        f (y m, Fin.removeNth m y) ∂Measure.pi fun _ : Fin (n + 1) ↦ q := by
  -- The probability of selecting the first of the samples `x.1, x.2 0, …, x.2 (n - 1)`.
  set g : Z × (Fin n → Z) → ℝ := fun x ↦
    isWeight p q x.1 / (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i)) with hg_def
  have hg : Measurable g := by
    rw [hg_def]
    fun_prop
  rw [iwJoint_eq_smul_withDensity] at hf ⊢
  replace hf := (aemeasurable_smul_measure_iff (by simp)).1 hf
  have hgf : AEMeasurable (fun x ↦ ENNReal.ofReal (g x) * f x)
      (q.prod (Measure.pi fun _ : Fin n ↦ q)) :=
    (aemeasurable_withDensity_ennreal_iff (f := fun x ↦ (g x).toNNReal) hg.real_toNNReal).1 hf
  -- Moving the sample at position `m` to the front carries `qⁿ⁺¹` to `q ⊗ qⁿ` and preserves the
  -- sum of the weights, so every position contributes the integral of `g f` against `q ⊗ qⁿ`.
  have hmp (m : Fin (n + 1)) := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ q) m
  have hcomp (m : Fin (n + 1)) (y : Fin (n + 1) → Z) :
      ENNReal.ofReal (isWeight p q (y m) / ∑ j, isWeight p q (y j)) * f (y m, Fin.removeNth m y) =
        (fun x ↦ ENNReal.ofReal (g x) * f x) (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) m y) := by
    simp [hg_def, isWeight_add_sum_removeNth p q y m]
  have hterm (m : Fin (n + 1)) :
      ∫⁻ y, ENNReal.ofReal (isWeight p q (y m) / ∑ j, isWeight p q (y j)) *
          f (y m, Fin.removeNth m y) ∂Measure.pi (fun _ : Fin (n + 1) ↦ q) =
        ∫⁻ x, ENNReal.ofReal (g x) * f x ∂q.prod (Measure.pi fun _ : Fin n ↦ q) := by
    simp_rw [hcomp m]
    exact (hmp m).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      fun x ↦ ENNReal.ofReal (g x) * f x
  calc ∫⁻ x, f x ∂(n + 1 : ℝ≥0∞) • (q.prod (Measure.pi fun _ : Fin n ↦ q)).withDensity
          (fun x ↦ ENNReal.ofReal (g x))
      _ = (n + 1) * ∫⁻ x, ENNReal.ofReal (g x) * f x ∂q.prod (Measure.pi fun _ : Fin n ↦ q) := by
        rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀'
          hg.ennreal_ofReal.aemeasurable hf, smul_eq_mul]
        rfl
      _ = ∑ m, ∫⁻ y, ENNReal.ofReal (isWeight p q (y m) / ∑ j, isWeight p q (y j)) *
          f (y m, Fin.removeNth m y) ∂Measure.pi (fun _ : Fin (n + 1) ↦ q) := by
        rw [Finset.sum_eq_card_nsmul fun m _ ↦ hterm m]
        simp [nsmul_eq_mul]
      _ = _ := (lintegral_finsetSum' _ fun m _ ↦
        (((hmp m).aemeasurable_comp_iff (MeasurableEquiv.measurableEmbedding _)).2 hgf).congr
          (ae_of_all _ fun y ↦ (hcomp m y).symm)).symm

/-- **Bochner integrals against the augmented proposal.** For a σ-finite measure `q` and `f`
integrable against `iwJoint p q n`, valued in a real normed space, the integral of `f` against
`iwJoint p q n` is the integral against `qⁿ⁺¹` of
`y ↦ ∑_m (w(y m) / ∑_j w(y j)) • f(y m, Fin.removeNth m y)`. For a probability measure `q`, this
is the expectation of `f` at the selected sample and the others under the selection procedure. -/
theorem integral_iwJoint [SigmaFinite q] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z × (Fin n → Z) → E} (hf : Integrable f (iwJoint p q n)) :
    ∫ x, f x ∂iwJoint p q n =
      ∫ y, ∑ m, (isWeight p q (y m) / ∑ j, isWeight p q (y j)) •
        f (y m, Fin.removeNth m y) ∂Measure.pi fun _ : Fin (n + 1) ↦ q := by
  -- The probability of selecting the first of the samples `x.1, x.2 0, …, x.2 (n - 1)`.
  set g : Z × (Fin n → Z) → ℝ := fun x ↦
    isWeight p q x.1 / (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i)) with hg_def
  have hg : AEMeasurable g (q.prod (Measure.pi fun _ : Fin n ↦ q)) := by
    rw [hg_def]
    fun_prop
  have hgnn : 0 ≤ᵐ[q.prod (Measure.pi fun _ : Fin n ↦ q)] g := ae_of_all _ fun _ ↦
    div_nonneg (isWeight_nonneg p q _)
      (add_nonneg (isWeight_nonneg p q _) (sum_nonneg fun _ _ ↦ isWeight_nonneg p q _))
  rw [iwJoint_eq_smul_withDensity] at hf ⊢
  have hgf : Integrable (fun x ↦ g x • f x) (q.prod (Measure.pi fun _ : Fin n ↦ q)) :=
    (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hg hgnn).1
      ((integrable_smul_measure (by simp) (by simp)).1 hf)
  -- Moving the sample at position `m` to the front carries `qⁿ⁺¹` to `q ⊗ qⁿ` and preserves the
  -- sum of the weights, so every position contributes the integral of `g • f` against `q ⊗ qⁿ`.
  have hmp (m : Fin (n + 1)) := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ q) m
  have hcomp (m : Fin (n + 1)) (y : Fin (n + 1) → Z) :
      (isWeight p q (y m) / ∑ j, isWeight p q (y j)) • f (y m, Fin.removeNth m y) =
        (fun x ↦ g x • f x) (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) m y) := by
    simp [hg_def, isWeight_add_sum_removeNth p q y m]
  have hterm (m : Fin (n + 1)) :
      ∫ y, (isWeight p q (y m) / ∑ j, isWeight p q (y j)) • f (y m, Fin.removeNth m y)
          ∂Measure.pi (fun _ : Fin (n + 1) ↦ q) =
        ∫ x, g x • f x ∂q.prod (Measure.pi fun _ : Fin n ↦ q) :=
    (integral_congr_ae (ae_of_all _ (hcomp m))).trans ((hmp m).integral_comp' fun x ↦ g x • f x)
  calc ∫ x, f x ∂(n + 1 : ℝ≥0∞) • (q.prod (Measure.pi fun _ : Fin n ↦ q)).withDensity
          (fun x ↦ ENNReal.ofReal (g x))
      _ = (n + 1 : ℝ) • ∫ x, g x • f x ∂q.prod (Measure.pi fun _ : Fin n ↦ q) := by
        rw [integral_smul_measure, TauCeti.MeasureTheory.integral_withDensity_ofReal hg hgnn]
        norm_cast
      _ = ∑ m, ∫ y, (isWeight p q (y m) / ∑ j, isWeight p q (y j)) •
          f (y m, Fin.removeNth m y) ∂Measure.pi (fun _ : Fin (n + 1) ↦ q) := by
        rw [Finset.sum_eq_card_nsmul fun m _ ↦ hterm m]
        simp [← Nat.cast_smul_eq_nsmul ℝ]
      _ = _ := (integral_finsetSum _ fun m _ ↦
        (((hmp m).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hgf).congr
          (ae_of_all _ fun y ↦ (hcomp m y).symm)).symm

/-- The selection procedure, as a measure-valued function of the samples, is measurable. -/
private theorem measurable_sum_smul_dirac (p q : Measure Z) (n : ℕ) :
    Measurable fun y : Fin (n + 1) → Z ↦ ∑ m, ENNReal.ofReal
      (isWeight p q (y m) / ∑ j, isWeight p q (y j)) • Measure.dirac (y m, Fin.removeNth m y) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  exact Finset.measurable_sum _ fun m _ ↦
    (ENNReal.measurable_ofReal.comp (measurable_isWeight_div_sum p q m)).mul
      ((measurable_one.indicator hs).comp (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) m).measurable)

/-- **The augmented proposal is the law of the selection procedure.** For a σ-finite measure `q`
and any `p`, `iwJoint p q n` is `qⁿ⁺¹` bound to the kernel sending `y` to
`∑_m (w(y m) / ∑_j w(y j)) • δ_(y m, Fin.removeNth m y)`, the zero measure when all the weights
vanish. For a probability measure `q`, this is the law of the procedure that draws `y` from
`qⁿ⁺¹`, selects the index `m` with probability `w(y m) / ∑_j w(y j)`, and returns the selected
sample followed by the others, returning nothing if all the weights vanish. -/
theorem iwJoint_eq_bind [SigmaFinite q] :
    iwJoint p q n = (Measure.pi fun _ : Fin (n + 1) ↦ q).bind fun y ↦
      ∑ m, ENNReal.ofReal (isWeight p q (y m) / ∑ j, isWeight p q (y j)) •
        Measure.dirac (y m, Fin.removeNth m y) := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_sum_smul_dirac p q n).aemeasurable,
    ← lintegral_indicator_one hs, lintegral_iwJoint (measurable_one.indicator hs).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  simp [Measure.dirac_apply' _ hs]

/-- **The mass of the augmented proposal.** For a σ-finite proposal `q`, the mass of
`iwJoint p q n` is the `qⁿ⁺¹`-measure of the set where some of the `n + 1` weights is positive:
the selection procedure returns a sample exactly when some weight is positive. -/
theorem iwJoint_univ [SigmaFinite q] :
    iwJoint p q n Set.univ =
      Measure.pi (fun _ : Fin (n + 1) ↦ q) {y | ∃ j, 0 < isWeight p q (y j)} := by
  have hmeas : MeasurableSet {y : Fin (n + 1) → Z | ∃ j, 0 < isWeight p q (y j)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j ↦
      measurableSet_lt measurable_const ((measurable_isWeight p q).comp (measurable_pi_apply j))
  rw [← setLIntegral_one, Measure.restrict_univ, lintegral_iwJoint aemeasurable_const,
    ← lintegral_indicator_one hmeas]
  refine lintegral_congr fun y ↦ ?_
  have hnn (j : Fin (n + 1)) : 0 ≤ isWeight p q (y j) := isWeight_nonneg p q _
  simp only [mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ div_nonneg (hnn m) (sum_nonneg fun j _ ↦ hnn j),
    ← Finset.sum_div]
  by_cases h : ∃ j, 0 < isWeight p q (y j)
  · have hpos : 0 < ∑ j, isWeight p q (y j) :=
      let ⟨j, hj⟩ := h
      (sum_pos' (fun i _ ↦ hnn i) ⟨j, mem_univ j, hj⟩)
    simp [Set.indicator_of_mem (show y ∈ {y | ∃ j, 0 < isWeight p q (y j)} from h),
      div_self hpos.ne']
  · have hzero : ∑ j, isWeight p q (y j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (not_lt.1 fun hj ↦ h ⟨j, hj⟩) (hnn j)
    simp [Set.indicator_of_notMem (show y ∉ {y | ∃ j, 0 < isWeight p q (y j)} from h), hzero]

/-- For a finite proposal `q`, the augmented proposal is a finite measure. -/
instance [IsFiniteMeasure q] : IsFiniteMeasure (iwJoint p q n) :=
  ⟨by
    rw [iwJoint_univ]
    exact measure_lt_top _ _⟩

/-- **The augmented proposal is a probability measure** when the probability measure `q` is
absolutely continuous with respect to the σ-finite model `p`: the weights are then positive almost
surely, so the selection procedure always returns a sample. -/
theorem isProbabilityMeasure_iwJoint [SigmaFinite p] [IsProbabilityMeasure q] (hqp : q ≪ p) :
    IsProbabilityMeasure (iwJoint p q n) := by
  have h : ∀ᵐ y ∂Measure.pi (fun _ : Fin (n + 1) ↦ q), y ∈ {y | ∃ j, 0 < isWeight p q (y j)} := by
    filter_upwards [ae_forall_isWeight_pos (X := fun j (y : Fin (n + 1) → Z) ↦ y j) hqp
      fun j ↦ (measurePreserving_eval (fun _ ↦ q) j).hasLaw]
      with y hy using ⟨0, hy 0⟩
  exact ⟨by rw [iwJoint_univ, measure_congr (ae_eq_univ.2 (ae_iff.1 h)), measure_univ]⟩

/-! ### Domination and marginals -/

/-- The augmented proposal is bounded by `n + 1` times the original product measure. -/
theorem iwJoint_le_smul (p q : Measure Z) (n : ℕ) :
    iwJoint p q n ≤ (n + 1 : ℝ≥0) • q.prod (Measure.pi fun _ : Fin n ↦ q) := by
  rw [iwJoint_def, ENNReal.smul_def, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ isWeight p q x.fst := isWeight_nonneg p q _
  have hsum : 0 ≤ ∑ i, isWeight p q (x.snd i) := sum_nonneg fun _ _ ↦ isWeight_nonneg p q _
  have hdiv : isWeight p q x.fst / (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i)) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right hsum) (add_nonneg hnn hsum)
  have hle : isWeight p q x.fst /
      ((n + 1 : ℝ)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))) ≤ n + 1 := by
    rw [isWeight_div_inv_mul_eq]
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (mul_one _)
  calc ENNReal.ofReal (isWeight p q x.fst /
        ((n + 1 : ℝ)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))))
      ≤ ENNReal.ofReal ((n : ℝ) + 1) := ENNReal.ofReal_le_ofReal hle
    _ = ((n + 1 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
        simp

/-- For a finite proposal the selected marginal is at most `(n + 1) q(Z)ⁿ` times the proposal. -/
theorem fst_iwJoint_le_smul (p q : Measure Z) [IsFiniteMeasure q] (n : ℕ) :
    (iwJoint p q n).fst ≤ ((n + 1 : ℝ≥0) * (q Set.univ).toNNReal ^ n) • q := by
  refine (Measure.fst_mono (iwJoint_le_smul p q n)).trans_eq ?_
  rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_fst_prod, Measure.pi_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.smul_def,
    smul_smul, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_toNNReal (measure_ne_top q _)]

/-- The first marginal of `iwJoint p q n` is absolutely continuous with respect to `q`, with no
assumptions on `p` or `q`. -/
theorem fst_iwJoint_absolutelyContinuous_right (p q : Measure Z) (n : ℕ) :
    (iwJoint p q n).fst ≪ q :=
  ((Measure.absolutelyContinuous_of_le_smul (iwJoint_le_smul p q n)).map measurable_fst).trans
    Measure.quasiMeasurePreserving_fst.absolutelyContinuous

/-- The selected marginal is absolutely continuous with respect to the model. -/
theorem fst_iwJoint_absolutelyContinuous_left (p q : Measure Z) (n : ℕ) :
    (iwJoint p q n).fst ≪ p := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hps ↦ ?_
  rw [Measure.fst_apply hs, iwJoint_def, withDensity_apply_eq_zero (by fun_prop),
    measure_eq_zero_iff_ae_notMem]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := q) hps)] with x hx
  exact fun h ↦ h.1 (by simp [isWeight_def, hx h.2])

/-- For σ-finite `p` and `q` with `q ≪ p`, the proposal is absolutely continuous with respect to
the selected marginal. -/
theorem right_absolutelyContinuous_fst_iwJoint [SigmaFinite p] [SigmaFinite q]
    (hqp : q ≪ p) (n : ℕ) : q ≪ (iwJoint p q n).fst := by
  have hQ_P : q.prod (Measure.pi fun _ : Fin n ↦ q) ≪ iwJoint p q n := by
    rw [iwJoint_def]
    refine absolutelyContinuous_withDensity_ofReal (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_isWeight_pos hqp)] with x hx
    exact div_pos hx (mul_pos (by positivity)
      (add_pos_of_pos_of_nonneg hx (sum_nonneg fun _ _ ↦ isWeight_nonneg p q _)))
  refine Measure.AbsolutelyContinuous.mk fun s hs hρs ↦ ?_
  rw [Measure.fst_apply hs, ← Set.prod_univ] at hρs
  have h := hQ_P hρs
  rw [Measure.prod_prod, Measure.pi_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at h
  by_cases hq : q Set.univ = 0
  · exact nonpos_iff_eq_zero.1 ((measure_mono (Set.subset_univ s)).trans_eq hq)
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hq)

/-- For a single sample and σ-finite measures with `q ≪ p`, the joint measure is `q ⊗ q⁰`. -/
theorem iwJoint_zero [SigmaFinite p] [SigmaFinite q] (hqp : q ≪ p) :
    iwJoint p q 0 = q.prod (Measure.pi fun _ : Fin 0 ↦ q) := by
  have : ∀ _ : Fin 0, IsProbabilityMeasure q := Fin.elim0
  rw [iwJoint_def]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_isWeight_pos hqp)] with x hx
  simp [div_self hx.ne']

/-- At `n = 0`, for σ-finite `p` and `q` with `q ≪ p`, the first marginal of `iwJoint p q 0` is
`q` itself. -/
@[simp]
theorem fst_iwJoint_zero [SigmaFinite p] [SigmaFinite q] (hqp : q ≪ p) :
    (iwJoint p q 0).fst = q := by
  have : ∀ _ : Fin 0, IsProbabilityMeasure q := Fin.elim0
  rw [iwJoint_zero hqp, Measure.fst_prod]

/-- The selected point almost surely has strictly positive weight, even when the selection
procedure has total mass less than one. -/
theorem ae_isWeight_pos_fst_iwJoint (p q : Measure Z) (n : ℕ) :
    ∀ᵐ z ∂(iwJoint p q n).fst, 0 < isWeight p q z := by
  rw [Measure.fst, ae_map_iff measurable_fst.aemeasurable
    (measurableSet_lt measurable_const (measurable_isWeight p q)), iwJoint_def]
  refine (ae_withDensity_iff (by fun_prop)).2 (ae_of_all _ fun x hx ↦ ?_)
  exact (isWeight_nonneg p q _).lt_of_ne fun h ↦ hx (by simp [← h])

/-- Under the augmented proposal the expected log average weight equals `L_(n+1)`. -/
theorem integral_log_inv_mul_add_sum_isWeight_iwJoint (p q : Measure Z) [IsProbabilityMeasure q]
    (n : ℕ) :
    ∫ x, Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i)))
        ∂iwJoint p q n = iwElbo p q (n + 1) := by
  by_cases hint : Integrable
      (fun x : Z × (Fin n → Z) ↦
        Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))))
      (iwJoint p q n)
  swap
  · rw [integral_undef hint, iwElbo_add_one_eq_integral_prod,
      integral_undef (fun hi ↦ hint (hi.smul_measure_nnreal.mono_measure (iwJoint_le_smul p q n)))]
  rw [integral_iwJoint hint, iwElbo_eq_integral_pi]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hz : ∑ j, isWeight p q (y j) = 0
  · simp [isWeight_add_sum_removeNth, hz]
  simp_rw [smul_eq_mul, isWeight_add_sum_removeNth, ← sum_mul, ← sum_div, div_self hz, one_mul]
  norm_cast

/-- Density of the selected marginal times the unused coordinates with respect to the
original product measure. -/
theorem fst_iwJoint_prod_eq_withDensity (p q : Measure Z) [IsFiniteMeasure q] (n : ℕ) :
    (iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q) =
      (q.prod (Measure.pi fun _ : Fin n ↦ q)).withDensity fun x ↦
        ENNReal.ofReal (isWeight (iwJoint p q n).fst q x.fst) := by
  set ρ := (iwJoint p q n).fst
  have hρq : ρ ≪ q := fst_iwJoint_absolutelyContinuous_right p q n
  have h1 : ρ = q.withDensity fun z ↦ ENNReal.ofReal (isWeight ρ q z) :=
    (Measure.withDensity_rnDeriv_eq ρ q hρq).symm.trans
      (withDensity_congr_ae ofReal_isWeight_ae_eq.symm)
  conv_lhs => rw [h1]
  exact prod_withDensity_left (by fun_prop)

end MeasureTheory.Measure
