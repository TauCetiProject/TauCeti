/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic

/-!
# The augmented proposal of importance-weighted variational inference

Let `p` be a measure on the latent space `Z` (the model at a fixed observation), `q` a proposal and
`w = dp/dq` the importance weight (`TauCeti.isWeight`). Draw `n + 1` independent samples
`y 0, …, y n` of `q`, select the index `m` with probability `w(y m) / ∑_j w(y j)`, and return the
selected sample `y m` followed by the `n` others in their order, `Fin.removeNth m y`. This file
computes the law of the result: it is the product `q ⊗ qⁿ` with density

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

* `MeasureTheory.Measure.lintegral_iwJoint`, `MeasureTheory.Measure.integral_iwJoint`:
  integrating against `iwJoint p q n` is averaging, over `n + 1` samples of `q`, the selection
  probabilities times the integrand at the selected sample and the others.
* `MeasureTheory.Measure.iwJoint_eq_bind`: `iwJoint p q n` is the law of the selection procedure,
  written with `Measure.bind`.
* `MeasureTheory.Measure.iwJoint_univ`: its mass is the probability that some weight is
  positive.
* `MeasureTheory.Measure.isProbabilityMeasure_iwJoint`: it is a probability measure when `q ≪ p`.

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
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Z : Type*} {mZ : MeasurableSpace Z} {p q : Measure Z} {n : ℕ}

/-- The law of the selected sample and the `n` others in importance-weighted sampling: the
product `q ⊗ qⁿ` with density `(z, z') ↦ w(z) / ((n + 1)⁻¹ (w(z) + ∑_i w(z' i)))`, where `w` is
the importance weight `dp/dq`, read as `0` where the denominator vanishes. It is the law of the
selection procedure of `MeasureTheory.Measure.iwJoint_eq_bind`: select one of `n + 1` samples of
`q` with probability proportional to its weight and put it first. -/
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
private theorem isWeight_div_inv_mul_eq (p q : Measure Z) (x : Z × (Fin n → Z)) :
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

/-- Moving the sample at position `m` to the front preserves the sum of the weights, so the
probability `w(y m) / ∑_j w(y j)` of selecting `m` is that of selecting the first sample of
`(y m, Fin.removeNth m y)`. -/
private theorem isWeight_div_sum_eq (p q : Measure Z) (y : Fin (n + 1) → Z) (m : Fin (n + 1)) :
    isWeight p q (y m) / ∑ j, isWeight p q (y j) =
      isWeight p q (y m) / (isWeight p q (y m) + ∑ i, isWeight p q (Fin.removeNth m y i)) := by
  rw [Fin.sum_univ_succAbove _ m]
  simp [Fin.removeNth_apply]

/-- The selection probability `w(y m) / ∑_j w(y j)` of the index `m` among `n + 1` samples is
measurable in the samples. -/
private theorem measurable_isWeight_div_sum (p q : Measure Z) (m : Fin (n + 1)) :
    Measurable fun y : Fin (n + 1) → Z ↦ isWeight p q (y m) / ∑ j, isWeight p q (y j) := by
  fun_prop

/-- Moving the sample at position `m` to the front, `y ↦ (y m, Fin.removeNth m y)`, is
measurable. -/
private theorem measurable_select (m : Fin (n + 1)) :
    Measurable fun y : Fin (n + 1) → Z ↦ (y m, Fin.removeNth m y) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) m).measurable

/-- **Integrals against the augmented proposal.** For a σ-finite proposal `q` and a measurable
`f ≥ 0`, the integral of `f` against `iwJoint p q n` is the mean, over `n + 1` samples `y` of `q`,
of `∑_m (w(y m) / ∑_j w(y j)) f(y m, Fin.removeNth m y)`: the expectation of `f` at the selected
sample and the others under the selection procedure. -/
theorem lintegral_iwJoint [SigmaFinite q] {f : Z × (Fin n → Z) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂iwJoint p q n =
      ∫⁻ y, ∑ m, ENNReal.ofReal (isWeight p q (y m) / ∑ j, isWeight p q (y j)) *
        f (y m, Fin.removeNth m y) ∂Measure.pi fun _ : Fin (n + 1) ↦ q := by
  -- The probability of selecting the first of the samples `x.1, x.2 0, …, x.2 (n - 1)`.
  set g : Z × (Fin n → Z) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (isWeight p q x.1 / (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i))) with hg_def
  have hg : Measurable g := by
    rw [hg_def]
    fun_prop
  -- Moving the sample at position `m` to the front carries `qⁿ⁺¹` to `q ⊗ qⁿ` and preserves the
  -- sum of the weights, so every position contributes the integral of `g f` against `q ⊗ qⁿ`.
  have hterm (m : Fin (n + 1)) :
      ∫⁻ y, ENNReal.ofReal (isWeight p q (y m) / ∑ j, isWeight p q (y j)) *
          f (y m, Fin.removeNth m y) ∂Measure.pi (fun _ : Fin (n + 1) ↦ q) =
        ∫⁻ x, g x * f x ∂q.prod (Measure.pi fun _ : Fin n ↦ q) := by
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ q) m).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    refine lintegral_congr fun y ↦ ?_
    simp [hg_def, isWeight_div_sum_eq p q y m]
  have hmeas (m : Fin (n + 1)) : Measurable fun y : Fin (n + 1) → Z ↦
      ENNReal.ofReal (isWeight p q (y m) / ∑ j, isWeight p q (y j)) *
        f (y m, Fin.removeNth m y) :=
    (ENNReal.measurable_ofReal.comp (measurable_isWeight_div_sum p q m)).mul
      (hf.comp (measurable_select m))
  rw [lintegral_finsetSum _ fun m _ ↦ hmeas m,
    Finset.sum_congr rfl fun m _ ↦ hterm m, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← lintegral_const_mul (f := fun x ↦ g x * f x) _ (hg.mul hf), iwJoint_def,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply, ofReal_isWeight_div_inv_mul, hg_def]
  push_cast
  ring

/-- **Bochner integrals against the augmented proposal.** For a σ-finite proposal `q` and `f`
integrable against `iwJoint p q n`, the integral of `f` against `iwJoint p q n` is the mean, over
`n + 1` samples `y` of `q`, of `∑_m (w(y m) / ∑_j w(y j)) f(y m, Fin.removeNth m y)`. -/
theorem integral_iwJoint [SigmaFinite q] {f : Z × (Fin n → Z) → ℝ}
    (hf : Integrable f (iwJoint p q n)) :
    ∫ x, f x ∂iwJoint p q n =
      ∫ y, ∑ m, (isWeight p q (y m) / ∑ j, isWeight p q (y j)) *
        f (y m, Fin.removeNth m y) ∂Measure.pi fun _ : Fin (n + 1) ↦ q := by
  -- The probability of selecting the first of the samples `x.1, x.2 0, …, x.2 (n - 1)`.
  set g : Z × (Fin n → Z) → ℝ := fun x ↦
    isWeight p q x.1 / (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i)) with hg_def
  have hD : Measurable fun x : Z × (Fin n → Z) ↦ ENNReal.ofReal (isWeight p q x.1 /
      ((n + 1 : ℝ)⁻¹ * (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i)))) := by
    fun_prop
  have hDtop : ∀ᵐ x ∂q.prod (Measure.pi fun _ : Fin n ↦ q), ENNReal.ofReal (isWeight p q x.1 /
      ((n + 1 : ℝ)⁻¹ * (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i)))) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have htoReal (x : Z × (Fin n → Z)) : (ENNReal.ofReal (isWeight p q x.1 /
      ((n + 1 : ℝ)⁻¹ * (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i))))).toReal =
        (n + 1) * g x := by
    rw [ENNReal.toReal_ofReal (div_nonneg (isWeight_nonneg p q _) (mul_nonneg (by positivity)
      (add_nonneg (isWeight_nonneg p q _) (sum_nonneg fun _ _ ↦ isWeight_nonneg p q _)))),
      isWeight_div_inv_mul_eq]
  have hgf : Integrable (fun x ↦ g x * f x) (q.prod (Measure.pi fun _ : Fin n ↦ q)) := by
    have h := ((integrable_withDensity_iff_integrable_smul' hD hDtop).1 hf).const_mul
      ((n : ℝ) + 1)⁻¹
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, htoReal]
    field_simp
  -- Moving the sample at position `m` to the front carries `qⁿ⁺¹` to `q ⊗ qⁿ` and preserves the
  -- sum of the weights, so every position contributes the integral of `g f` against `q ⊗ qⁿ`.
  have hmp (m : Fin (n + 1)) := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ q) m
  have hcomp (m : Fin (n + 1)) (y : Fin (n + 1) → Z) :
      (isWeight p q (y m) / ∑ j, isWeight p q (y j)) * f (y m, Fin.removeNth m y) =
        (fun x ↦ g x * f x) (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) m y) := by
    simp [hg_def, isWeight_div_sum_eq p q y m]
  have hint (m : Fin (n + 1)) : Integrable (fun y ↦ (isWeight p q (y m) / ∑ j, isWeight p q (y j)) *
      f (y m, Fin.removeNth m y)) (Measure.pi fun _ : Fin (n + 1) ↦ q) :=
    (((hmp m).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hgf).congr
      (ae_of_all _ fun y ↦ (hcomp m y).symm)
  rw [integral_finsetSum _ fun m _ ↦ hint m,
    Finset.sum_congr rfl fun m _ ↦ (integral_congr_ae (ae_of_all _ (hcomp m))).trans
      ((hmp m).integral_comp' (fun x ↦ g x * f x)),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← integral_const_mul, iwJoint_def,
    integral_withDensity_eq_integral_toReal_smul hD hDtop]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, htoReal]
  push_cast
  ring

/-- The selection procedure, as a measure-valued function of the samples, is measurable. -/
private theorem measurable_sum_smul_dirac (p q : Measure Z) (n : ℕ) :
    Measurable fun y : Fin (n + 1) → Z ↦ ∑ m, ENNReal.ofReal
      (isWeight p q (y m) / ∑ j, isWeight p q (y j)) • Measure.dirac (y m, Fin.removeNth m y) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  exact Finset.measurable_sum _ fun m _ ↦
    (ENNReal.measurable_ofReal.comp (measurable_isWeight_div_sum p q m)).mul
      ((measurable_one.indicator hs).comp (measurable_select m))

/-- **The augmented proposal is the law of the selection procedure.** Draw `y` from `qⁿ⁺¹`,
select the index `m` with probability `w(y m) / ∑_j w(y j)`, and return the selected sample
followed by the others, `(y m, Fin.removeNth m y)`; if all the weights vanish, return nothing. For
a σ-finite proposal `q` and any `p`, the resulting law is `iwJoint p q n`. -/
theorem iwJoint_eq_bind [SigmaFinite q] :
    iwJoint p q n = (Measure.pi fun _ : Fin (n + 1) ↦ q).bind fun y ↦
      ∑ m, ENNReal.ofReal (isWeight p q (y m) / ∑ j, isWeight p q (y j)) •
        Measure.dirac (y m, Fin.removeNth m y) := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_sum_smul_dirac p q n).aemeasurable,
    ← lintegral_indicator_one hs, lintegral_iwJoint (measurable_one.indicator hs)]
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
  rw [← setLIntegral_one, Measure.restrict_univ, lintegral_iwJoint measurable_const,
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

end MeasureTheory.Measure
