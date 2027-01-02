/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Statistics.Asymptotic.EmpiricalProcess.PointwiseSeparable
public import TauCeti.Statistics.Learning.Rademacher.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Algebra.BigOperators.Expect
import TauCeti.Data.Real.Supremum

/-!
# The empirical Rademacher complexity of a bounded class

For a nonempty class `f : T → Z → ℝ` whose values on the sample `z` are bounded, every supremum in
the empirical Rademacher complexity is finite, and the complexity is the real average
`𝔼 σ, sup_t n⁻¹ ∑ i, σ_i f t (z i)` over the sign vectors. This file records that formula, the
resulting uniform bound and bounded differences of the real value of the complexity, and the
measurability of the complexity in the sample for a pointwise separable class of measurable
functions, for instance a countable one.

## Main results

* `TauCeti.bddAbove_range_inv_mul_sum_labelSign_mul`: for a class bounded on the sample, each
  supremum in the complexity is a supremum of a set of reals bounded above.
* `TauCeti.empiricalRademacherComplexity_eq_coe`: for a nonempty class bounded on the sample, the
  complexity is the real number `𝔼 σ, sup_t n⁻¹ ∑ i, σ_i f t (z i)`, with real suprema.
* `TauCeti.coe_toReal_empiricalRademacherComplexity`: the complexity of a nonempty class that is
  bounded at every point of the sample is a real number.
* `TauCeti.abs_toReal_empiricalRademacherComplexity_le`: for a class bounded by `M` on the sample,
  the real value of the complexity is bounded by `|M|`.
* `TauCeti.IsPointwiseSeparable.measurable_empiricalRademacherComplexity`,
  `TauCeti.IsPointwiseSeparable.measurable_toReal_empiricalRademacherComplexity`: the complexity of
  a pointwise separable class of measurable functions, and its real value, are measurable functions
  of the sample.
* `TauCeti.IsPointwiseSeparable.integrable_toReal_empiricalRademacherComplexity`: under a finite
  measure, a pointwise separable class of a.e. measurable functions with an integrable envelope
  has empirical Rademacher complexity with integrable real value.
* `TauCeti.abs_toReal_empiricalRademacherComplexity_sub_le`: the complexity of a class with values
  in `[a, b]` has bounded differences `(b - a) / n`.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators

namespace TauCeti

variable {T Z : Type*} {n : ℕ}

/-- A normalized Rademacher sum of a vector bounded by `M` is bounded by `|M|`. -/
private theorem abs_inv_mul_sum_labelSign_mul_le (σ : Fin n → Bool) {x : Fin n → ℝ} {M : ℝ}
    (hx : ∀ i, |x i| ≤ M) : |(n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * x i| ≤ |M| := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp
  rw [inv_mul_sum_eq_expect]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ ↦ ?_)
  rw [abs_mul, abs_labelSign, one_mul]
  exact (hx i).trans (le_abs_self M)

/-- The Rademacher suprema of a class bounded by `M` on the sample are bounded above. -/
theorem bddAbove_range_inv_mul_sum_labelSign_mul (f : T → Z → ℝ) (z : Fin n → Z)
    (σ : Fin n → Bool) {M : ℝ} (hM : ∀ t i, |f t (z i)| ≤ M) :
    BddAbove (Set.range fun t ↦ (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) :=
  ⟨|M|, Set.forall_mem_range.2 fun t ↦
    (le_abs_self _).trans (abs_inv_mul_sum_labelSign_mul_le σ (hM t))⟩

/-- For a nonempty class whose values on the sample are bounded, every supremum in the empirical
Rademacher complexity is finite, and the complexity is the real average
`𝔼 σ, sup_t n⁻¹ ∑ i, σ_i f t (z i)` over the sign vectors, the suprema taken in `ℝ`. -/
theorem empiricalRademacherComplexity_eq_coe [Nonempty T] (f : T → Z → ℝ) (z : Fin n → Z)
    {M : ℝ} (hM : ∀ t i, |f t (z i)| ≤ M) :
    empiricalRademacherComplexity f z =
      ((𝔼 σ : Fin n → Bool, ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) := by
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  rw [empiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card, hcard, div_eq_inv_mul,
    EReal.coe_mul, EReal.coe_finsetSum]
  congr 1
  refine sum_congr rfl fun σ _ ↦ ?_
  exact (Monotone.map_ciSup_of_continuousAt continuous_coe_real_ereal.continuousAt
    EReal.coe_strictMono.monotone (bddAbove_range_inv_mul_sum_labelSign_mul f z σ hM)).symm

/-- For a nonempty class that is bounded at each point of the sample, the empirical Rademacher
complexity is a real number: it is neither `⊥` nor `⊤`. -/
theorem coe_toReal_empiricalRademacherComplexity [Nonempty T] {f : T → Z → ℝ} {z : Fin n → Z}
    (hf : ∀ i, BddAbove (Set.range fun t ↦ |f t (z i)|)) :
    ((empiricalRademacherComplexity f z).toReal : EReal) = empiricalRademacherComplexity f z := by
  choose B hB using hf
  obtain ⟨M, hM⟩ := Finite.bddAbove_range B
  rw [empiricalRademacherComplexity_eq_coe f z fun t i ↦
    (hB i (Set.mem_range_self t)).trans (hM (Set.mem_range_self i)), EReal.toReal_coe]

/-- The real value of the empirical Rademacher complexity of a class bounded by `M` on the sample
is bounded by `|M|`. -/
theorem abs_toReal_empiricalRademacherComplexity_le (f : T → Z → ℝ) (z : Fin n → Z)
    {M : ℝ} (hM : ∀ t i, |f t (z i)| ≤ M) : |(empiricalRademacherComplexity f z).toReal| ≤ |M| := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  rw [empiricalRademacherComplexity_eq_coe f z hM, EReal.toReal_coe]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun σ _ ↦ ?_)
  exact Real.abs_iSup_le_of_abs_le (abs_nonneg M) fun t ↦
    abs_inv_mul_sum_labelSign_mul_le σ (hM t)

-- For fixed signs, the normalized sums form a pointwise separable class on samples.
private theorem IsPointwiseSeparable.rademacherSum {f : T → Z → ℝ}
    (hsep : IsPointwiseSeparable f) (σ : Fin n → Bool) :
    IsPointwiseSeparable fun t (z : Fin n → Z) ↦
      (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) :=
  hsep.of_forall_tendsto fun _ _ h z ↦ (continuous_coe_real_ereal.tendsto _).comp
    ((tendsto_finsetSum _ fun i _ ↦ (h (z i)).const_mul _).const_mul _)

variable [MeasurableSpace Z]

/-- The empirical Rademacher complexity of a pointwise separable class of measurable functions is a
measurable function of the sample. -/
theorem IsPointwiseSeparable.measurable_empiricalRademacherComplexity {f : T → Z → ℝ}
    (hsep : IsPointwiseSeparable f) (hf : ∀ t, Measurable (f t)) :
    Measurable fun z : Fin n → Z ↦ empiricalRademacherComplexity f z := by
  simp only [empiricalRademacherComplexity_def]
  refine Measurable.const_mul (Finset.measurable_sum _ fun σ _ ↦ ?_) _
  exact (hsep.rademacherSum σ).measurable_iSup fun t ↦
    measurable_coe_real_ereal.comp (by fun_prop)

/-- The real value of the empirical Rademacher complexity of a pointwise separable class of
measurable functions is a measurable function of the sample. -/
theorem IsPointwiseSeparable.measurable_toReal_empiricalRademacherComplexity {f : T → Z → ℝ}
    (hsep : IsPointwiseSeparable f) (hf : ∀ t, Measurable (f t)) :
    Measurable fun z : Fin n → Z ↦ (empiricalRademacherComplexity f z).toReal :=
  (hsep.measurable_empiricalRademacherComplexity hf).ereal_toReal

open MeasureTheory in
/-- For a pointwise separable class of a.e. measurable functions with an envelope `F` integrable
under a finite measure `P`, the real value of the empirical Rademacher complexity is integrable
under the law `Measure.pi fun _ ↦ P` of the sample. -/
theorem IsPointwiseSeparable.integrable_toReal_empiricalRademacherComplexity
    {f : T → Z → ℝ} (hsep : IsPointwiseSeparable f) {P : Measure Z}
    [IsFiniteMeasure P] (hf : ∀ t, AEMeasurable (f t) P)
    {F : Z → ℝ} (hF : Integrable F P) (hfF : ∀ᵐ w ∂P, ∀ t, |f t w| ≤ F w) :
    Integrable (fun z : Fin n → Z ↦ (empiricalRademacherComplexity f z).toReal)
      (Measure.pi fun _ ↦ P) := by
  have hFi : Integrable (fun z : Fin n → Z ↦ ∑ i, F (z i)) (Measure.pi fun _ ↦ P) :=
    integrable_finsetSum _ fun i _ ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ P) hF
  have hm : AEMeasurable (fun z : Fin n → Z ↦ empiricalRademacherComplexity f z)
      (Measure.pi fun _ ↦ P) := by
    simp only [empiricalRademacherComplexity_def]
    apply AEMeasurable.const_mul
    refine Finset.aemeasurable_fun_sum _ fun σ _ ↦ ?_
    obtain ⟨S, hS, heq⟩ := (hsep.rademacherSum σ).exists_countable_iSup_eq
    have := hS.to_subtype
    simp_rw [heq]
    refine AEMeasurable.iSup fun t ↦ measurable_coe_real_ereal.comp_aemeasurable ?_
    apply AEMeasurable.const_mul
    refine Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_
    exact ((hf t).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ i)).const_mul _
  refine hFi.abs.mono' hm.ereal_toReal.aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 fun _ : Fin n ↦ Measure.tendsto_eval_ae_ae.eventually hfF] with z hz
  rw [Real.norm_eq_abs]
  exact abs_toReal_empiricalRademacherComplexity_le f z fun t i ↦ (hz i t).trans
    (single_le_sum (f := fun i ↦ F (z i)) (fun i _ ↦ (abs_nonneg _).trans (hz i t)) (mem_univ i))

omit [MeasurableSpace Z]

/-- Changing the coordinate `i` of the sample changes each normalized Rademacher sum of a function
with values in `[a, b]` by at most `(b - a) / n`. -/
private theorem abs_inv_mul_sum_labelSign_mul_sub_le {g : Z → ℝ} {a b : ℝ}
    (hg : ∀ w, g w ∈ Set.Icc a b) (σ : Fin n → Bool) {i : Fin n} {x x' : Fin n → Z}
    (hx : ∀ l, l ≠ i → x l = x' l) :
    |(n : ℝ)⁻¹ * ∑ l, labelSign (σ l) * g (x l) - (n : ℝ)⁻¹ * ∑ l, labelSign (σ l) * g (x' l)| ≤
      (b - a) / n := by
  -- only the `i`-th summand changes
  have hsum : ∑ l, labelSign (σ l) * g (x l) - ∑ l, labelSign (σ l) * g (x' l) =
      labelSign (σ i) * (g (x i) - g (x' i)) := by
    rw [← sum_sub_distrib, sum_eq_single i (fun l _ hl ↦ by rw [hx l hl, sub_self]) (by simp),
      mul_sub]
  rw [← mul_sub, hsum]
  simp only [inv_mul_eq_div, abs_div, abs_mul, abs_labelSign, one_mul, Nat.abs_cast]
  gcongr
  exact abs_sub_le_of_le_of_le (hg (x i)).1 (hg (x i)).2 (hg (x' i)).1 (hg (x' i)).2

/-- **Bounded differences of the empirical Rademacher complexity.** For a class with values in
`[a, b]`, changing one point of the sample changes the empirical Rademacher complexity by at most
`(b - a) / n`. -/
theorem abs_toReal_empiricalRademacherComplexity_sub_le [Nonempty T] {f : T → Z → ℝ} {a b : ℝ}
    (hf : ∀ t w, f t w ∈ Set.Icc a b) (i : Fin n) {x x' : Fin n → Z}
    (hx : ∀ l, l ≠ i → x l = x' l) :
    |(empiricalRademacherComplexity f x).toReal - (empiricalRademacherComplexity f x').toReal| ≤
      (b - a) / n := by
  have hM : ∀ t w, |f t w| ≤ max |a| |b| := fun t w ↦ abs_le_max_abs_abs (hf t w).1 (hf t w).2
  have hc : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 ((hf (Classical.arbitrary T) (x i)).1.trans
    (hf (Classical.arbitrary T) (x i)).2)) n.cast_nonneg
  rw [empiricalRademacherComplexity_eq_coe f x fun t l ↦ hM t (x l),
    empiricalRademacherComplexity_eq_coe f x' fun t l ↦ hM t (x' l), EReal.toReal_coe,
    EReal.toReal_coe, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun σ _ ↦ ?_)
  exact Real.abs_iSup_sub_iSup_le_of_abs_le hc fun t ↦
    abs_inv_mul_sum_labelSign_mul_sub_le (hf t) σ hx

end TauCeti
