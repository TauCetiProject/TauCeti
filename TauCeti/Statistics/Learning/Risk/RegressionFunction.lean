/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Statistics.Learning.Risk.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Regression functions for binary classification

For a finite joint measure of features and Boolean labels, a regression function gives the
conditional probability of the label `true` as a function of the feature. Its integrals over feature
sets recover the positive-label rectangle masses, and integrating its complement recovers the
negative-label masses. `IsRegressionFunction.integrable_ite_one_sub` establishes integrability
of conditional error on the feature marginal, and
`IsRegressionFunction.classificationError_eq_integral` identifies its integral with
`classificationError`. On a feature set carrying no mass with label `false`, a regression function
is almost everywhere `1` (`IsRegressionFunction.ae_restrict_eq_one`), and so attains the value `1`
on the set if the set has positive mass; symmetrically for label `true` and the value `0`.

A finite joint measure admits a regression function, unique almost everywhere for its feature
marginal. For a finite feature measure and a Markov kernel, the kernel's mass at `true` is a
regression function for the resulting joint measure. Existence uses Mathlib's conditional kernel
`MeasureTheory.Measure.condKernel`.

## References

* L. Devroye, L. Györfi, G. Lugosi, *A Probabilistic Theory of Pattern Recognition* (1996), §2.1.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- A version of the conditional probability of label `true` given the feature under a finite
joint measure. It is measurable, takes values in `[0, 1]`, and integrates against the feature
marginal over each measurable feature set to give the mass of that set with label `true`. -/
@[mk_iff]
structure IsRegressionFunction (P : Measure (X × Bool)) [IsFiniteMeasure P] (η : X → ℝ) : Prop where
  /-- The regression function is measurable. -/
  measurable : Measurable η
  /-- The regression function takes values in the unit interval at every feature. -/
  mem_Icc : ∀ x, η x ∈ Icc (0 : ℝ) 1
  /-- Integrating over a feature set gives its positive-label mass. -/
  measureReal_prod_true : ∀ ⦃A : Set X⦄, MeasurableSet A →
    P.real (A ×ˢ {true}) = ∫ x in A, η x ∂(P.map Prod.fst)

variable {P : Measure (X × Bool)} [IsFiniteMeasure P] {η η' : X → ℝ}

/-- A regression function is integrable for the feature marginal of a finite measure. -/
theorem IsRegressionFunction.integrable (hη : IsRegressionFunction P η) :
    Integrable η (P.map Prod.fst) :=
  Integrable.of_bound hη.measurable.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hη.mem_Icc x).1]
      exact (hη.mem_Icc x).2)

/-- The complement of a regression function integrates to the negative-label mass. -/
theorem IsRegressionFunction.measureReal_prod_false (hη : IsRegressionFunction P η)
    {A : Set X} (hA : MeasurableSet A) :
    P.real (A ×ˢ {false}) = ∫ x in A, (1 - η x) ∂(P.map Prod.fst) := by
  have hfalse : A ×ˢ ({false} : Set Bool) = Prod.fst ⁻¹' A \ (A ×ˢ {true}) := by
    ext ⟨x, b⟩
    cases b <;> simp [mem_sdiff]
  rw [hfalse,
    measureReal_sdiff (prod_subset_preimage_fst _ _) (hA.prod (measurableSet_singleton _)),
    hη.measureReal_prod_true hA, integral_sub (integrable_const _) hη.integrable.integrableOn,
    setIntegral_one_eq_measureReal, map_measureReal_apply measurable_fst hA]

/-- The feature marginal of a label slice is the full marginal weighted by the conditional
probability of that label. -/
theorem IsRegressionFunction.map_restrict_prod_eq_withDensity (hη : IsRegressionFunction P η)
    (b : Bool) :
    (P.restrict (univ ×ˢ {b})).map Prod.fst =
      (P.map Prod.fst).withDensity (fun x ↦ ENNReal.ofReal (if b then η x else 1 - η x)) := by
  ext A hA
  have hinter : Prod.fst ⁻¹' A ∩ (univ ×ˢ ({b} : Set Bool)) = A ×ˢ {b} := by
    rw [← prod_univ]
    simp [prod_inter_prod]
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA), hinter,
    withDensity_apply _ hA]
  have hmass : P.real (A ×ˢ {b}) =
      ∫ x in A, (if b then η x else 1 - η x) ∂(P.map Prod.fst) := by
    cases b
    · simpa only [Bool.false_eq_true, ite_false] using hη.measureReal_prod_false hA
    · simpa only [ite_true] using hη.measureReal_prod_true hA
  have hInt : Integrable (fun x ↦ if b then η x else 1 - η x) (P.map Prod.fst) := by
    cases b
    · simpa only [Bool.false_eq_true, ite_false] using (integrable_const 1).sub' hη.integrable
    · simpa only [ite_true] using hη.integrable
  have hnonneg : 0 ≤ᵐ[(P.map Prod.fst).restrict A]
      (fun x ↦ if b then η x else 1 - η x) := ae_of_all _ fun x ↦ by
    simp only [Pi.zero_apply]
    split
    · exact (hη.mem_Icc x).1
    · exact sub_nonneg.mpr (hη.mem_Icc x).2
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.integrableOn hnonneg, ← hmass,
    ofReal_measureReal]

/-- A measurable, unit-interval-valued modification on a marginal null set is still a regression
function. -/
theorem IsRegressionFunction.congr (hη : IsRegressionFunction P η)
    (h : η =ᵐ[P.map Prod.fst] η') (hη' : Measurable η') (h01 : ∀ x, η' x ∈ Icc (0 : ℝ) 1) :
    IsRegressionFunction P η' :=
  ⟨hη', h01, fun _ hA ↦ (hη.measureReal_prod_true hA).trans
    (integral_congr_ae (ae_restrict_of_ae h))⟩

/-- Two regression functions for the same finite joint measure agree almost everywhere with
respect to its feature marginal. -/
theorem IsRegressionFunction.ae_eq (hη : IsRegressionFunction P η)
    (hη' : IsRegressionFunction P η') : η =ᵐ[P.map Prod.fst] η' :=
  hη.integrable.ae_eq_of_forall_setIntegral_eq η η' hη'.integrable
    (fun _ hA _ ↦ (hη.measureReal_prod_true hA).symm.trans (hη'.measureReal_prod_true hA))

/-- On a measurable feature set carrying no mass with label `false`, a regression function is
`1` almost everywhere for the feature marginal. -/
theorem IsRegressionFunction.ae_restrict_eq_one (hη : IsRegressionFunction P η) {A : Set X}
    (hA : MeasurableSet A) (hfalse : P (A ×ˢ {false}) = 0) :
    ∀ᵐ x ∂(P.map Prod.fst).restrict A, η x = 1 := by
  have hzero : ∫ x in A, (1 - η x) ∂(P.map Prod.fst) = 0 := by
    rw [← hη.measureReal_prod_false hA, measureReal_def, hfalse, ENNReal.toReal_zero]
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x ↦ sub_nonneg.mpr (hη.mem_Icc x).2)
    ((integrable_const 1).sub hη.integrable).integrableOn).mp hzero
  filter_upwards [hae] with x hx
  exact (sub_eq_zero.mp hx).symm

/-- On a measurable feature set carrying no mass with label `true`, a regression function is
`0` almost everywhere for the feature marginal. -/
theorem IsRegressionFunction.ae_restrict_eq_zero (hη : IsRegressionFunction P η) {A : Set X}
    (hA : MeasurableSet A) (htrue : P (A ×ˢ {true}) = 0) :
    ∀ᵐ x ∂(P.map Prod.fst).restrict A, η x = 0 := by
  have hzero : ∫ x in A, η x ∂(P.map Prod.fst) = 0 := by
    rw [← hη.measureReal_prod_true hA, measureReal_def, htrue, ENNReal.toReal_zero]
  exact (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ (hη.mem_Icc x).1)
    hη.integrable.integrableOn).mp hzero

/-- If a measurable feature set has positive mass with label `true` and no mass with label
`false`, every regression function takes the value `1` somewhere on it. -/
theorem IsRegressionFunction.exists_mem_eq_one (hη : IsRegressionFunction P η) {A : Set X}
    (hA : MeasurableSet A) (htrue : P (A ×ˢ {true}) ≠ 0) (hfalse : P (A ×ˢ {false}) = 0) :
    ∃ x ∈ A, η x = 1 := by
  refine Measure.exists_mem_of_measure_ne_zero_of_ae ?_ (hη.ae_restrict_eq_one hA hfalse)
  rw [Measure.map_apply measurable_fst hA]
  exact fun h ↦ htrue (measure_mono_null (Set.prod_subset_preimage_fst _ _) h)

/-- If a measurable feature set has positive mass with label `false` and no mass with label
`true`, every regression function takes the value `0` somewhere on it. -/
theorem IsRegressionFunction.exists_mem_eq_zero (hη : IsRegressionFunction P η) {A : Set X}
    (hA : MeasurableSet A) (hfalse : P (A ×ˢ {false}) ≠ 0) (htrue : P (A ×ˢ {true}) = 0) :
    ∃ x ∈ A, η x = 0 := by
  refine Measure.exists_mem_of_measure_ne_zero_of_ae ?_ (hη.ae_restrict_eq_zero hA htrue)
  rw [Measure.map_apply measurable_fst hA]
  exact fun h ↦ hfalse (measure_mono_null (Set.prod_subset_preimage_fst _ _) h)

/-- The conditional error of an almost everywhere measurable classifier is integrable
against the feature marginal of a finite joint measure with a regression function. -/
theorem IsRegressionFunction.integrable_ite_one_sub (hη : IsRegressionFunction P η)
    {h : X → Bool} (hh : AEMeasurable h (P.map Prod.fst)) :
    Integrable (fun x ↦ if h x then 1 - η x else η x) (P.map Prod.fst) := by
  classical
  have hs : NullMeasurableSet (h ⁻¹' {true}) (P.map Prod.fst) :=
    hh.nullMeasurableSet_preimage (measurableSet_singleton true)
  have hc : Integrable (fun x ↦ 1 - η x) (P.map Prod.fst) :=
    (integrable_const 1).sub' hη.integrable
  refine (Integrable.piecewise hs hc.integrableOn hη.integrable.integrableOn).congr
    (ae_of_all _ fun x ↦ ?_)
  simp only [Set.piecewise, Set.mem_preimage, Set.mem_singleton_iff]

/-- A measurable classifier's error is the integral of its conditional error probability
against the feature marginal (Devroye–Györfi–Lugosi, §2.1). -/
theorem IsRegressionFunction.classificationError_eq_integral (hη : IsRegressionFunction P η)
    {h : X → Bool} (hh : Measurable h) :
    classificationError P h =
      ∫ x, (if h x then 1 - η x else η x) ∂(P.map Prod.fst) := by
  classical
  let A : Set X := h ⁻¹' {true}
  have hA : MeasurableSet A := hh (measurableSet_singleton true)
  have herror : {z : X × Bool | h z.1 ≠ z.2} = A ×ˢ {false} ∪ Aᶜ ×ˢ {true} := by
    ext ⟨x, b⟩
    cases hx : h x <;> cases b <;> simp [A, hx]
  have hdisj : Disjoint (A ×ˢ ({false} : Set Bool)) (Aᶜ ×ˢ {true}) :=
    disjoint_prod.mpr (Or.inl disjoint_compl_right)
  have hmass : classificationError P h = P.real (A ×ˢ {false}) + P.real (Aᶜ ×ˢ {true}) := by
    rw [classificationError_def, herror, measureReal_union hdisj
      (hA.compl.prod (measurableSet_singleton true))]
  rw [hmass, hη.measureReal_prod_false hA, hη.measureReal_prod_true hA.compl,
    ← integral_add_compl hA (hη.integrable_ite_one_sub hh.aemeasurable)]
  congr 1
  · exact setIntegral_congr_fun hA fun x hx ↦ by
      have htrue : h x = true := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)
      simp only [htrue, ite_true]
  · exact setIntegral_congr_fun hA.compl fun x hx ↦ by
      have hnot : h x ≠ true := by
        simpa only [A, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] using hx
      exact (ite_eq_right hnot).symm

/-- Splitting a lower integral over features and labels by the label: against a finite joint
measure with a regression function `η`, the integral of a measurable `f` is the integral over the
feature marginal of `η x f(x, true) + (1 - η x) f(x, false)`. -/
theorem IsRegressionFunction.lintegral_eq (hη : IsRegressionFunction P η)
    {f : X × Bool → ENNReal} (hf : Measurable f) :
    ∫⁻ z, f z ∂P = ∫⁻ x, (ENNReal.ofReal (η x) * f (x, true) +
      ENNReal.ofReal (1 - η x) * f (x, false)) ∂(P.map Prod.fst) := by
  -- The integral over the slice of label `b` is an integral against the weighted marginal.
  have hslice : ∀ b : Bool, ∫⁻ z in univ ×ˢ {b}, f z ∂P =
      ∫⁻ x, ENNReal.ofReal (if b then η x else 1 - η x) * f (x, b) ∂(P.map Prod.fst) := by
    intro b
    have hfb : Measurable fun x ↦ f (x, b) := hf.comp measurable_prodMk_right
    have hdens : Measurable fun x ↦ ENNReal.ofReal (if b then η x else 1 - η x) := by
      cases b
      · exact (measurable_const.sub hη.measurable).ennreal_ofReal
      · exact hη.measurable.ennreal_ofReal
    rw [setLIntegral_congr_fun (MeasurableSet.univ.prod (measurableSet_singleton b))
        (g := fun z ↦ f (z.1, b)) fun z hz ↦ by rw [← (mem_singleton_iff.mp hz.2)],
      ← lintegral_map hfb measurable_fst, hη.map_restrict_prod_eq_withDensity b,
      lintegral_withDensity_eq_lintegral_mul _ hdens hfb]
    rfl
  have hcompl : ((univ : Set X) ×ˢ ({true} : Set Bool))ᶜ = univ ×ˢ {false} := by
    ext ⟨x, b⟩
    cases b <;> simp
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (η x) * f (x, true) :=
    hη.measurable.ennreal_ofReal.mul (hf.comp measurable_prodMk_right)
  rw [← lintegral_add_compl f (MeasurableSet.univ.prod (measurableSet_singleton true)), hcompl,
    hslice, hslice, lintegral_add_left hmeas]
  simp only [ite_true, Bool.false_eq_true, ite_false]

end TauCeti

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- For a finite feature measure, a Markov kernel's probability of `true` is a regression function
of the resulting joint measure. -/
theorem isRegressionFunction_compProd (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Bool)
    [IsMarkovKernel κ] : TauCeti.IsRegressionFunction (μ ⊗ₘ κ) (fun x ↦ (κ x).real {true}) := by
  have hm := κ.measurable_coe (measurableSet_singleton true)
  refine ⟨hm.ennreal_toReal, fun x ↦ ⟨measureReal_nonneg, measureReal_le_one⟩, fun A hA ↦ ?_⟩
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := by rw [← Measure.fst, Measure.fst_compProd]
  rw [hfst, measureReal_def, Measure.compProd_apply_prod hA (measurableSet_singleton true)]
  exact (integral_toReal hm.aemeasurable
    (ae_of_all _ fun x ↦ measure_lt_top (κ x) {true})).symm

/-- Every finite joint measure of features and Boolean labels admits a regression function. -/
theorem exists_isRegressionFunction (P : Measure (X × Bool)) [IsFiniteMeasure P] :
    ∃ η : X → ℝ, TauCeti.IsRegressionFunction P η := by
  refine ⟨fun x ↦ (P.condKernel x).real {true}, ?_⟩
  simpa only [P.disintegrate P.condKernel] using P.fst.isRegressionFunction_compProd P.condKernel

end MeasureTheory.Measure
