/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Label shift

Under *label shift* (prior probability shift) a source law `pS ⊗ₘ κ` and a target law
`pT ⊗ₘ κ` of labelled pairs `(y, x) ∈ ι × X`, with finitely many classes `ι`, share the
class-conditional law `κ y` of the features and differ only in the class probabilities. With
`pT ≪ pS` and the class weights `w y = pT {y} / pS {y}`, the target law is the source law
reweighted by `w y`, which gives three identities:

* the **posterior correction** (Quiñonero-Candela et al., §1.5, (1.9)): if `q x y` is a source
  posterior, `pS ⊗ₘ κ ({y} ×ˢ B) = ∫_B q x y dPS_X` for the source feature law `PS_X`, then the
  target posterior is `w y q x y / ∑_l w l q x l`; the denominator is the density of the target
  feature law with respect to the source one, and where it vanishes the division by zero
  happens on a target-null set;
* the **risk identity**: the target risk of every loss is the source risk weighted by `w y`;
* the **confusion-matrix identity** (Lipton, Wang and Smola): for every map `h : X → ι`, the vector
  `(PT(h(X) = i))_i` of target masses is `C w`, with the source confusion matrix
  `C i j = PS(Y = j, h(X) = i)`; so `w = C⁻¹ (PT(h(X) = i))_i` when `C` is invertible. For a
  measurable classifier `h` this vector is the target law of its predictions; for a nonmeasurable
  `h` the masses are outer measures, and they need not form a law.

## Main results

* `MeasureTheory.Measure.AbsolutelyContinuous.measureReal_compProd_singleton_prod_eq_setIntegral`:
  the posterior correction.
* `MeasureTheory.Measure.AbsolutelyContinuous.integral_compProd_eq_integral_measureReal_div_mul`:
  the risk identity.
* `MeasureTheory.Measure.AbsolutelyContinuous.measureReal_compProd_eq_mulVec`: the
  confusion-matrix identity.
* `MeasureTheory.Measure.labelShift_spec`: the three together, with
  `w = C⁻¹ (PT(h(X) = i))_i` for an invertible confusion matrix `C`.

## References

* J. Quiñonero-Candela, M. Sugiyama, A. Schwaighofer and N. D. Lawrence (eds.), *Dataset Shift
  in Machine Learning*, MIT Press, 2009, §1.5, (1.9), pp. 12–13.
* Z. C. Lipton, Y.-X. Wang and A. J. Smola, *Detecting and correcting for label shift with black
  box predictors*, ICML 2018.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace MeasureTheory.Measure

variable {ι X : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace X] {pS pT : Measure ι} [IsFiniteMeasure pS] [IsFiniteMeasure pT]
  {κ : Kernel ι X}

omit [IsFiniteMeasure pT] in
/-- On the fibre over a class `j`, the target law is the source law multiplied by the class
weight `pT {j} / pS {j}`. -/
private theorem AbsolutelyContinuous.measureReal_compProd_inter_eq_mul [SFinite pT]
    (hac : pT ≪ pS) (j : ι) (T : Set (ι × X)) :
    (pT ⊗ₘ κ).real (Prod.fst ⁻¹' {j} ∩ T) =
      pT.real {j} / pS.real {j} * (pS ⊗ₘ κ).real (Prod.fst ⁻¹' {j} ∩ T) := by
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  simp only [measureReal_def, compProd_apply_preimage_fst_singleton_inter, ENNReal.toReal_mul]
  rcases eq_or_ne (pS {j}) 0 with h | h
  · simp [hac h, h]
  · field_simp [ENNReal.toReal_ne_zero.mpr ⟨h, measure_ne_top _ _⟩]

/-- **The risk identity under label shift.** If the target class law `pT` is absolutely
continuous with respect to the source class law `pS`, both finite, then for every loss `L` the
target risk `∫ L d(pT ⊗ₘ κ)` is the source risk weighted by `pT {y} / pS {y}`. No integrability
is needed: for a loss that is not target-integrable both sides vanish. -/
theorem AbsolutelyContinuous.integral_compProd_eq_integral_measureReal_div_mul [Countable ι]
    (hac : pT ≪ pS) (L : ι × X → ℝ) :
    ∫ z, L z ∂(pT ⊗ₘ κ) = ∫ z, (pT.real {z.1} / pS.real {z.1}) * L z ∂(pS ⊗ₘ κ) := by
  rw [integral_compProd_eq_integral_rnDeriv_mul pS pT κ hac L]
  refine integral_congr_ae (ae_compProd_of_ae_fst κ
    (p := fun j ↦ (pT.rnDeriv pS j).toReal = pT.real {j} / pS.real {j})
    (Set.to_countable _).measurableSet ?_ |>.mono fun z hz ↦ congrArg (· * L z) hz)
  refine ae_iff_of_countable.mpr fun j hj ↦ ?_
  rw [rnDeriv_eq_measure_singleton_div hj (measure_ne_top _ _), ENNReal.toReal_div,
    measureReal_def, measureReal_def]

/-- **The confusion-matrix identity** (Lipton, Wang and Smola). Under label shift with
`pT ≪ pS`, for a finite kernel `κ` and any map `h : X → ι`, the vector of target masses
`PT(h(X) = i)` is the source confusion matrix `C i j = PS(Y = j, h(X) = i)` applied to the class
weights `pT {j} / pS {j}`. No measurability of `h` is needed: in general this is an identity of
outer masses, and for a measurable classifier `h` the left side is the target law of the
predictions `h(x)`. -/
theorem AbsolutelyContinuous.measureReal_compProd_eq_mulVec [Fintype ι] (hac : pT ≪ pS)
    [IsFiniteKernel κ] (h : X → ι) :
    (fun i ↦ (pT ⊗ₘ κ).real {z | h z.2 = i}) =
      (Matrix.of fun i j ↦ (pS ⊗ₘ κ).real {z | z.1 = j ∧ h z.2 = i}) *ᵥ
        (fun j ↦ pT.real {j} / pS.real {j}) := by
  funext i
  have hfst (j : ι) : MeasurableSet (Prod.fst ⁻¹' {j} : Set (ι × X)) :=
    measurable_fst (measurableSet_singleton j)
  rw [← sum_measureReal_preimage_singleton_inter hfst _ (measure_ne_top _ _), Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hac.measureReal_compProd_inter_eq_mul, Matrix.of_apply, mul_comm, ofPred_and]
  -- `Prod.fst ⁻¹' {j}` and `{a | a.1 = j}` agree by definition of the preimage
  rfl

omit [IsFiniteMeasure pT] in
/-- For a Markov kernel and a source posterior `q`, each weighted posterior term
`x ↦ (pT {l} / pS {l}) q x l` is integrable and almost everywhere nonnegative for the source
feature law. -/
private theorem integrable_and_nonneg_weighted_posterior [IsMarkovKernel κ] (q : X → ι → ℝ)
    (hqS : ∀ j (B : Set X), MeasurableSet B →
      (pS ⊗ₘ κ).real ({j} ×ˢ B) = ∫ x in B, q x j ∂((pS ⊗ₘ κ).map Prod.snd)) (l : ι) :
    Integrable (fun x ↦ pT.real {l} / pS.real {l} * q x l) ((pS ⊗ₘ κ).map Prod.snd) ∧
      0 ≤ᵐ[(pS ⊗ₘ κ).map Prod.snd] fun x ↦ pT.real {l} / pS.real {l} * q x l := by
  rcases eq_or_ne (pS {l}) 0 with h0 | h0
  · have hw : pT.real {l} / pS.real {l} = 0 := by simp [measureReal_def, h0]
    simp only [hw, zero_mul]
    exact ⟨integrable_zero _ _ _, ae_of_all _ fun _ ↦ le_rfl⟩
  -- the posterior of class `l` integrates to `pS {l} ≠ 0`, so it is integrable
  have hmass : ∫ x, q x l ∂((pS ⊗ₘ κ).map Prod.snd) = pS.real {l} := by
    rw [← setIntegral_univ, ← hqS l univ MeasurableSet.univ, prod_univ, measureReal_def,
      ← fst_apply (measurableSet_singleton l), fst_compProd, measureReal_def]
  have hint : Integrable (q · l) ((pS ⊗ₘ κ).map Prod.snd) := Integrable.of_integral_ne_zero
    (hmass ▸ ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top _ _⟩)
  refine ⟨hint.const_mul _, ?_⟩
  filter_upwards [ae_nonneg_of_forall_setIntegral_nonneg hint fun s hs _ ↦
    (hqS l s hs) ▸ measureReal_nonneg] with x hx
  exact mul_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) hx

/-- **The posterior correction under label shift** (Quiñonero-Candela et al., §1.5, (1.9)). Let
`pT ≪ pS` be finite class laws, `κ` a Markov kernel, and `q` a source posterior:
`pS ⊗ₘ κ ({j} ×ˢ B) = ∫_B q x j dPS_X` for every class `j` and measurable `B`, with `PS_X` the
source feature law. Then the target posterior is `w j q x j / ∑_l w l q x l` with
`w l = pT {l} / pS {l}`, relative to the target feature law `PT_X`. The denominator is the density
of `PT_X` with respect to `PS_X`; it vanishes only on a `PT_X`-null set, where the quotient takes
the junk value `0`. -/
theorem AbsolutelyContinuous.measureReal_compProd_singleton_prod_eq_setIntegral [Fintype ι]
    (hac : pT ≪ pS) [IsMarkovKernel κ] (q : X → ι → ℝ) (hqS : ∀ j (B : Set X), MeasurableSet B →
      (pS ⊗ₘ κ).real ({j} ×ˢ B) = ∫ x in B, q x j ∂((pS ⊗ₘ κ).map Prod.snd))
    (j : ι) {B : Set X} (hB : MeasurableSet B) :
    (pT ⊗ₘ κ).real ({j} ×ˢ B) = ∫ x in B, (pT.real {j} / pS.real {j}) * q x j /
      ∑ l, (pT.real {l} / pS.real {l}) * q x l ∂((pT ⊗ₘ κ).map Prod.snd) := by
  set PS := (pS ⊗ₘ κ).map Prod.snd
  set w : ι → ℝ := fun l ↦ pT.real {l} / pS.real {l}
  set D : X → ℝ := fun x ↦ ∑ l, w l * q x l
  have hfst (l : ι) : MeasurableSet (Prod.fst ⁻¹' {l} : Set (ι × X)) :=
    measurable_fst (measurableSet_singleton l)
  have hterm := integrable_and_nonneg_weighted_posterior (pT := pT) q hqS
  have hDint : Integrable D PS := integrable_finsetSum _ fun l _ ↦ (hterm l).1
  have hD0 : ∀ᵐ x ∂PS, ∀ l, 0 ≤ w l * q x l := ae_all_iff.mpr fun l ↦ (hterm l).2
  -- the target feature law has density `D` with respect to the source one
  have hX : (pT ⊗ₘ κ).map Prod.snd = PS.withDensity fun x ↦ ENNReal.ofReal (D x) := by
    ext B hB
    rw [map_apply measurable_snd hB, withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal hDint.integrableOn (ae_restrict_of_ae
        (hD0.mono fun x hx ↦ Finset.sum_nonneg fun l _ ↦ hx l)),
      ← ofReal_measureReal (measure_ne_top _ _),
      ← sum_measureReal_preimage_singleton_inter hfst _ (measure_ne_top _ _),
      integral_finsetSum _ fun l _ ↦ (hterm l).1.integrableOn]
    refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [hac.measureReal_compProd_inter_eq_mul, ← Set.prod_eq, hqS l B hB, integral_const_mul]
  rw [Set.prod_eq, hac.measureReal_compProd_inter_eq_mul, ← Set.prod_eq, hqS j B hB,
    ← integral_const_mul, hX, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (f := fun x ↦ ENNReal.ofReal (D x))
      (ENNReal.measurable_ofReal.comp_aemeasurable hDint.aemeasurable).restrict
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hB]
  -- `D (w_j q_j / D) = w_j q_j`, also where `D` vanishes, since then every term vanishes
  refine setIntegral_congr_ae hB ?_
  filter_upwards [hD0] with x hx _
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun l _ ↦ hx l), smul_eq_mul]
  rcases eq_or_ne (D x) 0 with h | h
  · have hj := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hx l).mp h j (Finset.mem_univ _)
    simp only [D] at h
    rw [h, hj, zero_div, mul_zero]
  · exact (mul_div_cancel₀ _ h).symm

variable (pS pT κ) in
/-- **Label shift** (Quiñonero-Candela et al., §1.5; Lipton, Wang and Smola). Let `pT ≪ pS` be
finite laws of the classes, `κ` a common Markov kernel of class-conditional feature laws, and `q`
a source posterior. With the class weights `w j = pT {j} / pS {j}`:
the target posterior is `w j q x j / ∑_l w l q x l`; the target risk of every loss is the source
risk weighted by `w`; and for every map `h : X → ι`, the vector `(PT(h = i))_i` of target masses
is `C w` for the source confusion matrix `C i j = PS(Y = j, h(X) = i)`, so that
`w = C⁻¹ (PT(h = i))_i` when `C` is invertible. For a measurable classifier `h` the vector
`(PT(h = i))_i` is the target law of the predictions; otherwise its entries are outer masses. -/
theorem labelShift_spec [Fintype ι] [DecidableEq ι] (hac : pT ≪ pS) [IsMarkovKernel κ]
    (q : X → ι → ℝ)
    (hqS : ∀ j (B : Set X), MeasurableSet B →
      (pS ⊗ₘ κ).real ({j} ×ˢ B) = ∫ x in B, q x j ∂((pS ⊗ₘ κ).map Prod.snd)) :
    (∀ j (B : Set X), MeasurableSet B → (pT ⊗ₘ κ).real ({j} ×ˢ B) =
        ∫ x in B, (pT.real {j} / pS.real {j}) * q x j /
          ∑ l, (pT.real {l} / pS.real {l}) * q x l ∂((pT ⊗ₘ κ).map Prod.snd)) ∧
      (∀ L : ι × X → ℝ,
        ∫ z, L z ∂(pT ⊗ₘ κ) = ∫ z, (pT.real {z.1} / pS.real {z.1}) * L z ∂(pS ⊗ₘ κ)) ∧
      ∀ h : X → ι,
        (fun i ↦ (pT ⊗ₘ κ).real {z | h z.2 = i}) =
            (Matrix.of fun i j ↦ (pS ⊗ₘ κ).real {z | z.1 = j ∧ h z.2 = i}) *ᵥ
              (fun j ↦ pT.real {j} / pS.real {j}) ∧
          (IsUnit (Matrix.of fun i j ↦ (pS ⊗ₘ κ).real {z | z.1 = j ∧ h z.2 = i}).det →
            (fun j ↦ pT.real {j} / pS.real {j}) =
              (Matrix.of fun i j ↦ (pS ⊗ₘ κ).real {z | z.1 = j ∧ h z.2 = i})⁻¹ *ᵥ
                (fun i ↦ (pT ⊗ₘ κ).real {z | h z.2 = i})) := by
  refine ⟨fun j B hB ↦ hac.measureReal_compProd_singleton_prod_eq_setIntegral q hqS j hB,
    hac.integral_compProd_eq_integral_measureReal_div_mul, fun h ↦
      ⟨hac.measureReal_compProd_eq_mulVec h, fun hdet ↦ ?_⟩⟩
  have := Matrix.invertibleOfIsUnitDet _ hdet
  exact (Matrix.inv_mulVec_eq_vec (hac.measureReal_compProd_eq_mulVec h)).symm

end MeasureTheory.Measure
