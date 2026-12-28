/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Labelled two-class models

`classModel p Q` models the joint law of a feature and its Boolean class label, with prior
`p` on `true` and class-conditional measures `Q`. When the class measures are probabilities,
`map_fst_classModel` gives the feature marginal against which to integrate a posterior
probability of `true`, and `classModel_prod_true` gives the mass that integral must match on
each measurable feature set; `classModel_prod_false` gives the mass labelled `false`.

The construction uses `MeasureTheory.Measure.map` to attach labels before mixing the measures.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {X : Type*} [MeasurableSpace X]

/-- The labelled measure for prior `p` and class measures `Q`: the `true` class is weighted by `p`
and the `false` class by `1 - p`. The class measures need not be normalized. -/
noncomputable def classModel (p : unitInterval) (Q : Bool → Measure X) : Measure (X × Bool) :=
  unitInterval.toNNReal p • (Q true).map (fun x ↦ (x, true)) +
    unitInterval.toNNReal (unitInterval.symm p) • (Q false).map (fun x ↦ (x, false))

/-- The labelled model is the prior-weighted sum of the two labelled pushforwards. -/
theorem classModel_eq_add (p : unitInterval) (Q : Bool → Measure X) :
    classModel p Q =
      unitInterval.toNNReal p • (Q true).map (fun x ↦ (x, true)) +
        unitInterval.toNNReal (unitInterval.symm p) • (Q false).map (fun x ↦ (x, false)) := by
  rw [classModel]

/-- The mass of a set in the labelled model is the weighted sum of its two class sections,
without a measurability assumption on the set. -/
@[simp low]
theorem classModel_apply (p : unitInterval) (Q : Bool → Measure X) (s : Set (X × Bool)) :
    classModel p Q s =
      (unitInterval.toNNReal p : ℝ≥0∞) * Q true ((fun x ↦ (x, true)) ⁻¹' s) +
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) *
          Q false ((fun x ↦ (x, false)) ⁻¹' s) := by
  simp only [classModel_eq_add, add_apply, Measure.coe_nnreal_smul_apply,
    (measurableEmbedding_prod_mk_right true).map_apply,
    (measurableEmbedding_prod_mk_right false).map_apply]

/-- The feature marginal of `classModel p Q` is the mixture of `Q true` and `Q false`
with weights `p` and `1 - p`. -/
@[simp]
theorem map_fst_classModel (p : unitInterval) (Q : Bool → Measure X) :
    (classModel p Q).map Prod.fst =
      unitInterval.toNNReal p • Q true + unitInterval.toNNReal (unitInterval.symm p) • Q false := by
  have hfst : Measurable (Prod.fst : X × Bool → X) := measurable_fst
  have hlabel (b : Bool) : Measurable (fun x : X ↦ (x, b)) :=
    (measurableEmbedding_prod_mk_right b).measurable
  rw [classModel_eq_add]
  simp only [Measure.map_add _ _ hfst, Measure.map_smul _ hfst.aemeasurable,
    Measure.map_map hfst (hlabel _), Function.comp_def, Measure.map_id']

/-- Finite class measures give a finite labelled model. -/
instance isFiniteMeasure_classModel (p : unitInterval) (Q : Bool → Measure X)
    [∀ b, IsFiniteMeasure (Q b)] : IsFiniteMeasure (classModel p Q) := by
  apply (Measure.isFiniteMeasure_map_iff (f := Prod.fst) measurable_fst.aemeasurable).mp
  rw [map_fst_classModel]
  infer_instance

/-- Probability class measures give a probability labelled model. -/
instance isProbabilityMeasure_classModel (p : unitInterval) (Q : Bool → Measure X)
    [∀ b, IsProbabilityMeasure (Q b)] : IsProbabilityMeasure (classModel p Q) where
  measure_univ := by
    simp only [classModel_apply, Set.preimage_univ, measure_univ, mul_one,
      ← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]

/-- In `classModel p Q`, the mass of the features in `A` labelled `true` is `p` times
the mass of `A` under `Q true`, even when `A` is not measurable. -/
@[simp]
theorem classModel_prod_true (p : unitInterval) (Q : Bool → Measure X) (A : Set X) :
    classModel p Q (A ×ˢ ({true} : Set Bool)) = (unitInterval.toNNReal p : ℝ≥0∞) * Q true A := by
  have htrue : true ∈ ({true} : Set Bool) := Set.mem_singleton _
  have hfalse : false ∉ ({true} : Set Bool) := by simp
  rw [classModel_apply]
  simp only [Set.mk_preimage_prod_left htrue,
    Set.mk_preimage_prod_left_eq_empty hfalse, measure_empty, mul_zero, add_zero]

/-- In `classModel p Q`, the mass of the features in `A` labelled `false` is `1 - p` times
the mass of `A` under `Q false`, even when `A` is not measurable. -/
@[simp]
theorem classModel_prod_false (p : unitInterval) (Q : Bool → Measure X) (A : Set X) :
    classModel p Q (A ×ˢ ({false} : Set Bool)) =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) * Q false A := by
  have htrue : true ∉ ({false} : Set Bool) := by simp
  have hfalse : false ∈ ({false} : Set Bool) := Set.mem_singleton _
  rw [classModel_apply]
  simp only [Set.mk_preimage_prod_left hfalse,
    Set.mk_preimage_prod_left_eq_empty htrue, measure_empty, mul_zero, zero_add]

end TauCeti.Statistics.DiscriminantAnalysis
