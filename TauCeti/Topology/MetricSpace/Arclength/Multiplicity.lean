/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Multiplicity under arclength parametrization

Cumulative arclength maps each fibre of a continuous rectifiable curve onto the corresponding
fibre of its natural parametrization. It can identify distinct parameters only at countably
many values of the curve. This lets the weighted area formula count preimages in the original
parameter interval, even if the curve pauses.
-/

public section

open Set

namespace BoundedVariationOn

variable {α X : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α]
  [EMetricSpace X] {γ : α → X} {a b : α}

/-- Passing to arclength changes the cardinality of at most countably many fibres. For a
nonempty parameter interval, any such change occurs at a value taken during a pause. -/
theorem countable_setOf_encard_ne_naturalParameterization
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) :
    Set.Countable {y | (Icc a b ∩ γ ⁻¹' {y}).encard ≠
      (Icc 0 (eVariationOn γ (Icc a b)).toReal ∩
        naturalParameterization γ (Icc a b) a ⁻¹' {y}).encard} := by
  rcases le_or_gt a b with hab | hba
  case inr =>
    refine (countable_singleton (naturalParameterization γ (Icc a b) a 0)).mono ?_
    intro y hy
    by_contra h
    have he : {0} ∩ naturalParameterization γ (Icc a b) a ⁻¹' {y} = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, notMem_empty, iff_false]
      rintro ⟨rfl, ht⟩
      exact h ht.symm
    rw [Icc_eq_empty_of_lt hba] at he
    exact hy (by simp [Icc_eq_empty_of_lt hba, he])
  let s := variationOnFromTo γ (Icc a b) a
  let p := naturalParameterization γ (Icc a b) a
  have ha := left_mem_Icc.2 hab
  have hm : MonotoneOn s (Icc a b) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn ha
  have hfac : EqOn (p ∘ s) γ (Icc a b) := fun _ ht ↦
    hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo ha ht
  refine (hm.countable_setOfPred_two_preimages.image p).mono fun y hy ↦ ?_
  by_contra h
  have hinj : InjOn s (Icc a b ∩ γ ⁻¹' {y}) := by
    intro x hx z hz hxz
    rcases lt_trichotomy x z with hlt | heq | hgt
    · exact (h ⟨s x, ⟨x, z, hx.1, hz.1, hlt, rfl, hxz.symm⟩, (hfac hx.1).trans hx.2⟩).elim
    · exact heq
    · exact (h ⟨s x, ⟨z, x, hz.1, hx.1, hgt, hxz.symm, rfl⟩, (hfac hx.1).trans hx.2⟩).elim
  have heq : Icc a b ∩ γ ⁻¹' {y} = Icc a b ∩ s ⁻¹' (p ⁻¹' {y}) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact and_congr_right fun ht ↦ by rw [← hfac ht, Function.comp_apply]
  apply hy
  rw [← hinj.encard_image, heq, image_inter_preimage, ← hbv.image_variationOnFromTo_Icc hc hab]

end BoundedVariationOn
