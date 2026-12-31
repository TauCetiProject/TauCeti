/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Subarcs and multiplicity under arclength parametrization

The natural parametrization of a subarc agrees with that of the full curve after translating
by the length already traversed. This identifies the length intervals needed for additivity
of integrals along curves.

Cumulative arclength maps each fibre of a continuous rectifiable curve onto the corresponding
fibre of its natural parametrization. It can identify distinct parameters only at countably
many values of the curve. This lets the weighted area formula count preimages in the original
parameter interval, even if the curve pauses.
-/

public section

open Set

namespace BoundedVariationOn

variable {X : Type*} [MetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- The natural parametrization of a subarc starts at the cumulative length already
traversed when the subarc begins. -/
theorem eqOn_naturalParameterization_Icc {c d : ℝ}
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b))
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    EqOn (fun u ↦ naturalParameterization γ (Icc a b) a (variationOnFromTo γ (Icc a b) a c + u))
      (naturalParameterization γ (Icc c d) c) (Icc 0 (eVariationOn γ (Icc c d)).toReal) := by
  have hca := hsub (left_mem_Icc.2 hcd)
  have ha := left_mem_Icc.2 (hca.1.trans hca.2)
  refine (hbv.mono hsub).eqOn_naturalParameterization (hc.mono hsub) hcd fun t ht ↦ ?_
  have hst := hbv.locallyBoundedVariationOn.variationOnFromTo_eq_add_toReal_eVariationOn_Icc
    ha ((Icc_subset_Icc_right ht.2).trans hsub) ht.1
  simp only [Function.comp_apply, variationOnFromTo.eq_of_le γ (Icc c d) ht.1,
    inter_eq_right.2 (Icc_subset_Icc_right ht.2), ← hst]
  exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo ha (hsub ht)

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
  refine (hm.countable_setOf_eq_comp hfac).mono fun y hy ↦ ?_
  by_contra h
  have hinj : InjOn s (Icc a b ∩ γ ⁻¹' {y}) := by
    intro x hx z hz hxz
    rcases lt_trichotomy x z with hlt | heq | hgt
    · exact (h ⟨x, hx.1, z, hz.1, hlt, hxz, hx.2⟩).elim
    · exact heq
    · exact (h ⟨z, hz.1, x, hx.1, hgt, hxz.symm, hz.2⟩).elim
  have heq : Icc a b ∩ γ ⁻¹' {y} = Icc a b ∩ s ⁻¹' (p ⁻¹' {y}) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact and_congr_right fun ht ↦ by rw [← hfac ht, Function.comp_apply]
  apply hy
  rw [← hinj.encard_image, heq, image_inter_preimage, ← hbv.image_variationOnFromTo_Icc hc hab]

/-- Injectivity on the open interval passes to the interior of the length interval. -/
theorem injOn_naturalParameterization_Ioo
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Ioo a b)) :
    InjOn (naturalParameterization γ (Icc a b) a) (Ioo 0 (eVariationOn γ (Icc a b)).toReal) := by
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  have ha := left_mem_Icc.2 hab
  have hs := hbv.locallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc ha subset_rfl hc
  have hi := intermediate_value_Ioo hab hs
  rw [variationOnFromTo.self, variationOnFromTo.eq_toReal_eVariationOn_Icc] at hi
  refine InjOn.mono hi (InjOn.image_of_comp ?_)
  exact hinj.congr fun _ ht ↦
    (hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo ha
      (Ioo_subset_Icc_self ht)).symm

end BoundedVariationOn
