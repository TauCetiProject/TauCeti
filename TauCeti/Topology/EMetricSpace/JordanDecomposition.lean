/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Order.Monotone.Extension

/-!
# Continuous Jordan decomposition of locally bounded-variation paths

A continuous real-valued function of locally bounded variation is a difference of two
continuous nondecreasing functions. On the whole real line this uses variation on every compact
interval, not finite variation on a half-line or on the whole line. This decomposition allows
continuous finite-variation paths to be treated through continuous increasing integrators.

The construction is Mathlib's signed-variation decomposition
`LocallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'`, due to Sébastien Gouëzel,
with continuity supplied by the local continuity theorem for cumulative variation. The two
increasing parts have combined increments equal to the variation of the original path.

A function of finite variation on a set, continuous or not, agrees on that set with a difference of
two functions which are nondecreasing on the whole order
(`BoundedVariationOn.exists_monotone_eqOn_sub`).
-/

public section

open Set

/-- A real function of bounded variation on a set `s` agrees on `s` with the difference of two
functions which are nondecreasing everywhere, not only on `s`. -/
theorem BoundedVariationOn.exists_monotone_eqOn_sub {α : Type*} [LinearOrder α] {f : α → ℝ}
    {s : Set α} (hf : BoundedVariationOn f s) :
    ∃ p q : α → ℝ, Monotone p ∧ Monotone q ∧ EqOn f (p - q) s := by
  obtain ⟨p, q, hp, hq, hpq, hvar⟩ :=
    hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  set V := (eVariationOn f s).toReal
  -- the increments of both parts on `s` are at most `V`, so both parts are bounded on `s`
  have hle {x y : α} (hxy : x ≤ y) : variationOnFromTo f s x y ≤ V := by
    rw [variationOnFromTo.eq_of_le _ _ hxy]
    exact ENNReal.toReal_mono hf (eVariationOn.mono f inter_subset_left)
  have hext {r : α → ℝ} (hr : MonotoneOn r s)
      (hrV : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → r y - r x ≤ V) :
      ∃ r' : α → ℝ, Monotone r' ∧ EqOn r r' s := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact ⟨0, monotone_const, eqOn_empty _ _⟩
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    refine hr.exists_monotone_extension ⟨r c - V, ?_⟩ ⟨r c + V, ?_⟩
    all_goals
      rintro _ ⟨x, hx, rfl⟩
      rcases le_total x c with h | h
      · linarith [hrV x hx c hc h, hr hx hc h]
      · linarith [hrV c hc x hx h, hr hc hx h]
  obtain ⟨p', hp', hpp'⟩ := hext hp fun x hx y hy hxy ↦ by
    linarith [hvar x hx y hy, hle hxy, hq hx hy hxy]
  obtain ⟨q', hq', hqq'⟩ := hext hq fun x hx y hy hxy ↦ by
    linarith [hvar x hx y hy, hle hxy, hp hx hy hxy]
  exact ⟨p', q', hp', hq', fun x hx ↦ by
    simp only [hpq, Pi.sub_apply, hpp' hx, hqq' hx]⟩

/-- A continuous locally bounded-variation real function has a continuous monotone decomposition
on its domain. The sum of the increments of the two parts is exactly the signed variation. -/
theorem LocallyBoundedVariationOn.exists_continuousOn_monotoneOn_sub_monotoneOn
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {f : α → ℝ} {s : Set α} (hf : LocallyBoundedVariationOn f s) (hc : ContinuousOn f s) :
    ∃ p q : α → ℝ, ContinuousOn p s ∧ ContinuousOn q s ∧
      MonotoneOn p s ∧ MonotoneOn q s ∧ f = p - q ∧
      ∀ x ∈ s, ∀ y ∈ s, (p y - p x) + (q y - q x) = variationOnFromTo f s x y := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨f, 0, continuousOn_empty _, continuousOn_empty _,
      subsingleton_empty.monotoneOn _, subsingleton_empty.monotoneOn _,
      (sub_zero f).symm, by simp⟩
  obtain ⟨p, q, hp, hq, heq, hvar⟩ := hf.exists_monotoneOn_sub_monotoneOn'
  have hv : ContinuousOn (variationOnFromTo f s a) s :=
    fun x hx ↦ (hf.continuousWithinAt_variationOnFromTo_iff ha hx).mpr (hc x hx)
  have hpc : ContinuousOn p s := by
    -- On s, p y = (variationOnFromTo f s a y + f y + p a + q a) / 2.
    apply ((((hv.add hc).add (continuousOn_const (c := p a))).add
        (continuousOn_const (c := q a))).div_const 2).congr
    intro y hy
    have hvy := hvar a ha y hy
    have hfy : f y = p y - q y := congrFun heq y
    simp only [Pi.add_apply]
    linarith
  refine ⟨p, q, hpc, ?_, hp, hq, heq, hvar⟩
  apply (hpc.sub hc).congr
  intro y _
  have hfy : f y = p y - q y := congrFun heq y
  simp only [Pi.sub_apply]
  linarith

namespace TauCeti

/-- On a subset of an ordered topological domain, continuous locally bounded-variation real
functions are exactly differences of continuous nondecreasing functions on that subset.
In particular, on all of `ℝ` local bounded variation is the two-sided condition on every
compact interval. -/
theorem continuousOn_and_locallyBoundedVariationOn_iff
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {f : α → ℝ} {s : Set α} :
    (ContinuousOn f s ∧ LocallyBoundedVariationOn f s) ↔
      ∃ p q : α → ℝ, ContinuousOn p s ∧ ContinuousOn q s ∧
        MonotoneOn p s ∧ MonotoneOn q s ∧ EqOn f (p - q) s := by
  constructor
  · rintro ⟨hc, hf⟩
    obtain ⟨p, q, hp, hq, hpm, hqm, heq, _⟩ :=
      hf.exists_continuousOn_monotoneOn_sub_monotoneOn hc
    exact ⟨p, q, hp, hq, hpm, hqm, fun y _ ↦ congrFun heq y⟩
  · rintro ⟨p, q, hp, hq, hpm, hqm, heq⟩
    refine ⟨(hp.sub hq).congr heq, ?_⟩
    exact (hpm.locallyBoundedVariationOn.sub hqm.locallyBoundedVariationOn).congr heq.symm

end TauCeti
