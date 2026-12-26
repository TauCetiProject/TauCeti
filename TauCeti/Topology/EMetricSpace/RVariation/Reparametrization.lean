/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.RVariation.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotone reparametrisation of variation

The variation of a path composed with a nondecreasing map is its variation on the image
of that map. In particular, a continuous nondecreasing change of time preserves variation
on closed intervals, even if it has constant pieces; time may run in any densely ordered
conditionally complete linear order, such as `ℝ`. No regularity of the path is needed,
and the statements include the jump count and oscillation exponents `0` and `⊤`.

This is the reparametrisation property of Lyons–Caruana–Lévy,
*Differential Equations Driven by Rough Paths*, Lemma 1.6, pp. 4–5.
The image argument follows Mathlib's `eVariationOn.comp_eq_of_monotoneOn`, using a monotone
right inverse on the image rather than requiring the change of time to be strictly increasing.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

section Monotone

variable {α β E : Type*} [LinearOrder α] [LinearOrder β] [EDist E]

/-- A nondecreasing change of parameter cannot increase variation beyond that on a set
containing its image. This holds for every exponent, including `0` and `⊤`. -/
theorem rEVariationOn.comp_le_of_monotoneOn (r : ℝ≥0∞) (f : α → E) {s : Set α}
    {t : Set β} (φ : β → α) (hφ : MonotoneOn φ t) (hφs : MapsTo φ t s) :
    rEVariationOn r (f ∘ φ) t ≤ rEVariationOn r f s := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [rEVariationOn_zero, rEVariationOn_zero]
    exact iSup_le fun p ↦ le_iSup_of_le
      ⟨φ ∘ p.val, fun i j hij ↦ hφ (p.property.2 i) (p.property.2 j) (p.property.1 hij),
        fun i ↦ hφs (p.property.2 i)⟩ le_rfl
  rcases eq_or_ne r ⊤ with rfl | hr'
  · rw [rEVariationOn_top, rEVariationOn_top]
    exact iSup_le fun p ↦ le_iSup_of_le
      (⟨φ p.1, hφs p.1.property⟩, ⟨φ p.2, hφs p.2.property⟩) le_rfl
  rw [rEVariationOn_le_iff hr hr']
  intro n u hu hus
  exact rEVariationOn.sum_le hr hr' f n
    (fun i j hij ↦ hφ (hus i) (hus j) (hu hij)) (fun i ↦ hφs (hus i))

/-- The variation after a nondecreasing change of parameter equals the variation on its
image. Neither injectivity of the change of parameter nor continuity of the path is required. -/
theorem rEVariationOn.comp_eq_of_monotoneOn (r : ℝ≥0∞) (f : α → E) {t : Set β}
    (φ : β → α) (hφ : MonotoneOn φ t) :
    rEVariationOn r (f ∘ φ) t = rEVariationOn r f (φ '' t) := by
  classical
  refine le_antisymm (rEVariationOn.comp_le_of_monotoneOn r f φ hφ (mapsTo_image φ t)) ?_
  cases isEmpty_or_nonempty β
  · simp [Set.eq_empty_of_isEmpty]
  let ψ := φ.invFunOn t
  have hright : EqOn (φ ∘ ψ) id (φ '' t) := (surjOn_image φ t).rightInvOn_invFunOn
  have hmem : MapsTo ψ (φ '' t) t := (surjOn_image φ t).mapsTo_invFunOn
  have hmono : MonotoneOn ψ (φ '' t) :=
    Function.monotoneOn_of_rightInvOn_of_mapsTo hφ hright hmem
  have heq : EqOn (f ∘ φ ∘ ψ) f (φ '' t) := fun x hx ↦ congrArg f (hright hx)
  rw [← rEVariationOn.eq_of_eqOn heq]
  exact rEVariationOn.comp_le_of_monotoneOn r (f ∘ φ) ψ hmono hmem

end Monotone

section Interval

variable {α β E : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [ConditionallyCompleteLinearOrder β] [DenselyOrdered β] [TopologicalSpace β] [OrderTopology β]
  [EDist E]

/-- Continuous nondecreasing changes of time preserve variation between their endpoint
values. Constant pieces of the change of time are allowed. -/
theorem rEVariationOn.comp_Icc_eq_of_monotoneOn (r : ℝ≥0∞) (f : α → E) {a b : β}
    (hab : a ≤ b) {φ : β → α} (hφ : ContinuousOn φ (Icc a b))
    (hmono : MonotoneOn φ (Icc a b)) :
    rEVariationOn r (f ∘ φ) (Icc a b) = rEVariationOn r f (Icc (φ a) (φ b)) := by
  rw [rEVariationOn.comp_eq_of_monotoneOn r f φ hmono,
    hφ.image_Icc_of_monotoneOn hab hmono]

end Interval

end TauCeti
