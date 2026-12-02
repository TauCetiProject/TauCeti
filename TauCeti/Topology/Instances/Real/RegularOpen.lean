/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Regular open subsets of the line

An open set `W ⊆ ℝ` is a disjoint union of open intervals, its connected components. Two of these
intervals may share an endpoint, as for `ℝ \ {0}`. This cannot happen when `W` is regular open,
`interior (closure W) = W`: a regular open set containing punctured intervals on both sides of a
point contains the point.

## Main results

* `TauCeti.Real.mem_of_Ioo_subset`: a regular open subset of `ℝ` containing `(a, b)` and `(b, c)`
  contains `b`.
* `TauCeti.Real.disjoint_closure_connectedComponentIn`: distinct connected components of a regular
  open subset of `ℝ` have disjoint closures.
-/

public section

open Set

namespace TauCeti.Real

/-- A regular open subset of `ℝ` containing punctured intervals on both sides of `b` contains
`b`. -/
theorem mem_of_Ioo_subset {W : Set ℝ} (hW : interior (closure W) = W) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (ha : Ioo a b ⊆ W) (hc : Ioo b c ⊆ W) : b ∈ W := by
  rw [← hW]
  refine interior_maximal (fun w hw => ?_) isOpen_Ioo ⟨hab, hbc⟩
  rcases lt_trichotomy w b with hwb | rfl | hwb
  · exact subset_closure (ha ⟨hw.1, hwb⟩)
  · exact closure_mono hc (by rw [closure_Ioo hbc.ne]; exact left_mem_Icc.2 hbc.le)
  · exact subset_closure (hc ⟨hwb, hw.2⟩)

/-- **Components of a regular open subset of the line.** Distinct connected components of a
regular open set `W ⊆ ℝ` (`interior (closure W) = W`) have disjoint closures: the intervals making
up `W` do not share endpoints. -/
theorem disjoint_closure_connectedComponentIn {W : Set ℝ} (hW : interior (closure W) = W)
    {x y : ℝ} (hxy : connectedComponentIn W x ≠ connectedComponentIn W y) :
    Disjoint (closure (connectedComponentIn W x)) (closure (connectedComponentIn W y)) := by
  have hWo : IsOpen W := hW ▸ isOpen_interior
  set C₁ := connectedComponentIn W x
  set C₂ := connectedComponentIn W y
  have hdisj : Disjoint C₁ C₂ := disjoint_left.2 fun z h₁ h₂ =>
    hxy ((connectedComponentIn_eq h₁).trans (connectedComponentIn_eq h₂).symm)
  have hc₁ : Convex ℝ C₁ := isPreconnected_connectedComponentIn.ordConnected.convex
  have hc₂ : Convex ℝ C₂ := isPreconnected_connectedComponentIn.ordConnected.convex
  refine disjoint_left.2 fun b hb₁ hb₂ => ?_
  have hbW : b ∉ W := by
    intro hbW
    have hopen : IsOpen (connectedComponentIn W b) := hWo.connectedComponentIn
    obtain ⟨z₁, hz₁, hz₁'⟩ := mem_closure_iff.1 hb₁ _ hopen (mem_connectedComponentIn hbW)
    obtain ⟨z₂, hz₂, hz₂'⟩ := mem_closure_iff.1 hb₂ _ hopen (mem_connectedComponentIn hbW)
    exact hxy ((connectedComponentIn_eq hz₁').trans ((connectedComponentIn_eq hz₁).symm.trans
      ((connectedComponentIn_eq hz₂).trans (connectedComponentIn_eq hz₂').symm)))
  obtain ⟨p₁, hp₁⟩ := closure_nonempty_iff.1 ⟨b, hb₁⟩
  obtain ⟨p₂, hp₂⟩ := closure_nonempty_iff.1 ⟨b, hb₂⟩
  have hne : ∀ p ∈ W, p ≠ b := fun p hp h => hbW (h ▸ hp)
  have hW₁ : C₁ ⊆ W := connectedComponentIn_subset _ _
  have hW₂ : C₂ ⊆ W := connectedComponentIn_subset _ _
  rcases (hne p₁ (hW₁ hp₁)).lt_or_gt with h₁ | h₁ <;>
    rcases (hne p₂ (hW₂ hp₂)).lt_or_gt with h₂ | h₂
  · -- both components lie to the left of `b`, so they overlap near `b`
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 (max_lt h₁ h₂)
    exact disjoint_left.1 hdisj
      (hc₁.Ioo_subset_of_mem_closure (subset_closure hp₁) hb₁
        ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩)
      (hc₂.Ioo_subset_of_mem_closure (subset_closure hp₂) hb₂
        ⟨(le_max_right _ _).trans_lt hz.1, hz.2⟩)
  · exact hbW (mem_of_Ioo_subset hW h₁ h₂
      ((hc₁.Ioo_subset_of_mem_closure (subset_closure hp₁) hb₁).trans hW₁)
      ((hc₂.Ioo_subset_of_mem_closure hb₂ (subset_closure hp₂)).trans hW₂))
  · exact hbW (mem_of_Ioo_subset hW h₂ h₁
      ((hc₂.Ioo_subset_of_mem_closure (subset_closure hp₂) hb₂).trans hW₂)
      ((hc₁.Ioo_subset_of_mem_closure hb₁ (subset_closure hp₁)).trans hW₁))
  · -- both components lie to the right of `b`, so they overlap near `b`
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 (lt_min h₁ h₂)
    exact disjoint_left.1 hdisj
      (hc₁.Ioo_subset_of_mem_closure hb₁ (subset_closure hp₁)
        ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩)
      (hc₂.Ioo_subset_of_mem_closure hb₂ (subset_closure hp₂)
        ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩)

end TauCeti.Real
