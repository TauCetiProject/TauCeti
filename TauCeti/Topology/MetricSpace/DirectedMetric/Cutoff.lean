/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Failure of geodesic restriction at negative infinity

A time cutoff gives every off-diagonal step starting before the cutoff value negative
infinity. Every path on a nondegenerate forward interval starting there is geodesic.
For the Dirichlet metric cut off at zero, the parabola loses this property on restriction
to the right half of the interval. Thus geodesic restriction can fail at negative infinity.
-/

public section

namespace TauCeti

variable {X : Type*} {e : X × ℝ → X × ℝ → EReal}

/-- Forbid off-diagonal steps starting before time `a`, retaining all other costs. -/
noncomputable def timeCutoff (a : ℝ) (e : X × ℝ → X × ℝ → EReal) (p q : X × ℝ) : EReal := by
  classical
  exact if a ≤ p.2 ∨ p = q then e p q else ⊥

/-- The cutoff preserves diagonal values. -/
@[simp] theorem timeCutoff_self (a : ℝ) (e : X × ℝ → X × ℝ → EReal) (p : X × ℝ) :
    timeCutoff a e p p = e p p := by
  simp [timeCutoff]

/-- Steps starting at or after the cutoff retain their cost. -/
@[simp] theorem timeCutoff_of_le {a : ℝ} {p q : X × ℝ} (h : a ≤ p.2) :
    timeCutoff a e p q = e p q := by
  simp [timeCutoff, h]

/-- Off-diagonal steps starting before the cutoff have value negative infinity. -/
@[simp] theorem timeCutoff_of_lt {a : ℝ} {p q : X × ℝ} (h : p.2 < a) (hne : p ≠ q) :
    timeCutoff a e p q = ⊥ := by
  simp [timeCutoff, h.not_ge, hne]

/-- The cutoff can only decrease the cost of a step. -/
theorem timeCutoff_le (a : ℝ) (e : X × ℝ → X × ℝ → EReal) (p q : X × ℝ) :
    timeCutoff a e p q ≤ e p q := by
  unfold timeCutoff
  split <;> simp

/-- Cutting off early steps preserves negative directed metrics. -/
theorem IsNegativeDirectedMetric.timeCutoff (he : IsNegativeDirectedMetric e) (a : ℝ) :
    IsNegativeDirectedMetric (TauCeti.timeCutoff a e) where
  self p := by rw [timeCutoff_self, he.self]
  ne_top p q := ne_top_of_le_ne_top (he.ne_top p q) (timeCutoff_le a e p q)
  triangle p q r := by
    by_cases hpq : p = q
    · subst q
      rw [timeCutoff_self, he.self, zero_add]
    rcases lt_or_ge p.2 a with hp | hp
    · simp [timeCutoff_of_lt hp hpq]
    rw [timeCutoff_of_le hp, timeCutoff_of_le hp]
    exact (add_le_add le_rfl (timeCutoff_le a e q r)).trans (he.triangle p q r)

/-- Every path on a forward interval starting before the cutoff is a geodesic. -/
theorem isDirectedGeodesic_timeCutoff_of_lt (γ : ℝ → X) {a s t : ℝ}
    (hs : s < a) (hst : s < t) : IsDirectedGeodesic (timeCutoff a e) γ s t := by
  rw [isDirectedGeodesic_iff]
  refine le_antisymm (directedPathLength_le _ _ hst) ?_
  rw [timeCutoff_of_lt hs (by simp [hst.ne])]
  exact bot_le

/-- Paths starting at or after the cutoff retain their original length. -/
theorem directedPathLength_timeCutoff (γ : ℝ → X) {a s : ℝ} (hs : a ≤ s)
    (t : ℝ) : directedPathLength (timeCutoff a e) γ s t = directedPathLength e γ s t := by
  simp only [directedPathLength_def]
  refine iInf_congr fun n => iInf_congr fun τ => iInf_congr fun hτ =>
    iInf_congr fun h₀ => iInf_congr fun _ => Finset.sum_congr rfl fun i _ => ?_
  have hi : a ≤ τ i.castSucc := by
    rw [← h₀] at hs
    exact hs.trans (hτ.monotone (Fin.zero_le _))
  exact timeCutoff_of_le hi

/-- For a path starting at or after the cutoff, being geodesic is unchanged. -/
theorem isDirectedGeodesic_timeCutoff_iff (γ : ℝ → X) {a s : ℝ} (hs : a ≤ s) (t : ℝ) :
    IsDirectedGeodesic (timeCutoff a e) γ s t ↔ IsDirectedGeodesic e γ s t := by
  rw [isDirectedGeodesic_iff, directedPathLength_timeCutoff γ hs, timeCutoff_of_le hs,
    isDirectedGeodesic_iff]

/-- The parabola is geodesic across the cutoff at zero but loses this property on the
right half of the interval. Thus restriction can fail for a negative directed metric. -/
theorem isDirectedGeodesic_timeCutoff_dirichletMetric_sq_and_not_isDirectedGeodesic :
    IsDirectedGeodesic (timeCutoff 0 dirichletMetric) (fun r => r ^ 2) (-1) 1 ∧
      ¬ IsDirectedGeodesic (timeCutoff 0 dirichletMetric) (fun r => r ^ 2) 0 1 := by
  refine ⟨isDirectedGeodesic_timeCutoff_of_lt _ (by norm_num) (by norm_num), ?_⟩
  rw [isDirectedGeodesic_timeCutoff_iff _ le_rfl,
    isDirectedGeodesic_dirichletMetric_iff zero_lt_one]
  intro h
  have := h (1 / 2) (by norm_num [Set.mem_Icc])
  norm_num at this

end TauCeti
