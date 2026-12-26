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

Before a cutoff time every nonconstant space-time step has value negative infinity.
Every path starting there is geodesic, even if its part after the cutoff is a parabola
in the Dirichlet metric.
-/

public section

namespace TauCeti

/-- The Dirichlet metric with all off-diagonal steps starting before time `a` forbidden. -/
noncomputable def cutoffDirichletMetric (a : ℝ) (p q : ℝ × ℝ) : EReal :=
  if a ≤ p.2 ∨ p = q then dirichletMetric p q else ⊥

/-- Evaluation of the cutoff metric, including the diagonal before the cutoff. -/
theorem cutoffDirichletMetric_apply (a : ℝ) (p q : ℝ × ℝ) :
    cutoffDirichletMetric a p q = if a ≤ p.2 ∨ p = q then dirichletMetric p q else ⊥ := by
  rfl

/-- Cutting off early steps preserves the reverse triangle inequality and the diagonal. -/
theorem isNegativeDirectedMetric_cutoffDirichletMetric (a : ℝ) :
    IsNegativeDirectedMetric (cutoffDirichletMetric a) where
  self p := by simp [cutoffDirichletMetric]
  ne_top p q := by
    unfold cutoffDirichletMetric
    split
    · exact isNegativeDirectedMetric_dirichletMetric.ne_top p q
    · exact bot_ne_top
  triangle p q r := by
    by_cases hpq : p = q
    · subst q
      simp [cutoffDirichletMetric]
    by_cases hp : a ≤ p.2
    · simp only [cutoffDirichletMetric, hp, true_or, ite_true]
      split
      · exact isNegativeDirectedMetric_dirichletMetric.triangle p q r
      · simp
    · simp [cutoffDirichletMetric, hp, hpq]

/-- A path starting before the cutoff attains the endpoint value of negative infinity. -/
theorem isDirectedGeodesic_cutoffDirichletMetric_of_lt (γ : ℝ → ℝ) {a s t : ℝ}
    (hs : s < a) (hst : s < t) : IsDirectedGeodesic (cutoffDirichletMetric a) γ s t := by
  rw [isDirectedGeodesic_iff]
  refine le_antisymm (directedPathLength_le _ _ hst) ?_
  simp [cutoffDirichletMetric, hs.not_ge, hst.ne]

/-- From the cutoff onwards every partition has the original Dirichlet sum. -/
theorem directedPathLength_cutoffDirichletMetric (γ : ℝ → ℝ) {a s : ℝ} (hs : a ≤ s)
    (t : ℝ) : directedPathLength (cutoffDirichletMetric a) γ s t =
      directedPathLength dirichletMetric γ s t := by
  simp only [directedPathLength_def]
  refine iInf_congr fun n => iInf_congr fun τ => iInf_congr fun hτ =>
    iInf_congr fun h₀ => iInf_congr fun _ => Finset.sum_congr rfl fun i _ => ?_
  have hi : a ≤ τ i.castSucc := by
    rw [← h₀] at hs
    exact hs.trans (hτ.monotone (Fin.zero_le _))
  rw [cutoffDirichletMetric_apply, ite_eq_left (Or.inl hi)]

/-- The parabola is geodesic across the cutoff at zero but loses this property on the
right half of the interval. Thus restriction can fail for a negative directed metric. -/
theorem cutoffDirichletMetric_parabola_counterexample :
    IsDirectedGeodesic (cutoffDirichletMetric 0) (fun r => r ^ 2) (-1) 1 ∧
      ¬ IsDirectedGeodesic (cutoffDirichletMetric 0) (fun r => r ^ 2) 0 1 := by
  refine ⟨isDirectedGeodesic_cutoffDirichletMetric_of_lt _ (by norm_num) (by norm_num), ?_⟩
  rw [isDirectedGeodesic_iff, directedPathLength_cutoffDirichletMetric _ le_rfl,
    cutoffDirichletMetric, ite_eq_left (Or.inl le_rfl), ← isDirectedGeodesic_iff,
    isDirectedGeodesic_dirichletMetric_iff zero_lt_one]
  intro h
  have := h (1 / 2) (by norm_num [Set.mem_Icc])
  norm_num at this

end TauCeti
