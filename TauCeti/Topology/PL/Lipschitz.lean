/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import TauCeti.Analysis.Convex.Lipschitz
public import TauCeti.Topology.PL.Map

/-!
# Lipschitz regularity of piecewise-affine maps

A map with a finite piecewise-affine decomposition is Lipschitz on a convex set.
The affine pieces can meet along faces where the map is not differentiable. The
finite-closed-cover estimate combines their operator norm bounds without requiring
any control on the number of pieces a segment crosses.

Consequently a locally PL map on a convex subset of any real seminormed space is locally
Lipschitz. On a compact convex set, Mathlib's compact local-to-global theorem gives one
Lipschitz constant for all pairs of points. This connects local polyhedral descriptions to
metric estimates without requiring finite-dimensional coordinates.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapters 1–2.
* J. Munkres, *Elementary Differential Topology*, Chapter II, Section 9.
* Formalization precursor: `TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact` in
  `TauCeti.Topology.PL.Compact` supplies the finite-dimensional compact decomposition.
  The compact Lipschitz estimate uses Sébastien Gouëzel's
  `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` in
  `Mathlib.Topology.Algebra.MetricSpace.Lipschitz`.
-/

public section

open Set Metric
open scoped NNReal

namespace TauCeti

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}

/-- A finite piecewise-affine decomposition on a convex set gives a global Lipschitz
bound. No finite-dimensionality or compactness assumption is needed. -/
theorem IsPiecewiseAffineOn.exists_lipschitzOnWith (hf : IsPiecewiseAffineOn f s)
    (hs : Convex ℝ s) : ∃ K, LipschitzOnWith K f s := by
  obtain ⟨n, C, A, hC, hcover, heq⟩ := isPiecewiseAffineOn_iff.mp hf
  refine ⟨∑ i, ‖(A i).contLinear‖₊,
    hs.lipschitzOnWith_of_finite_closed_cover C (fun i => (hC i).isClosed) hcover fun i => ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [heq i hx, heq i hy, dist_eq_norm, dist_eq_norm,
    ← vsub_eq_sub (A i x) (A i y), ← (A i).contLinear_apply_vsub, vsub_eq_sub]
  exact ((A i).contLinear.le_opNorm (x - y)).trans <|
    mul_le_mul_of_nonneg_right (by
      exact_mod_cast Finset.single_le_sum
        (f := fun j : Fin n => ‖(A j).contLinear‖₊) (fun _ _ => zero_le)
        (Finset.mem_univ i)) (norm_nonneg _)

/-- A locally PL map on a convex subset of a real seminormed space is locally Lipschitz.
No compactness or finite-dimensionality assumption is needed. -/
theorem IsPLOn.locallyLipschitzOn (hf : IsPLOn f s) (hconv : Convex ℝ s) :
    LocallyLipschitzOn s f := by
  intro x hx
  obtain ⟨V, hV, hpiece⟩ := isPLOn_iff.mp hf x hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV
  have hpiece' : IsPiecewiseAffineOn f (s ∩ ball x r) :=
    hpiece.mono fun y hy => hball ⟨hy.2, hy.1⟩
  obtain ⟨K, hK⟩ := hpiece'.exists_lipschitzOnWith (hconv.inter (convex_ball x r))
  exact ⟨K, s ∩ ball x r, inter_mem_nhdsWithin s (ball_mem_nhds x hr), hK⟩

/-- A locally PL map on a compact convex set admits one Lipschitz constant for all pairs
of points in that set. No finite-dimensionality assumption is needed. -/
theorem IsPLOn.exists_lipschitzOnWith_of_isCompact (hf : IsPLOn f s)
    (hcompact : IsCompact s) (hconv : Convex ℝ s) : ∃ K, LipschitzOnWith K f s :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact (hf.locallyLipschitzOn hconv)

end TauCeti
