/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Lipschitz
public import TauCeti.Topology.PL.Compact

/-!
# Lipschitz regularity of piecewise-affine maps

A map with a finite piecewise-affine decomposition is Lipschitz on a convex set.
The affine pieces can meet along faces where the map is not differentiable. The
finite-closed-cover estimate combines their operator norm bounds without requiring
any control on the number of pieces a segment crosses.

Consequently a locally PL map on a compact convex subset of any real seminormed space is
Lipschitz. Compactness supplies a uniform local bound, and convexity makes that bound
global. This connects local polyhedral descriptions to the metric estimates used in
comparing triangulations, without requiring finite-dimensional coordinates.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapters 1–2.
* J. Munkres, *Elementary Differential Topology*, Chapter II, Section 9.
-/

public section

open Set Filter Topology Metric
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

/-- A locally PL map on a compact convex subset of a real seminormed space is Lipschitz.
No finite-dimensionality assumption is needed: restrict the local affine pieces to
convex balls, take a finite subcover, and globalize their common Lipschitz bound. -/
theorem IsPLOn.exists_lipschitzOnWith_of_isCompact (hf : IsPLOn f s)
    (hcompact : IsCompact s) (hconv : Convex ℝ s) : ∃ K, LipschitzOnWith K f s := by
  classical
  have hlocal (x : s) : ∃ U : Set E, IsOpen U ∧ x.val ∈ U ∧
      ∃ K, LipschitzOnWith K f (s ∩ U) := by
    obtain ⟨V, hV, hpiece⟩ := isPLOn_iff.mp hf x.val x.property
    obtain ⟨U, hU, hUV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hpiece' : IsPiecewiseAffineOn f (s ∩ ball x.val r) :=
      hpiece.mono fun y hy => hUV ⟨hball hy.2, hy.1⟩
    obtain ⟨K, hK⟩ := hpiece'.exists_lipschitzOnWith (hconv.inter (convex_ball x.val r))
    exact ⟨ball x.val r, isOpen_ball, mem_ball_self hr, K, hK⟩
  choose U hU hmem K hK using hlocal
  obtain ⟨t, ht⟩ := hcompact.elim_nhdsWithin_subcover'
    (fun x hx => U ⟨x, hx⟩)
    (fun x hx => nhdsWithin_le_nhds ((hU ⟨x, hx⟩).mem_nhds (hmem ⟨x, hx⟩)))
  refine ⟨∑ c : t, K c.val, hconv.lipschitzOnWith_of_locally_dist_le ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
  have hKy : K y ≤ ∑ c : t, K c.val :=
    Finset.single_le_sum (f := fun c : t => K c.val) (fun _ _ => zero_le)
      (Finset.mem_univ (⟨y, hy⟩ : t))
  filter_upwards [nhdsWithin_le_nhds ((hU y).mem_nhds hxy),
    self_mem_nhdsWithin] with z hzU hzs
  exact ((hK y).weaken hKy).dist_le_mul z ⟨hzs, hzU⟩ x ⟨hx, hxy⟩

end TauCeti
