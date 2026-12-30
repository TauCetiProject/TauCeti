/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticDimension.CoarseEmbedding
public import TauCeti.Topology.MetricSpace.RealTree.Basic
public import TauCeti.Combinatorics.SimpleGraph.FourPoint

/-!
# Asymptotic dimension of trees

A tree with its graph distance has asymptotic dimension at most one, with equality when
unbounded. Neither local finiteness nor a bound on vertex degrees is required.

For the upper bound it suffices that the space satisfies the four-point condition. Pull back
the two colours of the real line by distance to a root. Along a monochromatic chain all radii
stay within a bounded interval. The four-point condition propagates a lower bound on the
Gromov product of consecutive vertices to the endpoints, bounding their distance.

For the lower bound, any preconnected graph with uniformly bounded edge lengths gives
chains between all pairs of points at a single scale.

## References

* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017),
  Exercises 14, 17 and 18.
-/

public section

open Metric Set Relation
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

namespace TauCeti.FourPointCondition

/-- In a space satisfying the four-point condition, the preimage under distance to a fixed
point of a set of dimension zero at scale `r` also has dimension zero at scale `r`. -/
theorem hasDimZeroAtScale_preimage_dist (h : FourPointCondition X) (o : X)
    {s : Set ℝ} {r : ℝ≥0} (hs : HasDimZeroAtScale s r) :
    HasDimZeroAtScale (dist o ⁻¹' s) r := by
  obtain ⟨D, hD⟩ := hasDimZeroAtScale_iff_reflTransGen.1 hs
  refine hasDimZeroAtScale_iff_reflTransGen.2 ⟨3 * D + r, fun x hx y hy hxy ↦ ?_⟩
  -- Project every initial part of the chain to the real line.
  have radial (b : X) (hb : b ∈ dist o ⁻¹' s)
      (p : ReflTransGen (fun a b ↦ a ∈ dist o ⁻¹' s ∧ b ∈ dist o ⁻¹' s ∧ dist a b ≤ r) x b) :
      |dist o x - dist o b| ≤ D := by
    rw [← Real.dist_eq]
    exact hD _ hx _ hb (ReflTransGen.lift (dist o)
      (fun a b hab ↦ ⟨hab.1, hab.2.1, (dist_dist_dist_le_right o a b).trans hab.2.2⟩) _ _ p)
  have hrad := (abs_le.mp (radial y hy hxy)).1
  suffices dist o x - D - r / 2 ≤ gromovProduct o x y by
    rw [gromovProduct_eq] at this
    push_cast
    linarith
  clear hy hrad
  induction hxy with
  | refl =>
    rw [gromovProduct_self]
    linarith [D.coe_nonneg, r.coe_nonneg]
  | @tail b c p hbc ih =>
    refine le_trans (le_min ?_ ?_) (fourPointCondition_iff_gromovProduct.1 h o b x c)
    · rwa [gromovProduct_comm]
    · rw [gromovProduct_eq]
      linarith [hbc.2.2, (abs_le.mp (radial b hbc.1 p)).2,
        (abs_le.mp (radial c hbc.2.1 (p.tail hbc))).2]

/-- Every pseudometric space satisfying the four-point condition has asymptotic dimension
at most one. -/
theorem asdimLE_one (h : FourPointCondition X) : AsdimLE X 1 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact asdim_le_iff.1 (by simp)
  obtain ⟨o⟩ := hX
  have hℝ : AsdimLE ℝ 1 := asdim_le_iff.1 (by simp [asdim_real])
  refine asdimLE_iff.2 fun r ↦ ?_
  obtain ⟨s, hcov, hs⟩ := asdimLE_iff.1 hℝ r
  exact ⟨fun i ↦ dist o ⁻¹' s i, by rw [← preimage_iUnion, hcov, preimage_univ],
    fun i ↦ h.hasDimZeroAtScale_preimage_dist o (hs i)⟩

end TauCeti.FourPointCondition

namespace SimpleGraph

variable {G : SimpleGraph X}

/-- An unbounded space admitting a preconnected graph with uniformly bounded edge lengths
has asymptotic dimension at least one. -/
theorem Preconnected.one_le_asdim (hG : G.Preconnected) {r : ℝ≥0}
    (hadj : ∀ ⦃x y⦄, G.Adj x y → Dist.dist x y ≤ r) (hu : ¬ BoundedSpace X) :
    1 ≤ asdim X := by
  refine Order.one_le_iff_ne_zero.2 fun h ↦ hu ?_
  obtain ⟨D, hD⟩ := hasDimZeroAtScale_iff_reflTransGen.1
    (asdimLE_zero_iff.1 (asdim_eq_zero_iff.1 h) r)
  refine Metric.boundedSpace_iff.2 ⟨D, fun x y ↦ hD x (mem_univ _) y (mem_univ _) ?_⟩
  exact ReflTransGen.mono (fun _ _ h ↦ ⟨mem_univ _, mem_univ _, hadj h⟩) _ _
    ((reachable_iff_reflTransGen x y).1 (hG x y))

/-- A tree with its graph distance has asymptotic dimension at most one. -/
theorem IsTree.asdimLE_one (hG : G.IsTree) (hdist : ∀ x y, Dist.dist x y = G.dist x y) :
    AsdimLE X 1 := by
  apply TauCeti.FourPointCondition.asdimLE_one
  constructor
  intro x y z w
  simp only [hdist]
  exact_mod_cast hG.dist_add_dist_le_max x y z w

/-- An unbounded tree with its graph distance has asymptotic dimension one. -/
theorem IsTree.asdim_eq_one (hG : G.IsTree) (hdist : ∀ x y, Dist.dist x y = G.dist x y)
    (hu : ¬ BoundedSpace X) : asdim X = 1 := by
  refine le_antisymm (by simpa using (hG.asdimLE_one hdist).asdim_le)
    (hG.connected.preconnected.one_le_asdim (r := 1) ?_ hu)
  intro x y hxy
  simp [hdist, dist_eq_one_iff_adj.2 hxy]

end SimpleGraph
