/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicPacking.Net
public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicComparison.NearVertex
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Nearly opposite comparison directions near a point

A finite angular cover at a fixed center provides comparison directions
with nearly opposite angles throughout a punctured neighborhood. The
positive neighborhood radius is the minimum of finitely many radii from
the hyperbolic cosine law.
-/

public noncomputable section

namespace TauCeti

/-- A maximal angular net supplies a direction almost opposite each sufficiently short
outgoing segment. -/
theorem HyperbolicAnglePackingBound.exists_pos_near_opposite
    {X : Type*} [MetricSpace X] {α : ℝ} {N : ℕ}
    (h : HyperbolicAnglePackingBound X α N)
    (hα : 0 < α) (hαpi : α < Real.pi / 2) (p : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : X, 0 < dist p y → dist p y < r →
      ∃ q : X, q ≠ y ∧ Real.pi - 2 * α <
        hyperbolicComparisonAngle (dist y p) (dist y q) (dist p q) := by
  classical
  obtain ⟨s, _, hp, hcover⟩ := h.exists_angle_net hα.le p
  have hqpos (q : s) : 0 < dist p q :=
    dist_pos.mpr (fun heq => hp (heq.symm ▸ q.property))
  have hlocal (q : s) := exists_pos_hyperbolicComparisonAngle_near_vertex (hqpos q) hα hαpi
  choose ε hε hεangle using hlocal
  let ρ : s → ℝ := fun q => min (ε q) (dist p q / 2)
  have hρ (q : s) : 0 < ρ q := lt_min (hε q) (half_pos (hqpos q))
  by_cases hs : s.Nonempty
  · let : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    let r := Finset.univ.inf' Finset.univ_nonempty ρ
    have hr : 0 < r := by simpa only [r, Finset.lt_inf'_iff] using (fun q _ => hρ q)
    refine ⟨r, hr, ?_⟩
    intro y hpy hyr
    obtain ⟨q, hqs, hangle⟩ := hcover y (dist_pos.mp hpy).symm
    let q' : s := ⟨q, hqs⟩
    have hle : r ≤ ρ q' := Finset.inf'_le _ (Finset.mem_univ q')
    have hye : dist p y < ε q' := hyr.trans_le (hle.trans (min_le_left _ _))
    have hyq : dist p y < dist p q / 2 := hyr.trans_le (hle.trans (min_le_right _ _))
    have hqy : q ≠ y := by
      intro heq
      subst q
      linarith
    refine ⟨q, hqy, ?_⟩
    have hlow : |dist p y - dist p q| ≤ dist y q := by
      simpa only [dist_comm y p, dist_comm q p] using abs_dist_sub_le y q p
    have hupp : dist y q ≤ dist p y + dist p q := by
      simpa only [dist_comm y p] using dist_triangle y p q
    simpa only [dist_comm y p] using
      hεangle q' (dist p y) (dist y q) hpy hye hlow hupp hangle
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hpy _
    obtain ⟨q, hq, _⟩ := hcover y (dist_pos.mp hpy).symm
    exact (hs ⟨q, hq⟩).elim

end TauCeti
