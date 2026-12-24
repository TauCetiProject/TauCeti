/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Marked.Basic
import Mathlib.Tactic.Linarith

/-!
# Isometric embeddings between marked compact Gromov–Hausdorff limits

Eventually mark-preserving isometric embeddings pass to a mark-preserving isometric
embedding of their compact marked limits. If, for each `ε > 0`, the images eventually
approximate the open ball of radius `r + ε` within `ε`, the limiting embedding covers
the closed ball of radius `r`. This passes inclusions of finite-stage balls to transition
maps between compact marked limits.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Set Filter Metric
open scoped ENNReal Topology

namespace TauCeti

variable {A B : Type*} [PseudoMetricSpace A] [MetricSpace B]

variable {ι : Type*} {X Y : ι → Type*}
  [∀ i, PseudoMetricSpace (X i)] [∀ i, PseudoMetricSpace (Y i)]

private def transferRelation {i : ι} (f : X i → Y i) (R : Set (X i × A))
    (S : Set (Y i × B)) (ε : ℝ) : Set (A × B) :=
  {p | ∃ x y, (x, p.1) ∈ R ∧ (y, p.2) ∈ S ∧ dist (f x) y ≤ ε}

private theorem distortion_transferRelation_lt {i : ι} {f : X i → Y i} (hf : Isometry f)
    {R : Set (X i × A)} {S : Set (Y i × B)} {ε : ℝ} (hε : 0 < ε)
    (hR : distortion R < ENNReal.ofReal ε) (hS : distortion S < ENNReal.ofReal ε) :
    distortion (transferRelation f R S ε) < ENNReal.ofReal (5 * ε) := by
  calc
    distortion (transferRelation f R S ε) ≤ ENNReal.ofReal (4 * ε) := by
      apply distortion_le_iff.mpr
      rintro p ⟨x, y, hx, hy, hxy⟩ q ⟨x', y', hx', hy', hxy'⟩
      have h₁ := abs_lt.mp (abs_dist_sub_dist_lt_of_distortion_lt hx hx' hR)
      have h₂ := abs_lt.mp (abs_dist_sub_dist_lt_of_distortion_lt hy hy' hS)
      have h₃ := dist_dist_dist_le (f x) (f x') y y'
      rw [Real.dist_eq, hf.dist_eq] at h₃
      obtain ⟨hlo, hhi⟩ := abs_le.mp h₃
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr
        ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩)
    _ < ENNReal.ofReal (5 * ε) := ENNReal.ofReal_lt_ofReal_iff'.mpr
      ⟨by linarith, by positivity⟩

/-- Isometric embeddings preserving the marks pass to an embedding of the compact limits.
If, for each positive error `ε`, the source embeddings eventually come within `ε` of all
points at distance less than `r + ε` from the target mark, the limit covers the closed
ball of radius `r`. -/
theorem MarkedGHConverges.exists_isometry_closedBall_subset_range [CompactSpace A] [CompactSpace B]
    {l : Filter ι} [l.NeBot] {a : A} {b : B} {x : ∀ i, X i} {y : ∀ i, Y i}
    (hX : MarkedGHConverges x l a) (hY : MarkedGHConverges y l b)
    (f : ∀ i, X i → Y i) (hf : ∀ᶠ i in l, Isometry (f i))
    (hbase : ∀ᶠ i in l, f i (x i) = y i) {r : ℝ}
    (hball : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ ball (y i) (r + ε),
      ∃ w, dist (f i w) z ≤ ε) :
    ∃ e : A → B, Isometry e ∧ e a = b ∧ closedBall b r ⊆ range e := by
  apply exists_isometry_of_forall_marked_distortion_lt
  intro δ hδ
  let ε := δ / 5
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hev := ((markedGHConverges_def _ _ _).mp hX ε hε).and
    (((markedGHConverges_def _ _ _).mp hY ε hε).and (hf.and (hbase.and (hball ε hε))))
  obtain ⟨i, ⟨R, hR, hRa, hRD⟩, ⟨S, hS, hSb, hSD⟩, hfi, hbfi, hbi⟩ := hev.exists
  refine ⟨transferRelation (f i) R S ε, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨w, hw⟩ := (isCorrespondence_iff.mp hR).2 v
    obtain ⟨z, hz⟩ := (isCorrespondence_iff.mp hS).1 (f i w)
    exact ⟨z, w, f i w, hw, hz, by simpa using hε.le⟩
  · exact ⟨x i, y i, hRa, hSb, by simpa [hbfi] using hε.le⟩
  · -- The transfer multiplies the input error by at most five.
    have hscale : 5 * ε = δ := by dsimp [ε]; ring
    simpa only [hscale] using distortion_transferRelation_lt hfi hε hRD hSD
  · intro z hz
    obtain ⟨v, hv⟩ := (isCorrespondence_iff.mp hS).2 z
    have hdist := abs_dist_sub_dist_lt_of_distortion_lt hv hSb hSD
    have hvball : v ∈ ball (y i) (r + ε) := by
      rw [mem_closedBall] at hz
      rw [mem_ball]
      linarith [(abs_lt.mp hdist).2]
    obtain ⟨w, hw⟩ := hbi v hvball
    obtain ⟨u, hu⟩ := (isCorrespondence_iff.mp hR).1 w
    exact ⟨u, w, v, hu, hv, hw⟩

end TauCeti
