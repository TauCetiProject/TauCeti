/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Marked.ClosedBall
public import TauCeti.Topology.MetricSpace.Length.Dyadic
import Mathlib.Tactic.Linarith

/-!
# Proper marked Gromov–Hausdorff limits

Marked convergence of closed balls at a cofinal sequence of radii transfers approximate
midpoints from the ambient length spaces and makes the proper limit geodesic. The closed
balls need not carry the length-space structure themselves.

Uniform finite covers at cofinal radii in complete length spaces give one subsequence
converging at every nonnegative closed-ball radius to a proper geodesic space, by restricting
from cofinal radii using `MarkedGHConverges.closedBall_of_le`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set Metric GromovHausdorff
open scoped ENNReal Topology

namespace TauCeti

private theorem exists_approximate_midpoint_of_markedGHConverges_closedBall
    {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, IsLengthSpace (X i)]
    {Y : Type*} [PseudoMetricSpace Y] {l : Filter ι} [l.NeBot] {x : ∀ i, X i} {y a b : Y}
    {R : ℝ} (hR : 0 ≤ R) (hroom : dist a y + dist a b / 2 + 2 ≤ R)
    (hb : b ∈ closedBall y R)
    (h : MarkedGHConverges (fun i ↦ ⟨x i, mem_closedBall_self hR⟩ :
      ∀ i, closedBall (x i) R) l (⟨y, mem_closedBall_self hR⟩ : closedBall y R))
    {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ closedBall y R,
      dist a z < dist a b / 2 + ε ∧ dist z b < dist a b / 2 + ε := by
  let δ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ₁ : δ ≤ 1 / 2 := min_le_right _ _
  have ha : a ∈ closedBall y R := mem_closedBall.mpr (by linarith [dist_nonneg (x := a) (y := b)])
  let a' : closedBall y R := ⟨a, ha⟩
  let b' : closedBall y R := ⟨b, hb⟩
  obtain ⟨i, C, hC, hmark, hD⟩ := ((markedGHConverges_def _ _ _).mp h δ hδ).exists
  obtain ⟨u, hu⟩ := (isCorrespondence_iff.mp hC).2 a'
  obtain ⟨v, hv⟩ := (isCorrespondence_iff.mp hC).2 b'
  have huv := abs_lt.mp (abs_dist_sub_dist_lt_of_distortion_lt hu hv hD)
  have hu₁ := (abs_lt.mp (abs_dist_sub_dist_lt_of_distortion_lt hu hmark hD)).2
  simp only [Subtype.dist_eq, a', b'] at hu₁ huv
  obtain ⟨w, hw, hwv⟩ := IsLengthSpace.exists_mem_closedBall_dist_lt
    (x := (u : X i)) (y := (v : X i)) (r := dist (u : X i) (v : X i) / 2)
    (ε := dist (u : X i) (v : X i) / 2 + δ) (by positivity) (by positivity)
    (by rw [dist_comm]; linarith)
  have hwu := mem_closedBall.mp hw
  have hwR : w ∈ closedBall (x i) R := mem_closedBall.mpr (by
    linarith [dist_triangle w (u : X i) (x i), huv.2])
  obtain ⟨z, hz⟩ := (isCorrespondence_iff.mp hC).1 ⟨w, hwR⟩
  have haz := (abs_lt.mp (abs_dist_sub_dist_lt_of_distortion_lt hu hz hD)).1
  have hzb := (abs_lt.mp (abs_dist_sub_dist_lt_of_distortion_lt hz hv hD)).1
  simp only [Subtype.dist_eq, a', b'] at haz hzb
  rw [dist_comm w] at hwu
  exact ⟨z, z.property, by linarith [huv.2], by linarith [huv.2]⟩

/-- A proper marked limit at cofinal closed-ball radii of ambient length spaces is geodesic. -/
theorem isGeodesicSpace_of_markedGHConverges_closedBall
    {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, IsLengthSpace (X i)]
    {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y] {l : Filter ι} [l.NeBot]
    {x : ∀ i, X i} {y : Y} {R : ℕ → ℝ} (hR₀ : ∀ k, 0 ≤ R k)
    (hR : Tendsto R atTop atTop)
    (h : ∀ k, MarkedGHConverges (fun i ↦ ⟨x i, mem_closedBall_self (hR₀ k)⟩ :
      ∀ i, closedBall (x i) (R k)) l (⟨y, mem_closedBall_self (hR₀ k)⟩ : closedBall y (R k))) :
    IsGeodesicSpace Y := by
  apply IsGeodesicSpace.of_exists_midpoint
  intro a b
  obtain ⟨k, hk⟩ := (hR.eventually_ge_atTop (max (dist a y + dist a b / 2 + 2) (dist b y))).exists
  obtain ⟨z, _, haz, hzb⟩ := (isCompact_closedBall y (R k)).exists_midpoint_of_approximation
    (x := a) (y := b) fun _ hε ↦
      exists_approximate_midpoint_of_markedGHConverges_closedBall (hR₀ k)
        ((le_max_left _ _).trans hk) (mem_closedBall.mpr ((le_max_right _ _).trans hk)) (h k) hε
  exact ⟨z, haz, hzb⟩

/-- Uniform finite covers of closed balls at cofinal radii in complete length spaces give a
subsequence converging on every nonnegative closed-ball radius to one proper geodesic space. -/
theorem exists_subseq_markedGHConverges_all_closedBalls_of_uniform_finite_cover
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, IsLengthSpace (X n)] [∀ n, CompleteSpace (X n)]
    {R : ℕ → ℝ} (hR₀ : ∀ i, 0 ≤ R i) (hRtop : Tendsto R atTop atTop)
    (x : ∀ n, X n) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (N : ℕ → ℕ → ℕ)
    (hcover : ∀ (i n j : ℕ), ∃ C : Finset (closedBall (x n) (R i)),
      C.card ≤ N i j ∧ univ ⊆ ⋃ z ∈ C, ball z (r j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (_ : IsGeodesicSpace Y) (y : Y),
        ∀ s : ℝ, ∀ hs : 0 ≤ s, MarkedGHConverges
          (fun n ↦ (⟨x (φ n), mem_closedBall_self hs⟩ : closedBall (x (φ n)) s)) atTop
          (⟨y, mem_closedBall_self hs⟩ : closedBall y s) := by
  obtain ⟨ψ, hψ, hRψ⟩ := strictMono_subseq_of_tendsto_atTop hRtop
  have h₀ (i : ℕ) : 0 ≤ (R ∘ ψ) i := hR₀ (ψ i)
  have htop : Tendsto (R ∘ ψ) atTop atTop := hRtop.comp hψ.tendsto_atTop
  obtain ⟨φ, hφ, Y, _, _, y, hy⟩ :=
    exists_subseq_markedGHConverges_closedBall_of_uniform_finite_cover h₀ hRψ.monotone htop
      x r hr (fun i ↦ N (ψ i)) (fun i ↦ hcover (ψ i))
  have : IsGeodesicSpace Y := isGeodesicSpace_of_markedGHConverges_closedBall h₀ htop hy
  refine ⟨φ, hφ, Y, inferInstance, inferInstance, inferInstance, y, fun s hs ↦ ?_⟩
  obtain ⟨i, hi⟩ := (htop.eventually_ge_atTop s).exists
  exact (hy i).closedBall_of_le hs hi

end TauCeti
