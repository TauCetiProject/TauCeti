/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Marked.Basic
import TauCeti.Topology.MetricSpace.Isometry.CompactLimit

/-!
# Uniqueness of marked compact Gromov–Hausdorff limits

Compact metric spaces with correspondences of arbitrarily small distortion containing a
prescribed pair are isometric by an isometry between those two marks. This makes marked
compact GH limits unique up to an isometry preserving the distinguished points.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set Metric
open scoped ENNReal Topology

namespace TauCeti

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

variable [CompactSpace X] [CompactSpace Y]

/-- An arbitrarily small distortion bound on a marked correspondence gives a
mark-preserving isometry between the compact spaces. -/
theorem exists_isometryEquiv_of_forall_marked_distortion_lt
    (x : X) (y : Y)
    (h : ∀ ε > (0 : ℝ), ∃ C : Set (X × Y),
      IsCorrespondence C ∧ (x, y) ∈ C ∧ distortion C < ENNReal.ofReal ε) :
    ∃ e : X ≃ᵢ Y, e x = y := by
  classical
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose C hC hxy hD using fun n ↦ h (ε n) (hε n)
  choose g hg using fun n a ↦ (isCorrespondence_iff.mp (hC n)).1 a
  let f (n : ℕ) (a : X) := if a = x then y else g n a
  have hf (n : ℕ) (a : X) : (a, f n a) ∈ C n := by
    by_cases ha : a = x
    · subst a
      simpa [f] using hxy n
    · simpa [f, ha] using hg n a
  have hd (n : ℕ) (a b : X) : dist (dist a b) (dist (f n a) (f n b)) < ε n := by
    rw [Real.dist_eq]
    exact abs_dist_sub_dist_lt_of_distortion_lt (hf n a) (hf n b) (hD n)
  have hdlim : TendstoUniformly (fun n (p : X × X) ↦ dist (f n p.1) (f n p.2))
      (fun p ↦ dist p.1 p.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [hε₀.eventually_lt_const hδ] with n hn p
    exact (hd n p.1 p.2).trans hn
  obtain ⟨U, hU, e, he, he'⟩ :=
    exists_isometric_ultrafilter_limit f (fun a b ↦ hdlim.tendsto_at (a, b))
  have hunif := he.tendstoUniformly_of_distortion_and_pointwise he'
    (fun s hs ↦ hU (hdlim s hs))
  have hsurj : Function.Surjective e := fun b ↦
    he.continuous.mem_range_of_uniform_limit_and_approximation hunif fun δ hδ ↦ by
      apply Eventually.frequently
      filter_upwards [hε₀.eventually_lt_const hδ |>.filter_mono hU] with n hn
      obtain ⟨a, ha⟩ := (isCorrespondence_iff.mp (hC n)).2 b
      have hnear := abs_dist_sub_dist_lt_of_distortion_lt ha (hf n a) (hD n)
      exact ⟨a, by simpa [dist_comm b (f n a)] using hnear.trans hn⟩
  refine ⟨⟨Equiv.ofBijective e ⟨he.injective, hsurj⟩, he⟩, ?_⟩
  exact tendsto_nhds_unique (he' x) (by simp [f])

/-- Two marked compact limits of a family along the same nontrivial filter are
isometric by an isometry between their marks. -/
theorem MarkedGHConverges.exists_isometryEquiv
    {ι : Type*} {A : ι → Type*} [∀ i, PseudoMetricSpace (A i)]
    {a : ∀ i, A i} {l : Filter ι} [l.NeBot] {x : X} {y : Y}
    (hx : MarkedGHConverges a l x) (hy : MarkedGHConverges a l y) :
    ∃ e : X ≃ᵢ Y, e x = y := by
  apply exists_isometryEquiv_of_forall_marked_distortion_lt
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  have hx' := (markedGHConverges_def a l x).mp hx (ε / 2) hhalf
  have hy' := (markedGHConverges_def a l y).mp hy (ε / 2) hhalf
  obtain ⟨i, ⟨C, hC, hax, hεC⟩, ⟨D, hD, hay, hεD⟩⟩ :=
    (hx'.and hy').exists
  have hxa : (x, a i) ∈ SetRel.inv C := SetRel.mem_inv.mpr hax
  refine ⟨SetRel.comp (SetRel.inv C) D, hC.inv.comp hD, SetRel.prodMk_mem_comp hxa hay, ?_⟩
  calc
    distortion (SetRel.comp (SetRel.inv C) D) ≤ distortion (SetRel.inv C) + distortion D :=
      distortion_comp_le (SetRel.inv C) D
    _ = distortion C + distortion D := by rw [distortion_inv]
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hεC hεD
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]

end TauCeti
