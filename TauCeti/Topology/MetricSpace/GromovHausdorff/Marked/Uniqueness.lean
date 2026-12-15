/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Marked.Basic
import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence.Limit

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
  have hDlim : Tendsto (fun n ↦ distortion (C n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hε₀) (fun _ ↦ zero_le) (fun n ↦ (hD n).le)
  obtain ⟨_U, _hU, e, he⟩ :=
    exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion hC hf hDlim
  refine ⟨e, ?_⟩
  exact tendsto_nhds_unique (he.tendsto_at x) (by simp [f])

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
