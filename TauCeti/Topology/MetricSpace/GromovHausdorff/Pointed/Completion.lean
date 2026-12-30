/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Pointed
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Tactic.Linarith

/-!
# Dense isometries of pointed Gromov–Hausdorff limits

The limit can be replaced by its completion or by a dense subspace containing the base point.
For the latter direction we move the approximating maps into the dense subspace, keeping the
base point fixed. No continuity of the resulting maps is required.
-/

public section

open Metric UniformSpace TauCeti

private theorem exists_close_image {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {a : A} {b y : B} {f : A → B} {R ε δ : ℝ} (hf : IsPointedApprox a b R ε f)
    (hy : y ∈ closedBall b (R - ε)) (hδ : ε < δ) :
    ∃ x ∈ closedBall a R, dist y (f x) < δ := by
  have hR : 0 ≤ R := by
    by_contra! h
    simpa [closedBall_of_neg h] using hf.coverage hy
  have ha := mem_closedBall_self (x := a) hR
  have hpos := lt_of_le_of_lt ((abs_nonneg _).trans (hf.distortion ha ha)) hδ
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' hpos hδ _ (hf.coverage hy))
  exact ⟨x, hx, hxy⟩

namespace Filter

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
  {p : ∀ i, X i} {Y : Type*} [PseudoMetricSpace Y] {q : Y}

/-- A dense isometry preserves and reflects pointed Gromov–Hausdorff limits. -/
theorem pointedGHConverges_iff_of_denseRange {Z : Type*} [PseudoMetricSpace Z]
    {e : Y → Z} (he : Isometry e) (hd : DenseRange e) :
    l.PointedGHConverges X p Y q ↔ l.PointedGHConverges X p Z (e q) := by
  classical
  simp only [pointedGHConverges_def]
  constructor <;> intro h R hR ε hε <;>
    filter_upwards [h R hR (ε / 4) (by positivity)] with i hi <;>
    obtain ⟨f, hf⟩ := hi
  · refine ⟨e ∘ f, isPointedApprox_def.mpr ⟨by simp [hf.map_basepoint], ?_, ?_⟩⟩
    · intro x hx y hy
      simp only [Function.comp_apply, he.dist_eq]
      exact (hf.distortion hx hy).trans (by linarith)
    intro z hz
    obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hd z (ε / 4) (by positivity)
    have hym : y ∈ closedBall q (R - ε / 4) := by
      rw [mem_closedBall, ← he.dist_eq]
      rw [mem_closedBall] at hz
      linarith [dist_triangle_left (e y) (e q) z, dist_comm z (e y)]
    obtain ⟨x, hx, hxy⟩ := exists_close_image hf hym (by linarith : ε / 4 < ε / 2)
    refine mem_cthickening_of_dist_le z (e (f x)) ε _ ⟨x, hx, rfl⟩ ?_
    exact (dist_triangle z (e y) _).trans (by rw [he.dist_eq]; linarith)
  · have hex (x : X i) : ∃ y, (x = p i → y = q) ∧ dist (f x) (e y) < ε / 4 := by
      by_cases hx : x = p i
      · exact ⟨q, fun _ => rfl, by rw [hx, hf.map_basepoint, dist_self]; positivity⟩
      obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hd (f x) (ε / 4) (by positivity)
      exact ⟨y, by simp [hx], hy⟩
    choose g hg hdist using hex
    refine ⟨g, isPointedApprox_def.mpr ⟨hg _ rfl, ?_, ?_⟩⟩
    · intro x hx y hy
      have hb := dist_dist_dist_le (f x) (f y) (e (g x)) (e (g y))
      rw [Real.dist_eq, he.dist_eq, abs_le] at hb
      have ha := abs_le.mp (hf.distortion hx hy)
      rw [abs_le]
      constructor <;> linarith [hdist x, hdist y]
    intro y hy
    have hym : e y ∈ closedBall (e q) (R - ε / 4) := by
      rw [mem_closedBall, he.dist_eq]
      exact (mem_closedBall.mp hy).trans (by linarith)
    obtain ⟨x, hx, hxy⟩ := exists_close_image hf hym (by linarith : ε / 4 < ε / 2)
    refine mem_cthickening_of_dist_le y (g x) ε _ ⟨x, hx, rfl⟩ ?_
    rw [← he.dist_eq]
    exact (dist_triangle _ (f x) _).trans (by linarith [hdist x])

/-- Passing to the completion of the limit does not change pointed convergence. -/
theorem pointedGHConverges_completion_iff :
    l.PointedGHConverges X p (Completion Y) (q : Completion Y) ↔
      l.PointedGHConverges X p Y q :=
  (pointedGHConverges_iff_of_denseRange Completion.coe_isometry Completion.denseRange_coe).symm

end Filter
