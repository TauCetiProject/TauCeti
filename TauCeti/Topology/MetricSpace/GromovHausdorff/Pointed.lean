/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# Pointed Gromov–Hausdorff convergence

We use base point preserving maps with small distortion and approximately dense image
on bounded balls, following Gigli–Mondino–Savaré, Definition 3.24 without measures.
Restriction allows one to test convergence on a single sequence of radii and errors.

The limit can be replaced along any dense isometry. Approximating maps need not be continuous,
so convergence does not distinguish a space from a dense subspace containing the base point.

## References

* N. Gigli, A. Mondino and G. Savaré, *Convergence of pointed non-compact metric measure spaces
  and stability of Ricci curvature bounds and heat flows*, Definition 3.24.
-/

public section

open Metric Filter

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A pointed approximation controls distortion on the source ball and covers the smaller
target ball up to closed thickening.
Apart from the base point, values outside the source ball are unrestricted. -/
def IsPointedApprox (p : X) (q : Y) (R ε : ℝ) (f : X → Y) : Prop :=
  f p = q ∧
    (∀ x ∈ closedBall p R, ∀ z ∈ closedBall p R, |dist (f x) (f z) - dist x z| ≤ ε) ∧
    closedBall q (R - ε) ⊆ cthickening ε (f '' closedBall p R)

section

variable {p : X} {q : Y} {R ε : ℝ} {f : X → Y}

/-- The three conditions for a pointed approximation. -/
theorem isPointedApprox_def :
    IsPointedApprox p q R ε f ↔
      f p = q ∧
      (∀ x ∈ closedBall p R, ∀ z ∈ closedBall p R, |dist (f x) (f z) - dist x z| ≤ ε) ∧
      closedBall q (R - ε) ⊆ cthickening ε (f '' closedBall p R) :=
  Iff.rfl

/-- A pointed approximation preserves the base point. -/
theorem IsPointedApprox.map_basepoint (h : IsPointedApprox p q R ε f) : f p = q :=
  h.1

/-- Distances in the source ball change by at most the error. -/
theorem IsPointedApprox.distortion (h : IsPointedApprox p q R ε f)
    {x z : X} (hx : x ∈ closedBall p R) (hz : z ∈ closedBall p R) :
    |dist (f x) (f z) - dist x z| ≤ ε :=
  h.2.1 x hx z hz

/-- The thickened image covers the smaller target ball. -/
theorem IsPointedApprox.coverage (h : IsPointedApprox p q R ε f) :
    closedBall q (R - ε) ⊆ cthickening ε (f '' closedBall p R) :=
  h.2.2

/-- Every point of the smaller target ball is within any error strictly larger than `ε` of the
image of a point of the source ball. The strict inequality is needed because a closed thickening
is defined by an infimum, which need not be attained. -/
theorem IsPointedApprox.exists_dist_lt (h : IsPointedApprox p q R ε f) {y : Y} {δ : ℝ}
    (hy : y ∈ closedBall q (R - ε)) (hδ : ε < δ) :
    ∃ x ∈ closedBall p R, dist y (f x) < δ := by
  have hR : 0 ≤ R := by
    by_contra! hR
    simpa [closedBall_of_neg hR] using h.coverage hy
  have hp := mem_closedBall_self (x := p) hR
  have hpos := ((abs_nonneg _).trans (h.distortion hp hp)).trans_lt hδ
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' hpos hδ _ (h.coverage hy))
  exact ⟨x, hx, hxy⟩

end

/-- Any positive error strictly larger than twice the original error suffices on a
smaller ball. The strict inequality allows us to choose an image point even when
the infimum is not attained. -/
theorem IsPointedApprox.restrict {p : X} {q : Y} {R r ε δ : ℝ} {f : X → Y}
    (h : IsPointedApprox p q R ε f) (hr : r ≤ R) (hδ : 0 < δ) (hε : 2 * ε < δ) :
    IsPointedApprox p q r δ f := by
  have hsub := closedBall_subset_closedBall (x := p) hr
  refine ⟨h.map_basepoint, fun _ hx _ hz =>
    (h.distortion (hsub hx) (hsub hz)).trans (by linarith), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := h.exists_dist_lt
    (closedBall_subset_closedBall (by linarith : r - δ ≤ R - ε) hy) (by linarith : ε < δ / 2)
  refine mem_cthickening_of_dist_le y (f x) δ _ ⟨x, ?_, rfl⟩ (by linarith)
  have hp : p ∈ closedBall p R := mem_closedBall_self (nonneg_of_mem_closedBall hx)
  have hd := (abs_le.mp (h.distortion hx hp)).1
  rw [h.map_basepoint] at hd
  rw [mem_closedBall] at hy ⊢
  linarith [dist_triangle_left (f x) q y]

end TauCeti

namespace Filter

open TauCeti

variable {ι : Type*} {Y : Type*} [PseudoMetricSpace Y]

/-- Pointed Gromov–Hausdorff convergence along a filter, with varying source spaces. -/
def PointedGHConverges (l : Filter ι) (Z : ι → Type*) [∀ i, PseudoMetricSpace (Z i)]
    (p : ∀ i, Z i) (Y : Type*) [PseudoMetricSpace Y] (q : Y) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∀ᶠ i in l, ∃ f : Z i → Y, IsPointedApprox (p i) q R ε f

variable {l : Filter ι} {Z : ι → Type*} [∀ i, PseudoMetricSpace (Z i)] {p : ∀ i, Z i} {q : Y}

/-- Convergence means that each positive radius and error eventually admit approximations. -/
theorem pointedGHConverges_def :
    l.PointedGHConverges Z p Y q ↔
      ∀ R > 0, ∀ ε > 0, ∀ᶠ i in l, ∃ f : Z i → Y, IsPointedApprox (p i) q R ε f :=
  Iff.rfl

/-- It suffices to test radius `n` and error `1 / n` for positive integers `n`. -/
theorem pointedGHConverges_iff_nat :
    l.PointedGHConverges Z p Y q ↔
      ∀ n : ℕ, 0 < (n : ℝ) → ∀ᶠ i in l, ∃ f : Z i → Y,
        IsPointedApprox (p i) q n (1 / n) f := by
  rw [pointedGHConverges_def]
  refine ⟨fun h n hn => h n hn _ (one_div_pos.mpr hn), ?_⟩
  intro h R hR ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max R (2 / ε))
  obtain ⟨hr, he⟩ := max_lt_iff.mp hn
  have hn' := hR.trans hr
  exact (h n hn').mono fun _ ⟨f, hf⟩ =>
    ⟨f, hf.restrict hr.le hε (by
      rw [← mul_div_assoc, mul_one]
      exact (div_lt_comm₀ hε hn').mp he)⟩

/-- Pointed isometric embeddings whose images eventually contain every ball about the
limit base point give pointed Gromov–Hausdorff convergence. The embeddings may depend
on the radius. -/
theorem pointedGHConverges_of_isometry
    (h : ∀ R > 0, ∀ᶠ i in l, ∃ f : Z i → Y,
      Isometry f ∧ f (p i) = q ∧ closedBall q R ⊆ Set.range f) :
    l.PointedGHConverges Z p Y q := by
  intro R hR ε hε
  filter_upwards [h R hR] with i hi
  obtain ⟨f, hf, hp, hr⟩ := hi
  refine ⟨f, hp, fun x _ z _ => ?_, ?_⟩
  · simpa only [hf.dist_eq, sub_self, abs_zero] using hε.le
  · rw [← hf.preimage_closedBall, hp, Set.image_preimage_eq_of_subset hr]
    exact (closedBall_subset_closedBall (sub_le_self R hε.le)).trans (self_subset_cthickening _)

end Filter

section

open Filter TauCeti

variable {ι : Type*} {l : Filter ι} {Z : ι → Type*} [∀ i, PseudoMetricSpace (Z i)]
  {p : ∀ i, Z i} {Y : Type*} [PseudoMetricSpace Y] {q : Y}

/-- A dense isometry preserves and reflects pointed Gromov–Hausdorff limits. -/
theorem Isometry.pointedGHConverges_iff_of_denseRange {W : Type*} [PseudoMetricSpace W]
    {e : Y → W} (he : Isometry e) (hd : DenseRange e) :
    l.PointedGHConverges Z p Y q ↔ l.PointedGHConverges Z p W (e q) := by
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
    obtain ⟨x, hx, hxy⟩ := hf.exists_dist_lt hym (by linarith : ε / 4 < ε / 2)
    refine mem_cthickening_of_dist_le z (e (f x)) ε _ ⟨x, hx, rfl⟩ ?_
    exact (dist_triangle z (e y) _).trans (by rw [he.dist_eq]; linarith)
  · have hex (x : Z i) : ∃ y, (x = p i → y = q) ∧ dist (f x) (e y) < ε / 4 := by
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
    obtain ⟨x, hx, hxy⟩ := hf.exists_dist_lt hym (by linarith : ε / 4 < ε / 2)
    refine mem_cthickening_of_dist_le y (g x) ε _ ⟨x, hx, rfl⟩ ?_
    rw [← he.dist_eq]
    exact (dist_triangle _ (f x) _).trans (by linarith [hdist x])

/-- Convergence to a dense subset containing the base point is the same as convergence to the
whole space. -/
@[simp]
theorem Dense.pointedGHConverges_subtype_iff {s : Set Y} (hs : Dense s) {q : s} :
    l.PointedGHConverges Z p s q ↔ l.PointedGHConverges Z p Y q :=
  isometry_subtypeVal.pointedGHConverges_iff_of_denseRange hs.denseRange_subtypeVal

end
