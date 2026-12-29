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
-/

public section

open Metric Filter

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A pointed approximation controls distortion on the source ball and covers the smaller
target ball up to closed thickening. Values outside the source ball are unrestricted. -/
def IsPointedApprox (p : X) (q : Y) (R ε : ℝ) (f : X → Y) : Prop :=
  f p = q ∧
    (∀ x ∈ closedBall p R, ∀ z ∈ closedBall p R, |dist (f x) (f z) - dist x z| ≤ ε) ∧
    closedBall q (R - ε) ⊆ cthickening ε (f '' closedBall p R)

/-- Any positive error strictly larger than twice the original error suffices on a
smaller ball. The strict inequality allows us to choose an image point even when
the infimum is not attained. -/
theorem IsPointedApprox.restrict {p : X} {q : Y} {R r ε δ : ℝ} {f : X → Y}
    (h : IsPointedApprox p q R ε f) (hr : r ≤ R) (hδ : 0 < δ) (hε : 2 * ε < δ) :
    IsPointedApprox p q r δ f := by
  have hsub := closedBall_subset_closedBall (x := p) hr
  refine ⟨h.1, fun x hx z hz => (h.2.1 x (hsub hx) z (hsub hz)).trans (by linarith), ?_⟩
  intro y hy
  have hy' := h.2.2 (closedBall_subset_closedBall (by linarith : r - δ ≤ R - ε) hy)
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (half_pos hδ) (by linarith : ε < δ / 2) _ hy')
  apply thickening_subset_cthickening δ _
  refine mem_thickening_iff.mpr ⟨f x, ⟨x, ?_, rfl⟩, by linarith⟩
  have hp : p ∈ closedBall p R := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hx))
  have hd := (abs_le.mp (h.2.1 x hx p hp)).1
  rw [h.1] at hd
  rw [mem_closedBall] at hy ⊢
  linarith [dist_triangle_left (f x) q y]

variable {ι : Type*}

/-- Pointed Gromov–Hausdorff convergence along a filter, with varying source spaces. -/
def PointedGHConverges (l : Filter ι) (Z : ι → Type*) [∀ i, PseudoMetricSpace (Z i)]
    (p : ∀ i, Z i) (Y : Type*) [PseudoMetricSpace Y] (q : Y) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∀ᶠ i in l, ∃ f : Z i → Y, IsPointedApprox (p i) q R ε f

/-- It suffices to test radius `n` and error `1 / n` for positive integers `n`. -/
theorem pointedGHConverges_iff_nat {l : Filter ι} {Z : ι → Type*}
    [∀ i, PseudoMetricSpace (Z i)] {p : ∀ i, Z i} {q : Y} :
    PointedGHConverges l Z p Y q ↔
      ∀ n : ℕ, 0 < (n : ℝ) → ∀ᶠ i in l, ∃ f : Z i → Y,
        IsPointedApprox (p i) q n (1 / n) f := by
  refine ⟨fun h n hn => h n hn _ (one_div_pos.mpr hn), ?_⟩
  intro h R hR ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max R (2 / ε))
  obtain ⟨hr, he⟩ := max_lt_iff.mp hn
  have hn' := hR.trans hr
  exact (h n hn').mono fun _ ⟨f, hf⟩ =>
    ⟨f, hf.restrict hr.le hε (by
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ hn', mul_comm]
      exact (div_lt_iff₀ hε).mp he)⟩

end TauCeti
