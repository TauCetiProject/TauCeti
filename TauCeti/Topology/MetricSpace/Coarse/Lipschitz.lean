/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.Close
import Mathlib.Tactic.Linarith

/-!
# Coarse Lipschitz maps

A coarse Lipschitz map controls distances by an affine function. The additive error
allows jumps at small scales. Keeping both constants explicit gives quantitative
bounds for composition and for the effect of postcomposition on close maps.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Chapter 8, Exercise 8.11.
-/

public section

namespace Metric

variable {S X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {L M C D : ℝ} {f : X → Y} {g : Y → Z}

/-- An affine upper bound on distances, with multiplicative constant at least one
and nonnegative additive error. -/
structure CoarseLipschitzWith (L C : ℝ) (f : X → Y) : Prop where
  /-- The multiplicative constant is at least one. -/
  one_le : 1 ≤ L
  /-- The additive error is nonnegative. -/
  nonneg : 0 ≤ C
  /-- Distances grow at most affinely. -/
  dist_le : ∀ x y, dist (f x) (f y) ≤ L * dist x y + C

/-- A coarse Lipschitz bound is equivalent to the two constraints on its constants and the
pointwise affine distance inequality. -/
@[grind =]
theorem coarseLipschitzWith_iff : CoarseLipschitzWith L C f ↔
    1 ≤ L ∧ 0 ≤ C ∧ ∀ x y, dist (f x) (f y) ≤ L * dist x y + C :=
  ⟨fun h ↦ ⟨h.one_le, h.nonneg, h.dist_le⟩, fun ⟨hL, hC, h⟩ ↦ ⟨hL, hC, h⟩⟩

/-- The constants of a coarse Lipschitz bound may be enlarged. -/
theorem CoarseLipschitzWith.weaken (hf : CoarseLipschitzWith L C f) (hLM : L ≤ M)
    (hCD : C ≤ D) : CoarseLipschitzWith M D f :=
  ⟨hf.one_le.trans hLM, hf.nonneg.trans hCD, fun x y => (hf.dist_le x y).trans
    (add_le_add (mul_le_mul_of_nonneg_right hLM dist_nonneg) hCD)⟩

/-- Composition of coarse Lipschitz maps composes their affine bounds. -/
theorem CoarseLipschitzWith.comp (hg : CoarseLipschitzWith M D g)
    (hf : CoarseLipschitzWith L C f) : CoarseLipschitzWith (M * L) (M * C + D) (g ∘ f) := by
  have hM := zero_le_one.trans hg.one_le
  refine ⟨one_le_mul_of_one_le_of_one_le hg.one_le hf.one_le,
    add_nonneg (mul_nonneg hM hf.nonneg) hg.nonneg, fun x y => ?_⟩
  calc
    dist (g (f x)) (g (f y)) ≤ M * dist (f x) (f y) + D := hg.dist_le _ _
    _ ≤ M * (L * dist x y + C) + D :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hf.dist_le x y) hM) _
    _ = M * L * dist x y + (M * C + D) := by rw [mul_add, ← mul_assoc, add_assoc]

/-- Postcomposition by a coarse Lipschitz map transforms the closeness bound
by the same affine function that controls distances. -/
theorem CoarseLipschitzWith.comp_closeWith (hf : CoarseLipschitzWith L C f)
    {u v : S → X} (h : CloseWith D u v) : CloseWith (L * D + C) (f ∘ u) (f ∘ v) :=
  closeWith_iff.mpr fun s => (hf.dist_le _ _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (closeWith_iff.mp h s)
      (zero_le_one.trans hf.one_le)) _)

/-- Coarse Lipschitz maps preserve coarse closeness under postcomposition. -/
theorem CoarseLipschitzWith.comp_coarselyClose (hf : CoarseLipschitzWith L C f)
    {u v : S → X} (h : CoarselyClose u v) : CoarselyClose (f ∘ u) (f ∘ v) := by
  obtain ⟨D, hD⟩ := coarselyClose_iff.mp h
  exact coarselyClose_iff.mpr ⟨_, hf.comp_closeWith hD⟩

/-- Squaring on the nonnegative ray admits no coarse Lipschitz bound.
The images of two consecutive points eventually exceed any fixed distance. -/
theorem not_coarseLipschitzWith_sq (L C : ℝ) :
    ¬ CoarseLipschitzWith L C (fun x : Set.Ici (0 : ℝ) => (x : ℝ) ^ 2) := by
  intro h
  have h₀ := add_nonneg (zero_le_one.trans h.one_le) h.nonneg
  have h₁ := h.dist_le ⟨L + C + 1, add_nonneg h₀ zero_le_one⟩ ⟨L + C, h₀⟩
  simp only [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_one, mul_one] at h₁
  linarith [le_abs_self ((L + C + 1) ^ 2 - (L + C) ^ 2)]

end Metric
