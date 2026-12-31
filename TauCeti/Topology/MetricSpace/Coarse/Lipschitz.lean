/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Int
public import TauCeti.Topology.MetricSpace.Coarse.Embedding
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linarith

/-!
# Coarse Lipschitz maps

A coarse Lipschitz map controls distances by an affine function. The additive error
allows jumps at small scales. Keeping both constants explicit gives quantitative
bounds for composition and for the effect of postcomposition on close maps. Lipschitz maps are
coarse Lipschitz without additive error. A coarse Lipschitz map is bornologous. The floor map
`ℝ → ℤ` is `(1, 1)`-coarse Lipschitz, while on a preconnected space every coarse Lipschitz map to
`ℤ` with additive constant below `1` is constant.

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

/-- A Lipschitz map is coarse Lipschitz without additive error. -/
theorem _root_.LipschitzWith.coarseLipschitzWith {K : NNReal} (hf : LipschitzWith K f) :
    CoarseLipschitzWith (max 1 K) 0 f :=
  ⟨le_max_left _ _, le_rfl, fun x y ↦ by
    rw [add_zero]
    exact (hf.dist_le_mul x y).trans (by gcongr; exact le_max_right _ _)⟩

/-- The constants of a coarse Lipschitz bound may be enlarged. -/
theorem CoarseLipschitzWith.weaken (hf : CoarseLipschitzWith L C f) (hLM : L ≤ M)
    (hCD : C ≤ D) : CoarseLipschitzWith M D f :=
  ⟨hf.one_le.trans hLM, hf.nonneg.trans hCD, fun x y => (hf.dist_le x y).trans
    (add_le_add (mul_le_mul_of_nonneg_right hLM dist_nonneg) hCD)⟩

/-- Moving each image point by at most `D ≥ 0` adds at most `2 * D` to the additive error. -/
theorem CoarseLipschitzWith.of_closeWith {f' : X → Y} (hf : CoarseLipschitzWith L C f)
    (hff' : CloseWith D f f') (hD : 0 ≤ D) : CoarseLipschitzWith L (C + 2 * D) f' := by
  refine ⟨hf.one_le, by linarith [hf.nonneg], fun x y ↦ ?_⟩
  linarith [hf.dist_le x y, dist_triangle4 (f' x) (f x) (f y) (f' y),
    closeWith_iff.mp hff'.symm x, closeWith_iff.mp hff' y]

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

/-- An `(L, C)`-coarse Lipschitz map is bornologous: distances at most `R` go to distances at
most `L * R + C`. -/
theorem CoarseLipschitzWith.bornologous (hf : CoarseLipschitzWith L C f) : Bornologous f :=
  bornologous_iff.mpr fun R ↦ ⟨L * R + C, fun x x' hxx' ↦ (hf.dist_le x x').trans <| by
    gcongr
    exact zero_le_one.trans hf.one_le⟩

/-- Squaring on the nonnegative ray admits no coarse Lipschitz bound.
The images of two consecutive points eventually exceed any fixed distance. -/
theorem not_coarseLipschitzWith_sq (L C : ℝ) :
    ¬ CoarseLipschitzWith L C (fun x : Set.Ici (0 : ℝ) => (x : ℝ) ^ 2) := by
  intro h
  have h₀ := add_nonneg (zero_le_one.trans h.one_le) h.nonneg
  have h₁ := h.dist_le ⟨L + C + 1, add_nonneg h₀ zero_le_one⟩ ⟨L + C, h₀⟩
  simp only [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_one, mul_one] at h₁
  linarith [le_abs_self ((L + C + 1) ^ 2 - (L + C) ^ 2)]

/-- The floor map from the real line to the integers is `(1, 1)`-coarse Lipschitz. -/
theorem coarseLipschitzWith_floor : CoarseLipschitzWith 1 1 (Int.floor : ℝ → ℤ) := by
  refine ⟨le_rfl, zero_le_one, fun x y ↦ ?_⟩
  rw [Int.dist_eq, Real.dist_eq, one_mul]
  refine abs_le.mpr ⟨?_, ?_⟩ <;>
  linarith [le_abs_self (x - y), neg_abs_le (x - y), Int.floor_le x, Int.lt_floor_add_one x,
    Int.floor_le y, Int.lt_floor_add_one y]

/-- No additive constant alone bounds the distances between floors, so in a coarse Lipschitz
bound for the floor map the multiplicative constant cannot be `0`. -/
theorem not_forall_dist_floor_le (C : ℝ) : ¬ ∀ x y : ℝ, dist ⌊x⌋ ⌊y⌋ ≤ C := by
  intro h
  have h₁ := h (C + 1) 0
  rw [Int.floor_zero, Int.dist_eq, Int.cast_zero, sub_zero] at h₁
  linarith [le_abs_self (⌊C + 1⌋ : ℝ), Int.lt_floor_add_one (C + 1)]

/-- On a preconnected space, an `(L, C)`-coarse Lipschitz map to the integers with `C < 1` is
constant: it is locally constant, since nearby points have images at distance less than `1`. -/
theorem CoarseLipschitzWith.eq_of_lt_one [PreconnectedSpace X] {f : X → ℤ}
    (hf : CoarseLipschitzWith L C f) (hC : C < 1) (x y : X) : f x = f y := by
  have hL : 0 < L := zero_lt_one.trans_le hf.one_le
  refine ((IsLocallyConstant.iff_eventually_eq f).mpr fun x ↦ ?_).apply_eq_of_preconnectedSpace x y
  filter_upwards [ball_mem_nhds x (div_pos (sub_pos.mpr hC) hL)] with z hz
  rw [mem_ball, lt_div_iff₀ hL] at hz
  by_contra hne
  linarith [hf.dist_le z x, Int.pairwise_one_le_dist hne]

end Metric
