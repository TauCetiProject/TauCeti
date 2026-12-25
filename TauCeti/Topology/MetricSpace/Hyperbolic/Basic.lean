/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.GromovProduct
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# Gromov hyperbolic spaces

A pseudometric space `X` is `δ`-hyperbolic if its Gromov products satisfy
`min ((x | y)_w, (y | z)_w) - δ ≤ (x | z)_w` for all `x, y, z, w`, and Gromov hyperbolic if it is
`δ`-hyperbolic for some real `δ`. No geodesics are needed, so the definition applies to discrete
spaces such as groups with a word metric.

Expanding the Gromov products turns the inequality into a condition on the three sums of opposite
distances among four points, `d(x, y) + d(z, w) ≤ max (d(x, z) + d(y, w), d(x, w) + d(y, z)) + 2δ`.
The constant in this four-point form is `2δ`; some authors call this space `2δ`-hyperbolic. The
four-point form is symmetric in the four points, while the original form singles out a base point
`w`. An inequality at one base point is enough, at the cost of doubling `δ`.

## Main definitions

* `Metric.IsHyperbolicWith X δ`: Gromov's inequality with constant `δ`.
* `Metric.IsGromovHyperbolic X`: Gromov's inequality holds with some constant.

## Main results

* `Metric.isHyperbolicWith_iff_dist_add_dist_le`: the four-point form.
* `Metric.isHyperbolicWith_two_mul_of_basepoint`: Gromov's inequality with constant `δ` at one base
  point makes the space `2δ`-hyperbolic.
* `Metric.isHyperbolicWith_iff_of_dist_eq_mul`: multiplying the metric by `a > 0` multiplies the
  constant by `a`.
* `Metric.IsHyperbolicWith.of_abs_dist_sub_dist_le`: a map that changes distances by at most `ε`
  pulls back `δ`-hyperbolicity to `(δ + 2ε)`-hyperbolicity.
* `Metric.IsGromovHyperbolic.tendsto_gromovProduct_trans`: tending to infinity along a filter is
  transitive for the Gromov products of families of points of a Gromov hyperbolic space.
* `Metric.isHyperbolicWith_zero_iff_fourPointCondition`: the `0`-hyperbolic spaces are those
  satisfying the four-point condition of real trees.
* `Metric.isHyperbolicWith_diam`: a bounded space is hyperbolic, its diameter being a constant.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Definition 11.24 and Exercises 11.23, 11.25
  and 11.26.
* Hang Lu Su and Katerina Hristova, *define hyperbolic pseudometric spaces*,
  [mathlib4#43723](https://github.com/leanprover-community/mathlib4/pull/43723), a proposed Mathlib
  file `Topology/MetricSpace/Hyperbolic.lean`, for the name, the argument order and the body of
  `Metric.IsHyperbolicWith`.
-/

public section

namespace Metric

open Filter Set

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ δ' : ℝ}

/-- A pseudometric space is *`δ`-hyperbolic* if Gromov's inequality
`min ((x | y)_w, (y | z)_w) - δ ≤ (x | z)_w` holds for all points `x, y, z, w`. The name, the
argument order and, up to the order of the bound points, the body are those of the definition
proposed for Mathlib by Hang Lu Su and Katerina Hristova in mathlib4#43723. -/
def IsHyperbolicWith (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  ∀ x y z w : X, min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z

/-- The defining inequality of a `δ`-hyperbolic space. -/
theorem isHyperbolicWith_iff : IsHyperbolicWith X δ ↔ ∀ x y z w : X,
    min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z := by
  rw [IsHyperbolicWith]

/-- **Gromov's inequality** in a `δ`-hyperbolic space. -/
theorem IsHyperbolicWith.min_gromovProduct_sub_le (h : IsHyperbolicWith X δ) (x y z w : X) :
    min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z :=
  isHyperbolicWith_iff.1 h x y z w

/-- A pseudometric space is *Gromov hyperbolic* if it is `δ`-hyperbolic for some real `δ`. -/
def IsGromovHyperbolic (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ δ : ℝ, IsHyperbolicWith X δ

/-- A space is Gromov hyperbolic if and only if it is `δ`-hyperbolic for some `δ`. -/
theorem isGromovHyperbolic_iff : IsGromovHyperbolic X ↔ ∃ δ : ℝ, IsHyperbolicWith X δ := by
  rw [IsGromovHyperbolic]

/-- A `δ`-hyperbolic space is Gromov hyperbolic. -/
theorem IsHyperbolicWith.isGromovHyperbolic (h : IsHyperbolicWith X δ) : IsGromovHyperbolic X :=
  isGromovHyperbolic_iff.2 ⟨δ, h⟩

/-- The constant of a nonempty hyperbolic space is nonnegative. -/
theorem IsHyperbolicWith.nonneg [Nonempty X] (h : IsHyperbolicWith X δ) : 0 ≤ δ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa using h.min_gromovProduct_sub_le x x x x

/-! ### The four-point form and the base point -/

/-- **The four-point form of hyperbolicity.** A space is `δ`-hyperbolic if and only if, among the
three sums of opposite distances of any four points, each is at most the maximum of the other two
plus `2δ`. -/
theorem isHyperbolicWith_iff_dist_add_dist_le : IsHyperbolicWith X δ ↔ ∀ x y z w : X,
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ := by
  rw [isHyperbolicWith_iff]
  constructor
  · intro h x y z w
    grind [h x z y w, gromovProduct_eq, dist_comm]
  · intro h x y z w
    grind [h x z y w, gromovProduct_eq, dist_comm]

/-- **One base point suffices.** If Gromov's inequality holds with constant `δ` at one base point
`p`, then the space is `2δ`-hyperbolic. -/
theorem isHyperbolicWith_two_mul_of_basepoint (p : X)
    (h : ∀ x y z : X, min (gromovProduct p x y) (gromovProduct p y z) - δ ≤ gromovProduct p x z) :
    IsHyperbolicWith X (2 * δ) := by
  rw [isHyperbolicWith_iff_dist_add_dist_le]
  intro x y z w
  -- In terms of products at `p` the claim is
  -- `min ((x|z) + (y|w), (y|z) + (x|w)) - 2δ ≤ (x|y) + (z|w)`. Each summand on the right is
  -- bounded below by the inequality at `p` through either of the other two points.
  have key : min (gromovProduct p x z + gromovProduct p y w)
      (gromovProduct p y z + gromovProduct p x w) - 2 * δ ≤
        gromovProduct p x y + gromovProduct p z w := by
    have h₁ := h x z y
    have h₂ := h x w y
    have h₃ := h z x w
    have h₄ := h z y w
    rw [gromovProduct_comm p z y] at h₁ h₄
    rw [gromovProduct_comm p w y] at h₂
    rw [gromovProduct_comm p z x] at h₃
    grind
  simp only [gromovProduct_eq] at key
  grind

/-- **Gromov's inequality for a chain of four points.** In a `δ`-hyperbolic space,
`min ((x | y)_p, (y | z)_p, (z | u)_p) - 2δ ≤ (x | u)_p` for all points `x, y, z, u, p`. -/
theorem IsHyperbolicWith.min_min_gromovProduct_sub_le (h : IsHyperbolicWith X δ) (x y z u p : X) :
    min (min (gromovProduct p x y) (gromovProduct p y z)) (gromovProduct p z u) - 2 * δ ≤
      gromovProduct p x u := by
  have : Nonempty X := ⟨p⟩
  grind [h.min_gromovProduct_sub_le x y z p, h.min_gromovProduct_sub_le x z u p,
    h.nonneg]

/-- In a `δ`-hyperbolic space, if `m` lies between `x` and `y`, then one of the products
`(x | p)_m` and `(y | p)_m` is at most `δ`. -/
theorem IsHyperbolicWith.min_gromovProduct_le_of_dist_add_dist_eq (h : IsHyperbolicWith X δ)
    {x y m : X} (hm : dist x m + dist m y = dist x y) (p : X) :
    min (gromovProduct m x p) (gromovProduct m y p) ≤ δ := by
  have := h.min_gromovProduct_sub_le x p y m
  rwa [gromovProduct_eq_zero_iff.2 hm, sub_nonpos, gromovProduct_comm m p y] at this

/-! ### Change of constant and of space -/

/-- Hyperbolicity with constant `δ` implies hyperbolicity with every larger constant. -/
theorem IsHyperbolicWith.mono (h : IsHyperbolicWith X δ) (hδ : δ ≤ δ') : IsHyperbolicWith X δ' :=
  isHyperbolicWith_iff.2 fun x y z w ↦
    (sub_le_sub_left hδ _).trans (h.min_gromovProduct_sub_le x y z w)

/-- The hyperbolicity constants of a space form a closed subset of `ℝ`. -/
theorem isClosed_setOf_isHyperbolicWith (X : Type*) [PseudoMetricSpace X] :
    IsClosed {δ : ℝ | IsHyperbolicWith X δ} := by
  simp only [isHyperbolicWith_iff, ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
    isClosed_iInter fun w ↦ isClosed_le (by fun_prop) continuous_const

/-- If a map to an `aδ`-hyperbolic space multiplies all distances by `a > 0`, then its source is
`δ`-hyperbolic. -/
theorem IsHyperbolicWith.of_dist_eq_mul {a : ℝ} (h : IsHyperbolicWith Y (a * δ)) (ha : 0 < a)
    {f : X → Y} (hf : ∀ x y, dist (f x) (f y) = a * dist x y) : IsHyperbolicWith X δ := by
  rw [isHyperbolicWith_iff_dist_add_dist_le] at h ⊢
  intro x y z w
  have := h (f x) (f y) (f z) (f w)
  simp only [hf, ← mul_add, ← mul_max_of_nonneg _ _ ha.le, mul_left_comm 2 a] at this
  exact le_of_mul_le_mul_left this ha

/-- **Scaling.** If a surjective map multiplies all distances by `a > 0`, then its source is
`δ`-hyperbolic if and only if its target is `aδ`-hyperbolic. -/
theorem isHyperbolicWith_iff_of_dist_eq_mul {a : ℝ} (ha : 0 < a) {f : X → Y}
    (hf : ∀ x y, dist (f x) (f y) = a * dist x y) (hsurj : Function.Surjective f) :
    IsHyperbolicWith Y (a * δ) ↔ IsHyperbolicWith X δ := by
  refine ⟨fun h ↦ h.of_dist_eq_mul ha hf, fun h ↦ ?_⟩
  rw [isHyperbolicWith_iff_dist_add_dist_le] at h ⊢
  refine hsurj.forall₂.2 fun x y ↦ hsurj.forall₂.2 fun z w ↦ ?_
  simp only [hf, ← mul_add, ← mul_max_of_nonneg _ _ ha.le, mul_left_comm 2 a]
  exact mul_le_mul_of_nonneg_left (h x y z w) ha.le

/-- **Hyperbolicity is stable under small distortion.** If a map to a `δ`-hyperbolic space changes
each distance by at most `ε`, then its source is `(δ + 2ε)`-hyperbolic. -/
theorem IsHyperbolicWith.of_abs_dist_sub_dist_le (h : IsHyperbolicWith Y δ) {ε : ℝ} {f : X → Y}
    (hf : ∀ x y, |dist (f x) (f y) - dist x y| ≤ ε) : IsHyperbolicWith X (δ + 2 * ε) := by
  rw [isHyperbolicWith_iff_dist_add_dist_le] at h ⊢
  intro x y z w
  grind [h (f x) (f y) (f z) (f w)]

/-- A space that embeds isometrically in a `δ`-hyperbolic space is `δ`-hyperbolic. In particular,
by `isometry_subtype_coe`, every subspace of a `δ`-hyperbolic space is `δ`-hyperbolic. -/
theorem IsHyperbolicWith.of_isometry (h : IsHyperbolicWith Y δ) {f : X → Y} (hf : Isometry f) :
    IsHyperbolicWith X δ :=
  isHyperbolicWith_iff.2 fun x y z w ↦ by
    simpa only [hf.gromovProduct_eq] using h.min_gromovProduct_sub_le (f x) (f y) (f z) (f w)

/-- Hyperbolicity with constant `δ` is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isHyperbolicWith_iff (e : X ≃ᵢ Y) :
    IsHyperbolicWith X δ ↔ IsHyperbolicWith Y δ :=
  ⟨fun h ↦ h.of_isometry e.symm.isometry, fun h ↦ h.of_isometry e.isometry⟩

/-- A space that embeds isometrically in a Gromov hyperbolic space is Gromov hyperbolic. -/
theorem IsGromovHyperbolic.of_isometry (h : IsGromovHyperbolic Y) {f : X → Y} (hf : Isometry f) :
    IsGromovHyperbolic X := by
  obtain ⟨δ, h⟩ := isGromovHyperbolic_iff.1 h
  exact (h.of_isometry hf).isGromovHyperbolic

/-- Gromov hyperbolicity is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isGromovHyperbolic_iff (e : X ≃ᵢ Y) :
    IsGromovHyperbolic X ↔ IsGromovHyperbolic Y :=
  ⟨fun h ↦ h.of_isometry e.symm.isometry, fun h ↦ h.of_isometry e.isometry⟩

/-! ### Gromov products that tend to infinity -/

/-- In a Gromov hyperbolic space, if `(f | g)_p` and `(g | k)_p` tend to infinity along a filter,
then so does `(f | k)_p`. -/
theorem IsGromovHyperbolic.tendsto_gromovProduct_trans (h : IsGromovHyperbolic X) {ι : Type*}
    {l : Filter ι} {f g k : ι → X} {p : X}
    (hfg : Tendsto (fun i ↦ gromovProduct p (f i) (g i)) l atTop)
    (hgk : Tendsto (fun i ↦ gromovProduct p (g i) (k i)) l atTop) :
    Tendsto (fun i ↦ gromovProduct p (f i) (k i)) l atTop := by
  obtain ⟨δ, h⟩ := isGromovHyperbolic_iff.1 h
  exact tendsto_atTop_mono (fun i ↦ h.min_gromovProduct_sub_le (f i) (g i) (k i) p)
    (tendsto_atTop_add_const_right l (-δ) (tendsto_inf_atTop _ hfg hgk))

/-! ### Examples -/

/-- A space is `0`-hyperbolic if and only if it satisfies the four-point condition of real
trees. -/
theorem isHyperbolicWith_zero_iff_fourPointCondition :
    IsHyperbolicWith X 0 ↔ TauCeti.FourPointCondition X := by
  rw [isHyperbolicWith_iff_dist_add_dist_le]
  simp only [mul_zero, add_zero]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.dist_add_dist_le_max⟩

/-- A real tree is `0`-hyperbolic. -/
theorem _root_.TauCeti.IsRealTree.isHyperbolicWith_zero {T : Type*} [MetricSpace T]
    (hT : TauCeti.IsRealTree T) : IsHyperbolicWith T 0 :=
  isHyperbolicWith_zero_iff_fourPointCondition.2 hT.fourPointCondition

/-- The real line is `0`-hyperbolic. -/
theorem isHyperbolicWith_real : IsHyperbolicWith ℝ 0 :=
  TauCeti.isRealTree_real.isHyperbolicWith_zero

/-- A bounded space is hyperbolic, with its diameter as constant. -/
theorem isHyperbolicWith_diam [BoundedSpace X] : IsHyperbolicWith X (diam (univ : Set X)) :=
  isHyperbolicWith_iff.2 fun x y z w ↦ by
    -- All Gromov products lie between `0` and the diameter.
    have hdiam := dist_le_diam_of_mem (Bornology.isBounded_univ.2 ‹_›) (mem_univ w) (mem_univ x)
    grind [gromovProduct_le_dist_left w x y, gromovProduct_nonneg w x z]

end Metric
