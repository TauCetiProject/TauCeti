/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Topology.Compactification.SeparationMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Algebra.Order.BigOperators.Sum.PosPart
import TauCeti.Algebra.Order.BigOperators.Sum.TotalVariation
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.SoftMaximum.Basic

/-!
# The extended separation matrices and the separation polytope

The extended separation matrices (`TauCeti.IsSeparationMatrix`) compactify the families of times
`τ : S → ℝ` modulo a common translation. This file maps them onto the polytope

`TauCeti.separationPolytope S = {x : S → ℝ | ∑ i, x i = 0, ∑ i, |x i| ≤ 2}`,

which for at least two indices is the root polytope of type `A`, the convex hull of the roots
`e i - e j`, and shows that for at most three indices the map is a homeomorphism. For three
indices the polytope is the hexagon `{x | ∑ i, x i = 0, |x i| ≤ 1}`
(`TauCeti.mem_separationPolytope_iff_forall_abs_le_one`), with vertices the permutations of
`(1, 0, -1)`; for two indices it is the segment from `(1, -1)` to `(-1, 1)`, and for one index it
is a point. For the Euclidean quartic on `ℝ³`, the extended
separation matrices of the three coordinates are the compactified space of trajectories from the
critical point of index three at the origin to a vertex of the cube, of index zero
(`TauCeti.Analysis.Calculus.Morse.Quartic.Compactification`). So that space is a hexagon, whose six
edges are the strata of once-broken trajectories and whose six vertices are the twice-broken
trajectories.

**The map.** On a family of times `τ`, the map `TauCeti.separationPolytopeMap` is the difference
`softmax τ - softmax (-τ)` of the weights `exp (τ i) / ∑ j, exp (τ j)`, which concentrate on the
indices ahead of the others, and the weights `exp (-τ i) / ∑ j, exp (-τ j)`, which concentrate on
the indices behind the others (`TauCeti.separationPolytopeMap_separationMatrix`). Both weights are
expressions in the separations `τ j - τ i` alone,

`exp (τ i) / ∑ j, exp (τ j) = (∑ j, exp (τ j - τ i))⁻¹`,

and in this form they extend continuously to all matrices `D : S → S → EReal`, with
`exp (⊤) = ∞`, `exp (⊥) = 0` and `∞⁻¹ = 0`. The first weight of `i` is then positive exactly when
no index is infinitely far ahead of `i`, that is, when `i` lies in the leading block of indices at
finite separations; the second weight of `i` is positive exactly when `i` lies in the last block.

**The image.** The two families of weights each sum to one, so the map takes values in the polytope
(`TauCeti.IsSeparationMatrix.separationPolytopeMap_mem`). A matrix lies in the interior part
`∑ i, |x i| < 2` exactly when all its entries are finite, that is, when it is a separation matrix
(`TauCeti.IsSeparationMatrix.sum_abs_separationPolytopeMap_lt_two_iff`). Otherwise the leading and
the last block are disjoint, and the two weights have disjoint supports. On the separation matrices
the map is the gradient of the convex function `τ ↦ log ∑ exp (τ j) + log ∑ exp (-τ j)`. It is
injective (`TauCeti.separationMatrix_eq_of_separationPolytopeMap_eq`), because for positive `a` and
`b` the product `(a - b) (log a - log b)` is nonnegative and vanishes only for `a = b`. It reaches
every point of the interior part (`TauCeti.exists_separationPolytopeMap_separationMatrix_eq`), at a
minimum of this function minus a linear form. By compactness and density the extended separation
matrices then map onto the whole polytope
(`TauCeti.image_separationPolytopeMap_setOf_isSeparationMatrix`), for any finite `S`.

Since `log ∑ exp (τ i) + log ∑ exp (-τ j) = log ∑ exp (τ i - τ j)`, the sum over all pairs `i, j`,
the map on the separation matrices is the algebraic moment map of the configuration of the roots
`e i - e j` of type `A`, whose convex hull is the separation polytope. That such a moment map is a
bijection onto the relative interior of the convex hull, by strict convexity and by minimising
the potential minus a linear form, is the classical moment map theorem (Birch's theorem); the
proofs here follow that argument. See Fulton, §4.2, and Sottile.

**At most three indices.** On the boundary the map determines the two weights, as the positive and
the negative part of its value. The weights determine the separations within the leading block and
within the last block, and every other entry is `⊤` or `⊥`, unless two distinct indices lie in
neither block. That needs at least four indices. So for at most three indices the map is injective
on the extended separation matrices (`TauCeti.injOn_separationPolytopeMap`), and it is a
homeomorphism onto the polytope (`TauCeti.isSeparationMatrixHomeomorphSeparationPolytope`). Its
faces are labelled by the strata: `x i = 1` exactly when `i` is alone and infinitely far ahead of
the other indices (`TauCeti.IsSeparationMatrix.separationPolytopeMap_apply_eq_one_iff`), and
`x i = -1` exactly when it is alone and infinitely far behind them
(`TauCeti.IsSeparationMatrix.separationPolytopeMap_apply_eq_neg_one_iff`).

For four indices the map is not injective: when one index is infinitely far ahead of two
indices at a finite separation, which are infinitely far ahead of the fourth, the separation of
the middle pair does not enter.

## Main definitions

* `TauCeti.separationPolytope S`: the polytope `∑ i, x i = 0`, `∑ i, |x i| ≤ 2`, which for at
  least two indices is the root polytope of type `A`.
* `TauCeti.separationPolytopeMap`: the map from the matrices `S → S → EReal` to `S → ℝ`.
* `TauCeti.isSeparationMatrixHomeomorphSeparationPolytope`: for at most three indices, the
  extended separation matrices are homeomorphic to the polytope.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (the compactified moduli spaces of broken trajectories,
  whose codimension-`k` strata have `k` breaks).
* W. Fulton, *Introduction to toric varieties*, Ann. of Math. Stud. 131, Princeton Univ. Press,
  1993, §4.2 (the moment map, a homeomorphism from the nonnegative part of a toric variety onto
  its polytope).
* F. Sottile, *Toric ideals, real toric varieties, and the moment map*, in Topics in algebraic
  geometry and geometric modeling, Contemp. Math. 334, Amer. Math. Soc., 2003, 225–240 (the
  algebraic moment map and Birch's theorem).
-/

public section

noncomputable section

open Filter Set Topology Finset
open scoped ENNReal

namespace TauCeti

variable {S : Type*} [Fintype S]

/-! ### The polytope -/

variable (S) in
/-- The **separation polytope**: the vectors `x : S → ℝ` with `∑ i, x i = 0` and
`∑ i, |x i| ≤ 2`. For at least two indices it is the root polytope of type `A`, the convex hull
of the roots `e i - e j` for `i ≠ j`; for at most one index it is the single point `0`, while
there are no roots. For three indices it is the hexagon `|x i| ≤ 1`
(`TauCeti.mem_separationPolytope_iff_forall_abs_le_one`), and it is the image of the extended
separation matrices on `S` under `TauCeti.separationPolytopeMap`. -/
def separationPolytope : Set (S → ℝ) := {x | ∑ i, x i = 0 ∧ ∑ i, |x i| ≤ 2}

@[simp]
theorem mem_separationPolytope_iff {x : S → ℝ} :
    x ∈ separationPolytope S ↔ ∑ i, x i = 0 ∧ ∑ i, |x i| ≤ 2 :=
  Iff.rfl

/-- **For at most three indices the separation polytope is the hexagon** `|x i| ≤ 1` in the plane
`∑ i, x i = 0`. -/
theorem mem_separationPolytope_iff_forall_abs_le_one (hS : Fintype.card S ≤ 3) {x : S → ℝ} :
    x ∈ separationPolytope S ↔ ∑ i, x i = 0 ∧ ∀ i, |x i| ≤ 1 := by
  classical
  -- Three numbers with sum zero have at most one positive or at most one negative term, and the
  -- positive and the negative terms each add up to half of `∑ i, |x i|`.
  refine ⟨fun ⟨h₀, h₂⟩ ↦ ⟨h₀, fun i ↦ ?_⟩, fun ⟨h₀, h₁⟩ ↦ ⟨h₀, ?_⟩⟩
  · -- `x i` is minus the sum of the other terms, so `2 |x i| ≤ ∑ j, |x j|`.
    have hi : x i = -∑ j ∈ univ.erase i, x j := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i)] at h₀
      linarith
    have habs : |x i| ≤ ∑ j ∈ univ.erase i, |x j| := by
      rw [hi, abs_neg]
      exact abs_sum_le_sum_abs _ _
    rw [← Finset.add_sum_erase _ _ (mem_univ i)] at h₂
    linarith
  · set P := univ.filter fun j ↦ 0 < x j
    set N := univ.filter fun j ↦ x j < 0
    have hPabs : ∑ j ∈ P, x j + ∑ j ∈ P, x j = ∑ j, |x j| := by
      rw [← two_nsmul]
      exact Finset.two_nsmul_sum_filter_eq_sum_abs univ x h₀ (fun _ _ h ↦ h.le)
        fun _ _ h ↦ not_lt.1 h
    have hNabs : ∑ j ∈ N, -x j + ∑ j ∈ N, -x j = ∑ j, |x j| := by
      rw [← two_nsmul]
      simpa only [abs_neg] using Finset.two_nsmul_sum_filter_eq_sum_abs univ (fun j ↦ -x j)
        (by rw [Finset.sum_neg_distrib, h₀, neg_zero]) (fun _ _ h ↦ (neg_pos.2 h).le)
        fun _ _ h ↦ neg_nonpos.2 (not_lt.1 h)
    have hcard : P.card ≤ 1 ∨ N.card ≤ 1 := by
      have := (Finset.card_union_of_disjoint (s := P) (t := N)
        (Finset.disjoint_filter.2 fun j _ h h' ↦ (h.trans h').false)).symm.le.trans
        ((Finset.card_le_univ _).trans hS)
      omega
    have hP : ∑ j ∈ P, x j ≤ P.card := by
      simpa using Finset.sum_le_card_nsmul P x 1 fun j _ ↦ (le_abs_self _).trans (h₁ j)
    have hN : ∑ j ∈ N, -x j ≤ N.card := by
      simpa using Finset.sum_le_card_nsmul N (fun j ↦ -x j) 1 fun j _ ↦
        (neg_le_abs _).trans (h₁ j)
    rcases hcard with hc | hc
    · have : (P.card : ℝ) ≤ 1 := by exact_mod_cast hc
      linarith
    · have : (N.card : ℝ) ≤ 1 := by exact_mod_cast hc
      linarith

/-! ### The weights of the leading and the last block -/

/-- The weight `(∑ j, exp (D j i))⁻¹` of `i` in the leading block. -/
private def headWeight (D : S → S → EReal) (i : S) : ℝ≥0∞ := (∑ j, EReal.exp (D j i))⁻¹

/-- The weight `(∑ j, exp (D i j))⁻¹` of `i` in the last block. -/
private def tailWeight (D : S → S → EReal) (i : S) : ℝ≥0∞ := (∑ j, EReal.exp (D i j))⁻¹

private theorem tailWeight_eq_headWeight (D : S → S → EReal) (i : S) :
    tailWeight D i = headWeight (fun a b ↦ D b a) i :=
  rfl

private theorem continuous_headWeight (i : S) :
    Continuous fun D : S → S → EReal ↦ headWeight D i :=
  (continuous_finsetSum _ fun j _ ↦
    EReal.expHomeomorph.continuous.comp (continuous_apply_apply j i)).inv

private theorem continuous_tailWeight (i : S) :
    Continuous fun D : S → S → EReal ↦ tailWeight D i := by
  simp_rw [tailWeight_eq_headWeight]
  exact (continuous_headWeight i).comp (f := fun D : S → S → EReal ↦ fun a b ↦ D b a)
    (continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_apply_apply b a)

private theorem headWeight_separationMatrix (τ : S → ℝ) (i : S) :
    headWeight (separationMatrix τ) i = ENNReal.ofReal (softmax τ i) := by
  have hpos : 0 < ∑ j, Real.exp (τ j - τ i) := univ.sum_exp_pos ⟨i, mem_univ i⟩ _
  have hsm : softmax τ i = (∑ j, Real.exp (τ j - τ i))⁻¹ := by
    rw [softmax_apply]
    simp_rw [Real.exp_sub, ← Finset.sum_div]
    rw [inv_div]
  rw [headWeight, hsm, ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  simp only [separationMatrix_apply, EReal.exp_coe]

private theorem tailWeight_separationMatrix (τ : S → ℝ) (i : S) :
    tailWeight (separationMatrix τ) i = ENNReal.ofReal (softmax (-τ) i) := by
  rw [tailWeight_eq_headWeight, ← headWeight_separationMatrix]
  congr 1
  funext a b
  simp only [separationMatrix_apply, Pi.neg_apply, neg_sub_neg]

namespace IsSeparationMatrix

variable {D : S → S → EReal} (hD : IsSeparationMatrix D)
include hD

private theorem one_le_sum_exp (i : S) : 1 ≤ ∑ j, EReal.exp (D j i) := by
  simpa [hD.apply_self] using
    Finset.single_le_sum (f := fun j ↦ EReal.exp (D j i)) (fun _ _ ↦ zero_le) (mem_univ i)

private theorem headWeight_le_one (i : S) : headWeight D i ≤ 1 :=
  ENNReal.inv_le_one.2 (hD.one_le_sum_exp i)

private theorem headWeight_ne_top (i : S) : headWeight D i ≠ ∞ :=
  ((hD.headWeight_le_one i).trans_lt ENNReal.one_lt_top).ne

omit hD in
private theorem headWeight_eq_zero_iff {i : S} : headWeight D i = 0 ↔ ∃ j, D j i = ⊤ := by
  simp [headWeight]

private theorem tailWeight_le_one (i : S) : tailWeight D i ≤ 1 :=
  hD.transpose.headWeight_le_one i

private theorem tailWeight_ne_top (i : S) : tailWeight D i ≠ ∞ :=
  hD.transpose.headWeight_ne_top i

omit hD in
private theorem tailWeight_eq_zero_iff {i : S} : tailWeight D i = 0 ↔ ∃ j, D i j = ⊤ :=
  headWeight_eq_zero_iff (D := fun a b ↦ D b a)

omit hD in
/-- The weights of the leading block sum to one, on the separation matrices by the softmax and on
their closure by continuity. -/
private theorem sum_headWeight_eq_one [Nonempty S] :
    {D : S → S → EReal | IsSeparationMatrix D} ⊆ {D | ∑ i, headWeight D i = 1} := by
  rw [← closure_range_separationMatrix]
  refine closure_minimal ?_
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_headWeight i) continuous_const)
  rintro _ ⟨τ, rfl⟩
  simp only [mem_ofPred_eq, headWeight_separationMatrix]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (softmax_pos τ i).le, sum_softmax,
    ENNReal.ofReal_one]

private theorem sum_toReal_headWeight [Nonempty S] : ∑ i, (headWeight D i).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun i _ ↦ hD.headWeight_ne_top i, sum_headWeight_eq_one hD,
    ENNReal.toReal_one]

private theorem sum_toReal_tailWeight [Nonempty S] : ∑ i, (tailWeight D i).toReal = 1 :=
  hD.transpose.sum_toReal_headWeight

private theorem sum_toReal_headWeight_add_tailWeight [Nonempty S] :
    ∑ i, ((headWeight D i).toReal + (tailWeight D i).toReal) = 2 := by
  rw [Finset.sum_add_distrib, hD.sum_toReal_headWeight, hD.sum_toReal_tailWeight]
  norm_num

/-- If some entry is infinite, no index lies both in the leading and in the last block: an index
at a finite separation from all others would put all indices at finite separations. -/
private theorem headWeight_eq_zero_or_tailWeight_eq_zero (h : ∃ k l, D k l = ⊤) (i : S) :
    headWeight D i = 0 ∨ tailWeight D i = 0 := by
  by_contra! hne
  obtain ⟨hh, ht⟩ := hne
  rw [Ne, headWeight_eq_zero_iff, not_exists] at hh
  rw [Ne, tailWeight_eq_zero_iff, not_exists] at ht
  obtain ⟨k, l, hkl⟩ := h
  have hki : D k i ≠ ⊥ := fun h ↦ ht k (hD.apply_eq_bot_iff.1 h)
  have hil : D i l ≠ ⊥ := fun h ↦ hh l (hD.apply_eq_bot_iff.1 h)
  rw [hD.apply_add k i l (.inl (hh k)) (.inr (ht l))] at hkl
  have hfin : D k i + D i l = ((D k i).toReal + (D i l).toReal : ℝ) := by
    rw [EReal.coe_add, EReal.coe_toReal (hh k) hki, EReal.coe_toReal (ht l) hil]
  exact EReal.coe_ne_top _ (hfin ▸ hkl)

/-- Two indices of the leading block are at the finite separation given by their weights. -/
private theorem exp_apply_eq_headWeight_mul_inv {i j : S} (hi : headWeight D i ≠ 0)
    (hj : headWeight D j ≠ 0) : EReal.exp (D i j) = headWeight D i * (headWeight D j)⁻¹ := by
  have hi' : ∀ k, D k i ≠ ⊤ := fun k hk ↦ hi (headWeight_eq_zero_iff.2 ⟨k, hk⟩)
  have hj' : ∀ k, D k j ≠ ⊤ := fun k hk ↦ hj (headWeight_eq_zero_iff.2 ⟨k, hk⟩)
  have hsum : (headWeight D j)⁻¹ = (headWeight D i)⁻¹ * EReal.exp (D i j) := by
    simp only [headWeight, inv_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hD.apply_add k i j (.inl (hi' k)) (.inr (hj' i)), EReal.exp_add]
  rw [hsum, ← mul_assoc, ENNReal.mul_inv_cancel hi (hD.headWeight_ne_top i), one_mul]

private theorem apply_eq_top_of_headWeight {i j : S} (hi : headWeight D i ≠ 0)
    (hj : headWeight D j = 0) : D i j = ⊤ := by
  rw [Ne, headWeight_eq_zero_iff, not_exists] at hi
  obtain ⟨k, hk⟩ := headWeight_eq_zero_iff.1 hj
  exact hD.apply_eq_top_of_ne_bot_of_eq_top (fun h ↦ hi k (hD.apply_eq_bot_iff.1 h)) hk

private theorem apply_eq_top_of_tailWeight {i j : S} (hi : tailWeight D i = 0)
    (hj : tailWeight D j ≠ 0) : D i j = ⊤ :=
  hD.transpose.apply_eq_top_of_headWeight hj hi

end IsSeparationMatrix

/-! ### The map -/

/-- The **separation polytope map**: the matrix `D : S → S → EReal` goes to the difference of the
weights `(∑ j, exp (D j i))⁻¹` and `(∑ j, exp (D i j))⁻¹`, computed in `ℝ≥0∞`. On the separation
matrix of a family `τ` it is `softmax τ - softmax (-τ)`
(`TauCeti.separationPolytopeMap_separationMatrix`), and for at most three indices it is a
homeomorphism from the extended separation matrices onto `TauCeti.separationPolytope S`
(`TauCeti.isSeparationMatrixHomeomorphSeparationPolytope`). -/
def separationPolytopeMap (D : S → S → EReal) : S → ℝ := fun i ↦
  ((∑ j, EReal.exp (D j i))⁻¹).toReal - ((∑ j, EReal.exp (D i j))⁻¹).toReal

/-- The defining formula of the map, with the weights computed in `ℝ≥0∞`. -/
theorem separationPolytopeMap_apply (D : S → S → EReal) (i : S) :
    separationPolytopeMap D i =
      ((∑ j, EReal.exp (D j i))⁻¹).toReal - ((∑ j, EReal.exp (D i j))⁻¹).toReal :=
  (rfl)

private theorem separationPolytopeMap_eq (D : S → S → EReal) (i : S) :
    separationPolytopeMap D i = (headWeight D i).toReal - (tailWeight D i).toReal :=
  rfl

/-- On a separation matrix the map is `softmax τ - softmax (-τ)`, the gradient of
`τ ↦ log ∑ exp (τ j) + log ∑ exp (-τ j)`. -/
@[simp]
theorem separationPolytopeMap_separationMatrix (τ : S → ℝ) :
    separationPolytopeMap (separationMatrix τ) = softmax τ - softmax (-τ) := by
  funext i
  rw [separationPolytopeMap_eq, headWeight_separationMatrix, tailWeight_separationMatrix,
    ENNReal.toReal_ofReal (softmax_pos _ _).le, ENNReal.toReal_ofReal (softmax_pos _ _).le,
    Pi.sub_apply]

/-- Transposing a matrix, which reverses the order of time, negates the map. -/
theorem separationPolytopeMap_transpose (D : S → S → EReal) :
    separationPolytopeMap (fun i j ↦ D j i) = -separationPolytopeMap D := by
  funext i
  simp only [separationPolytopeMap_apply, Pi.neg_apply, neg_sub]

/-- The map is continuous on the extended separation matrices, where both weights are at most
one. -/
theorem continuousOn_separationPolytopeMap :
    ContinuousOn separationPolytopeMap {D : S → S → EReal | IsSeparationMatrix D} := by
  refine continuousOn_pi.2 fun i ↦ ?_
  simp only [separationPolytopeMap_eq]
  exact (ENNReal.continuousOn_toReal.comp (continuous_headWeight i).continuousOn
      fun D hD ↦ IsSeparationMatrix.headWeight_ne_top hD i).sub
    (ENNReal.continuousOn_toReal.comp (continuous_tailWeight i).continuousOn
      fun D hD ↦ IsSeparationMatrix.tailWeight_ne_top hD i)

namespace IsSeparationMatrix

variable {D : S → S → EReal} (hD : IsSeparationMatrix D)
include hD

/-- The map sends the extended separation matrices into the separation polytope. -/
theorem separationPolytopeMap_mem : separationPolytopeMap D ∈ separationPolytope S := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [separationPolytope]
  refine ⟨?_, ?_⟩
  · simp [separationPolytopeMap_eq, Finset.sum_sub_distrib, hD.sum_toReal_headWeight,
      hD.sum_toReal_tailWeight]
  · calc ∑ i, |separationPolytopeMap D i|
        ≤ ∑ i, ((headWeight D i).toReal + (tailWeight D i).toReal) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [separationPolytopeMap_eq]
            have := (headWeight D i).toReal_nonneg
            have := (tailWeight D i).toReal_nonneg
            exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      _ = 2 := hD.sum_toReal_headWeight_add_tailWeight

/-- **The interior part of the polytope** is the image of the separation matrices: the value of
the map satisfies `∑ i, |x i| < 2` exactly when every entry of `D` is finite. -/
theorem sum_abs_separationPolytopeMap_lt_two_iff :
    ∑ i, |separationPolytopeMap D i| < 2 ↔ ∀ i j, D i j ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- If some entry is infinite, the two weights have disjoint supports and `∑ i, |x i| = 2`.
    by_contra! hinf
    have : Nonempty S := ⟨hinf.choose⟩
    refine h.ne ?_
    rw [← hD.sum_toReal_headWeight_add_tailWeight]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [separationPolytopeMap_eq]
    rcases hD.headWeight_eq_zero_or_tailWeight_eq_zero hinf i with h0 | h0 <;> simp [h0]
  · rcases isEmpty_or_nonempty S with hS | hS
    · simp
    have hh (i : S) : 0 < (headWeight D i).toReal :=
      ENNReal.toReal_pos (by simpa [headWeight_eq_zero_iff] using fun j ↦ h j i)
        (hD.headWeight_ne_top i)
    have ht (i : S) : 0 < (tailWeight D i).toReal :=
      ENNReal.toReal_pos (by simpa [tailWeight_eq_zero_iff] using h i)
        (hD.tailWeight_ne_top i)
    calc ∑ i, |separationPolytopeMap D i|
        < ∑ i, ((headWeight D i).toReal + (tailWeight D i).toReal) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
            rw [separationPolytopeMap_eq]
            exact abs_sub_lt_iff.2 ⟨by linarith [ht i], by linarith [hh i]⟩
      _ = 2 := hD.sum_toReal_headWeight_add_tailWeight

/-- **The faces `x i = 1` of the polytope**: when `S` has an index other than `i`, the value of
the map at `i` is `1` exactly when `i` is infinitely far ahead of every other index. -/
theorem separationPolytopeMap_apply_eq_one_iff {i : S} (hi : ∃ j, j ≠ i) :
    separationPolytopeMap D i = 1 ↔ ∀ j, j ≠ i → D i j = ⊤ := by
  classical
  have hsplit : ∑ j, EReal.exp (D j i) = 1 + ∑ j ∈ univ.erase i, EReal.exp (D j i) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), hD.apply_self, EReal.exp_zero]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have hh := hD.headWeight_le_one i
    have hh' : (headWeight D i).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using hh)
    have ht : 0 ≤ (tailWeight D i).toReal := ENNReal.toReal_nonneg
    rw [separationPolytopeMap_eq] at h
    have h1 : headWeight D i = 1 := (ENNReal.toReal_eq_one_iff _).1 (by linarith)
    rw [headWeight, ENNReal.inv_eq_one, hsplit] at h1
    have h0 : ∑ j ∈ univ.erase i, EReal.exp (D j i) = 0 := by
      simpa using (ENNReal.add_right_inj ENNReal.one_ne_top).1 (h1.trans (add_zero 1).symm)
    have hj0 := (Finset.sum_eq_zero_iff.1 h0) j (Finset.mem_erase.2 ⟨hj, mem_univ j⟩)
    rw [EReal.exp_eq_zero_iff] at hj0
    exact hD.apply_eq_bot_iff.1 hj0
  · obtain ⟨j₀, hj₀⟩ := hi
    have hhead : headWeight D i = 1 := by
      rw [headWeight, hsplit, Finset.sum_eq_zero fun j hj ↦ ?_, add_zero, inv_one]
      rw [EReal.exp_eq_zero_iff, hD.apply_eq_bot_iff]
      exact h j (Finset.ne_of_mem_erase hj)
    have htail : tailWeight D i = 0 := tailWeight_eq_zero_iff.2 ⟨j₀, h j₀ hj₀⟩
    rw [separationPolytopeMap_eq, hhead, htail]
    simp

/-- The value of the map at `i` is `-1` exactly when `i` is infinitely far behind every other
index, when `S` has an index other than `i`. -/
theorem separationPolytopeMap_apply_eq_neg_one_iff {i : S} (hi : ∃ j, j ≠ i) :
    separationPolytopeMap D i = -1 ↔ ∀ j, j ≠ i → D j i = ⊤ := by
  rw [← hD.transpose.separationPolytopeMap_apply_eq_one_iff hi,
    separationPolytopeMap_transpose, Pi.neg_apply, neg_inj]

/-- Off the separation matrices, the weights of the leading block are the positive part of the
value of the map. -/
private theorem toReal_headWeight_eq_max (h : ∃ k l, D k l = ⊤) (i : S) :
    (headWeight D i).toReal = max (separationPolytopeMap D i) 0 := by
  rw [separationPolytopeMap_eq]
  rcases hD.headWeight_eq_zero_or_tailWeight_eq_zero h i with h0 | h0
  · simp [h0]
  · simp [h0]

private theorem toReal_tailWeight_eq_max (h : ∃ k l, D k l = ⊤) (i : S) :
    (tailWeight D i).toReal = max (-separationPolytopeMap D i) 0 := by
  rw [← Pi.neg_apply, ← separationPolytopeMap_transpose, tailWeight_eq_headWeight]
  exact hD.transpose.toReal_headWeight_eq_max (by obtain ⟨k, l, hkl⟩ := h; exact ⟨l, k, hkl⟩) i

end IsSeparationMatrix

/-! ### The separation matrices -/

/-- **The map is injective on the separation matrices**: two separation matrices with the same
value of `TauCeti.separationPolytopeMap` are equal. -/
theorem separationMatrix_eq_of_separationPolytopeMap_eq {τ τ' : S → ℝ}
    (h : separationPolytopeMap (separationMatrix τ) = separationPolytopeMap (separationMatrix τ')) :
    separationMatrix τ = separationMatrix τ' := by
  -- Pairing the difference of `softmax τ - softmax (-τ)` and `softmax τ' - softmax (-τ')` with
  -- `τ - τ'` writes `0` as a sum of the nonnegative terms `(a - b) (log a - log b)` over the
  -- coordinates of the two softmax pairs. So `softmax τ = softmax τ'`, and `τ - τ'` is constant.
  rcases isEmpty_or_nonempty S with hS | hS
  · exact funext fun i ↦ isEmptyElim i
  simp only [separationPolytopeMap_separationMatrix] at h
  have hpq (i : S) : (softmax τ i - softmax (-τ) i) - (softmax τ' i - softmax (-τ') i) = 0 := by
    have := congrFun h i
    simp only [Pi.sub_apply] at this
    linarith
  -- The pairing of the difference of the values with `τ - τ'`, written with the logarithms of the
  -- softmax coordinates, which differ from `τ` and `-τ` by constants.
  have hterm (i : S) :
      (softmax τ i - softmax τ' i) * (Real.log (softmax τ i) - Real.log (softmax τ' i)) +
        (softmax (-τ) i - softmax (-τ') i) *
          (Real.log (softmax (-τ) i) - Real.log (softmax (-τ') i)) =
        ((softmax τ i - softmax (-τ) i) - (softmax τ' i - softmax (-τ') i)) * (τ i - τ' i) -
          (Real.log (∑ j, Real.exp (τ j)) - Real.log (∑ j, Real.exp (τ' j))) *
            (softmax τ i - softmax τ' i) -
          (Real.log (∑ j, Real.exp ((-τ) j)) - Real.log (∑ j, Real.exp ((-τ') j))) *
            (softmax (-τ) i - softmax (-τ') i) := by
    rw [log_softmax τ, log_softmax τ', log_softmax (-τ), log_softmax (-τ')]
    simp only [Pi.neg_apply]
    ring
  have hzero : ∑ i, ((softmax τ i - softmax τ' i) *
      (Real.log (softmax τ i) - Real.log (softmax τ' i)) +
        (softmax (-τ) i - softmax (-τ') i) *
          (Real.log (softmax (-τ) i) - Real.log (softmax (-τ') i))) = 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [hpq, zero_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_softmax, sub_self,
      mul_zero, Finset.sum_const_zero]
  have hnonneg (i : S) :
      0 ≤ (softmax τ i - softmax τ' i) * (Real.log (softmax τ i) - Real.log (softmax τ' i)) :=
    Real.mul_log_sub_log_nonneg (softmax_pos _ _) (softmax_pos _ _) (mul_self_nonneg _)
  have hnonneg' (i : S) : 0 ≤ (softmax (-τ) i - softmax (-τ') i) *
      (Real.log (softmax (-τ) i) - Real.log (softmax (-τ') i)) :=
    Real.mul_log_sub_log_nonneg (softmax_pos _ _) (softmax_pos _ _) (mul_self_nonneg _)
  have hp (i : S) : softmax τ i = softmax τ' i := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      add_nonneg (hnonneg i) (hnonneg' i)).1 hzero i (mem_univ i)
    exact Real.eq_of_sub_mul_log_sub_log_eq_zero (softmax_pos _ _) (softmax_pos _ _)
      (le_antisymm (by linarith [hnonneg' i]) (hnonneg i))
  have hτ (i : S) :
      τ i - Real.log (∑ j, Real.exp (τ j)) = τ' i - Real.log (∑ j, Real.exp (τ' j)) := by
    rw [← log_softmax, ← log_softmax, hp i]
  funext i j
  simp only [separationMatrix_apply, EReal.coe_eq_coe_iff]
  linarith [hτ i, hτ j]

/-- The function `τ ↦ log ∑ exp (τ j) + log ∑ exp (-τ j) - ∑ j, x j * τ j + (τ i₀)²`. Without the
last term, its critical points are the `τ` with `softmax τ - softmax (-τ) = x`, and for `∑ x = 0`
it is invariant under adding a constant to `τ`. For `∑ x = 0`, the term `(τ i₀)²` makes the
critical points exactly those `τ` with `softmax τ - softmax (-τ) = x` and `τ i₀ = 0`; if moreover
`∑ |x| < 2`, the potential is coercive. -/
private def polytopePotential (x : S → ℝ) (i₀ : S) (τ : S → ℝ) : ℝ :=
  Real.log (∑ j, Real.exp (τ j)) + Real.log (∑ j, Real.exp (-τ j)) - ∑ j, x j * τ j + τ i₀ ^ 2

private theorem continuous_polytopePotential [Nonempty S] (x : S → ℝ) (i₀ : S) :
    Continuous (polytopePotential x i₀) := by
  refine (((Continuous.log ?_ fun τ ↦ (univ.sum_exp_pos univ_nonempty τ).ne').add
    (Continuous.log ?_ fun τ ↦ (univ.sum_exp_pos univ_nonempty (-τ)).ne')).sub ?_).add
    ((continuous_apply i₀).pow 2)
  · exact continuous_finsetSum _ fun j _ ↦ Real.continuous_exp.comp (continuous_apply j)
  · exact continuous_finsetSum _ fun j _ ↦ Real.continuous_exp.comp (continuous_apply j).neg
  · exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- The potential is at least `(1 - ∑ i, |x i| / 2)` times the spread `τ a - τ b` of `τ`, plus
`(τ i₀)²`. -/
private theorem le_polytopePotential [Nonempty S] {x : S → ℝ} (hx : ∑ i, x i = 0) (i₀ : S)
    (τ : S → ℝ) : ∃ a b, (1 - (∑ i, |x i|) / 2) * (τ a - τ b) + τ i₀ ^ 2 ≤
      polytopePotential x i₀ τ ∧ ∀ j, τ b ≤ τ j ∧ τ j ≤ τ a := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image univ τ Finset.univ_nonempty
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image univ τ Finset.univ_nonempty
  refine ⟨a, b, ?_, fun j ↦ ⟨hb j (mem_univ j), ha j (mem_univ j)⟩⟩
  have h₁ : τ a ≤ Real.log (∑ j, Real.exp (τ j)) :=
    (Real.le_log_iff_exp_le (univ.sum_exp_pos univ_nonempty τ)).2 (Finset.single_le_sum
      (f := fun j ↦ Real.exp (τ j)) (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ a))
  have h₂ : -τ b ≤ Real.log (∑ j, Real.exp (-τ j)) :=
    (Real.le_log_iff_exp_le (univ.sum_exp_pos univ_nonempty (-τ))).2 (Finset.single_le_sum
      (f := fun j ↦ Real.exp (-τ j)) (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ b))
  -- The pairing with `x` is at most the mass `∑ j, |x j| / 2` of its positive part times the
  -- spread of `τ`.
  have hhalf : 2 * ∑ j, max (x j) 0 = ∑ j, |x j| := by
    simpa [two_nsmul, two_mul] using Finset.two_nsmul_sum_max_eq_sum_abs univ x hx
  have hc (s : Finset S) : ∑ j ∈ s, x j - ∑ j ∈ s, (0 : S → ℝ) j ≤ (∑ j, |x j|) / 2 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    calc ∑ j ∈ s, x j ≤ ∑ j ∈ s, max (x j) 0 := Finset.sum_le_sum fun j _ ↦ le_max_left _ _
      _ ≤ ∑ j, max (x j) 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          fun j _ _ ↦ le_max_right _ _
      _ = (∑ j, |x j|) / 2 := by linarith
  have h₃ : ∑ j, x j * τ j ≤ (∑ j, |x j|) / 2 * (τ a - τ b) := by
    simpa using sum_sub_mul_le_mul (q := 0) (f := τ) (by simp [hx]) hc
      fun i j ↦ by linarith [ha i (mem_univ i), hb j (mem_univ j)]
  simp only [polytopePotential]
  nlinarith

/-- For `∑ i, |x i| < 2` the potential has a global minimum: its sublevel set at `τ = 0` is
bounded, since there both the spread of `τ` and `τ i₀` are bounded. -/
private theorem exists_isMinOn_polytopePotential [Nonempty S] {x : S → ℝ} (hx : ∑ i, x i = 0)
    (hx₂ : ∑ i, |x i| < 2) (i₀ : S) : ∃ τ, IsMinOn (polytopePotential x i₀) univ τ := by
  set G := polytopePotential x i₀
  have hm1 : (∑ i, |x i|) / 2 < 1 := by linarith
  have hK : Bornology.IsBounded {τ : S → ℝ | G τ ≤ G 0} := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2
      ⟨(G 0 + 1) + G 0 / (1 - (∑ i, |x i|) / 2), fun τ hτ ↦ ?_⟩
    have hτ : G τ ≤ G 0 := hτ
    obtain ⟨a, b, hab, hτab⟩ := le_polytopePotential hx i₀ τ
    have hspread : 0 ≤ τ a - τ b := by linarith [(hτab a).1]
    have hsq : τ i₀ ^ 2 ≤ G 0 := by
      have := mul_nonneg (sub_nonneg.2 hm1.le) hspread
      linarith
    have hspread' : τ a - τ b ≤ G 0 / (1 - (∑ i, |x i|) / 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (τ i₀)]
    have hi₀ : |τ i₀| ≤ G 0 + 1 := by
      nlinarith [sq_abs (τ i₀), abs_nonneg (τ i₀)]
    have hC : 0 ≤ G 0 / (1 - (∑ i, |x i|) / 2) :=
      div_nonneg ((sq_nonneg _).trans hsq) (by linarith)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith [abs_nonneg (τ i₀), hC])]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    have := hτab j
    have := hτab i₀
    constructor <;> cases abs_le.1 hi₀ <;> linarith
  obtain ⟨τ, hτ⟩ := (continuous_polytopePotential x i₀).exists_forall_le_of_isBounded 0 hK
  exact ⟨τ, fun τ' _ ↦ hτ τ'⟩

/-- At a minimum of the potential, `softmax τ - softmax (-τ) = x`. The partial derivatives of the
potential are `softmax τ j - softmax (-τ) j - x j`, plus `2 τ i₀` at `i₀`; the first three sum to
zero over `j`, so all of them vanish together with `τ i₀`. -/
private theorem separationPolytopeMap_eq_of_isMinOn [Nonempty S] {x : S → ℝ}
    (hx : ∑ i, x i = 0) {i₀ : S} {τ : S → ℝ} (hmin : IsMinOn (polytopePotential x i₀) univ τ) :
    separationPolytopeMap (separationMatrix τ) = x := by
  classical
  have h₁ := Finset.univ.hasFDerivAt_log_sum_exp τ
  have h₂ := (Finset.univ.hasFDerivAt_log_sum_exp (-τ)).comp τ (hasFDerivAt_id τ).neg
  let ℓ : (S → ℝ) →L[ℝ] ℝ := ∑ j, x j • ContinuousLinearMap.proj j
  have hℓ : HasFDerivAt (fun τ : S → ℝ ↦ ∑ j, x j * τ j) ℓ τ :=
    ℓ.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [ℓ])
  let P : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i₀
  have h₃ : HasFDerivAt (fun y : S → ℝ ↦ y i₀ ^ 2) (τ i₀ • P + τ i₀ • P) τ :=
    (P.hasFDerivAt.mul P.hasFDerivAt (x := τ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ sq (y i₀))
  have hzero := (hmin.isLocalMin univ_mem).hasFDerivAt_eq_zero
    (f := polytopePotential x i₀) (((h₁.add h₂).sub hℓ).add h₃)
  have hcoord (j : S) : softmax τ j - softmax (-τ) j - x j + 2 * τ i₀ * (if i₀ = j then 1 else 0)
      = 0 := by
    -- The derivative of the potential evaluated on the `j`-th basis vector.
    have heval : Real.exp (τ j) / ∑ k, Real.exp (τ k) - Real.exp (-τ j) / ∑ k, Real.exp (-τ k) -
        x j + ((if i₀ = j then τ i₀ else 0) + if i₀ = j then τ i₀ else 0) = 0 := by
      simpa [ℓ, P, Pi.single_apply, ← sub_eq_add_neg] using
        congrArg (fun L : (S → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hzero
    have hite : ((if i₀ = j then τ i₀ else 0) + if i₀ = j then τ i₀ else 0) =
        2 * τ i₀ * (if i₀ = j then 1 else 0) := by
      split_ifs <;> ring
    rw [softmax_apply, softmax_apply, ← hite]
    simpa only [Pi.neg_apply] using heval
  have hτ₀ : τ i₀ = 0 := by
    have := Finset.sum_eq_zero (s := univ) fun j _ ↦ hcoord j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_softmax, hx,
      ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    linarith
  refine funext fun j ↦ ?_
  have := hcoord j
  rw [hτ₀] at this
  simp only [separationPolytopeMap_separationMatrix, Pi.sub_apply]
  linarith

/-- **The separation matrices reach the interior part of the polytope**: every `x` with
`∑ i, x i = 0` and `∑ i, |x i| < 2` is `softmax τ - softmax (-τ)` for some `τ`. -/
theorem exists_separationPolytopeMap_separationMatrix_eq {x : S → ℝ} (hx : ∑ i, x i = 0)
    (hx₂ : ∑ i, |x i| < 2) : ∃ τ : S → ℝ, separationPolytopeMap (separationMatrix τ) = x := by
  -- Such a `τ` is a critical point of `τ ↦ log ∑ exp (τ j) + log ∑ exp (-τ j) - ∑ j, x j * τ j`,
  -- which bounds `(1 - ∑ i, |x i| / 2)` times the spread of `τ` from below. Adding `(τ i₀)²` for
  -- an index `i₀` makes it grow at infinity, so it has a minimum, where the added term has zero
  -- derivative because the derivatives of the others sum to zero.
  rcases isEmpty_or_nonempty S with hS | ⟨⟨i₀⟩⟩
  · exact ⟨0, funext fun i ↦ isEmptyElim i⟩
  have : Nonempty S := ⟨i₀⟩
  obtain ⟨τ, hτ⟩ := exists_isMinOn_polytopePotential hx hx₂ i₀
  exact ⟨τ, separationPolytopeMap_eq_of_isMinOn hx hτ⟩

/-- **The extended separation matrices map onto the separation polytope**, for any finite set of
indices. -/
theorem image_separationPolytopeMap_setOf_isSeparationMatrix :
    separationPolytopeMap '' {D : S → S → EReal | IsSeparationMatrix D} = separationPolytope S := by
  -- The image is compact and contains the interior part, whose closure is the polytope.
  refine Subset.antisymm (image_subset_iff.2 fun D hD ↦ IsSeparationMatrix.separationPolytopeMap_mem
    hD) fun x hx ↦ ?_
  have hclosed : IsClosed (separationPolytopeMap '' {D : S → S → EReal | IsSeparationMatrix D}) :=
    (isCompact_setOf_isSeparationMatrix.image_of_continuousOn
      continuousOn_separationPolytopeMap).isClosed
  -- The points `t • x`, `0 < t < 1`, lie in the interior part and tend to `x`.
  have htend : Tendsto (fun t : ℝ ↦ t • x) (𝓝[<] 1) (𝓝 x) := by
    have hc : Continuous fun t : ℝ ↦ t • x := continuous_id.smul continuous_const
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine hclosed.mem_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  obtain ⟨τ, hτ⟩ := exists_separationPolytopeMap_separationMatrix_eq (x := t • x)
    (by simp [← Finset.mul_sum, hx.1])
    (by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht.1, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left hx.2 ht.1.le
      linarith [ht.2])
  exact ⟨_, isSeparationMatrix_separationMatrix τ, hτ⟩

/-! ### At most three indices -/

/-- For at most three indices, two distinct indices of an extended separation matrix with an
infinite entry cannot both lie outside the leading and the last block: these blocks are nonempty and
disjoint, which would make four indices. -/
private theorem IsSeparationMatrix.not_forall_weight_eq_zero (hS : Fintype.card S ≤ 3)
    {D : S → S → EReal} (hD : IsSeparationMatrix D) (hinf : ∃ k l, D k l = ⊤) {i j : S}
    (hij : i ≠ j) : ¬(headWeight D i = 0 ∧ headWeight D j = 0 ∧ tailWeight D i = 0 ∧
      tailWeight D j = 0) := by
  classical
  rintro ⟨hi, hj, hi', hj'⟩
  have : Nonempty S := ⟨hinf.choose⟩
  obtain ⟨a, ha⟩ : ∃ a, headWeight D a ≠ 0 := by
    by_contra! h0
    have := IsSeparationMatrix.sum_headWeight_eq_one hD
    simp [h0] at this
  obtain ⟨b, hb⟩ : ∃ b, tailWeight D b ≠ 0 := by
    by_contra! h0
    have := IsSeparationMatrix.sum_headWeight_eq_one hD.transpose
    simp only [mem_ofPred_eq, ← tailWeight_eq_headWeight, h0, Finset.sum_const_zero] at this
    exact zero_ne_one this
  have hab : a ≠ b := by
    rintro rfl
    rcases hD.headWeight_eq_zero_or_tailWeight_eq_zero hinf a with h | h
    · exact ha h
    · exact hb h
  have h4 : ({a, b, i, j} : Finset S).card = 4 := by
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hab, fun h ↦ ha (h ▸ hi), fun h ↦ ha (h ▸ hj)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hb (h ▸ hi'), fun h ↦ hb (h ▸ hj')⟩),
      Finset.card_pair hij]
  have := (Finset.card_le_univ ({a, b, i, j} : Finset S)).trans hS
  omega

/-- For at most three indices, an extended separation matrix with an infinite entry is determined
by its weights: they give the separations within the leading and within the last block, and every
other entry is `⊤` or `⊥` (`TauCeti.IsSeparationMatrix.not_forall_weight_eq_zero`). -/
private theorem eq_of_headWeight_eq_of_tailWeight_eq (hS : Fintype.card S ≤ 3)
    {D D' : S → S → EReal} (hD : IsSeparationMatrix D) (hD' : IsSeparationMatrix D')
    (hinf : ∃ k l, D k l = ⊤) (hh : headWeight D = headWeight D')
    (ht : tailWeight D = tailWeight D') : D = D' := by
  funext i j
  by_cases hij : i = j
  · rw [hij, hD.apply_self, hD'.apply_self]
  by_cases hi : headWeight D i = 0 <;> by_cases hj : headWeight D j = 0
  · by_cases hi' : tailWeight D i = 0 <;> by_cases hj' : tailWeight D j = 0
    · exact (hD.not_forall_weight_eq_zero hS hinf hij ⟨hi, hj, hi', hj'⟩).elim
    · rw [hD.apply_eq_top_of_tailWeight hi' hj',
        hD'.apply_eq_top_of_tailWeight (ht ▸ hi') (ht ▸ hj')]
    · rw [hD.apply_eq_bot_iff.2 (hD.apply_eq_top_of_tailWeight hj' hi'),
        hD'.apply_eq_bot_iff.2 (hD'.apply_eq_top_of_tailWeight (ht ▸ hj') (ht ▸ hi'))]
    · -- Both in the last block.
      have e := hD.transpose.exp_apply_eq_headWeight_mul_inv (i := j) (j := i) hj' hi'
      have e' := hD'.transpose.exp_apply_eq_headWeight_mul_inv (i := j) (j := i)
        (by rwa [← tailWeight_eq_headWeight, ← ht]) (by rwa [← tailWeight_eq_headWeight, ← ht])
      simp only [← tailWeight_eq_headWeight] at e e'
      exact EReal.expHomeomorph.injective (by simp [e, e', ht])
  · rw [hD.apply_eq_bot_iff.2 (hD.apply_eq_top_of_headWeight hj hi),
      hD'.apply_eq_bot_iff.2 (hD'.apply_eq_top_of_headWeight (hh ▸ hj) (hh ▸ hi))]
  · rw [hD.apply_eq_top_of_headWeight hi hj, hD'.apply_eq_top_of_headWeight (hh ▸ hi) (hh ▸ hj)]
  · -- Both in the leading block.
    have e := hD.exp_apply_eq_headWeight_mul_inv hi hj
    have e' := hD'.exp_apply_eq_headWeight_mul_inv (hh ▸ hi) (hh ▸ hj)
    exact EReal.expHomeomorph.injective (by simp [e, e', hh])

/-- **For at most three indices the map is injective on the extended separation matrices.** -/
theorem injOn_separationPolytopeMap (hS : Fintype.card S ≤ 3) :
    InjOn separationPolytopeMap {D : S → S → EReal | IsSeparationMatrix D} := by
  intro D hD D' hD' hx
  have hfin := hD.sum_abs_separationPolytopeMap_lt_two_iff
  rw [hx, hD'.sum_abs_separationPolytopeMap_lt_two_iff] at hfin
  by_cases h : ∀ i j, D i j ≠ ⊤
  · obtain ⟨τ, rfl⟩ := mem_range_separationMatrix_iff.2 ⟨hD, h⟩
    obtain ⟨τ', rfl⟩ := mem_range_separationMatrix_iff.2 ⟨hD', hfin.2 h⟩
    exact separationMatrix_eq_of_separationPolytopeMap_eq hx
  · push Not at h
    have h' : ∃ k l, D' k l = ⊤ := by
      by_contra! h'
      obtain ⟨k, l, hkl⟩ := h
      exact hfin.1 h' k l hkl
    refine eq_of_headWeight_eq_of_tailWeight_eq hS hD hD' h (funext fun i ↦ ?_)
      (funext fun i ↦ ?_)
    · rw [← ENNReal.toReal_eq_toReal_iff' (hD.headWeight_ne_top i) (hD'.headWeight_ne_top i),
        hD.toReal_headWeight_eq_max h, hD'.toReal_headWeight_eq_max h', hx]
    · rw [← ENNReal.toReal_eq_toReal_iff' (hD.tailWeight_ne_top i) (hD'.tailWeight_ne_top i),
        hD.toReal_tailWeight_eq_max h, hD'.toReal_tailWeight_eq_max h', hx]

/-- **For at most three indices the extended separation matrices are homeomorphic to the
separation polytope**, by `TauCeti.separationPolytopeMap`: a point for one index, a segment for
two and a hexagon for three. -/
def isSeparationMatrixHomeomorphSeparationPolytope (hS : Fintype.card S ≤ 3) :
    {D : S → S → EReal // IsSeparationMatrix D} ≃ₜ separationPolytope S :=
  haveI : CompactSpace {D : S → S → EReal // IsSeparationMatrix D} :=
    isCompact_iff_compactSpace.1 isCompact_setOf_isSeparationMatrix
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun D ↦ (⟨separationPolytopeMap D.val, D.property.separationPolytopeMap_mem⟩ :
        separationPolytope S))
      ⟨fun D D' h ↦ Subtype.ext (injOn_separationPolytopeMap hS D.property D'.property
          (congrArg Subtype.val h)),
        fun x ↦ by
          have hx : (x : S → ℝ) ∈
              separationPolytopeMap '' {D : S → S → EReal | IsSeparationMatrix D} := by
            rw [image_separationPolytopeMap_setOf_isSeparationMatrix]
            exact x.property
          obtain ⟨D, hD, hDx⟩ := hx
          exact ⟨⟨D, hD⟩, Subtype.ext hDx⟩⟩)
    ((continuousOn_iff_continuous_domRestrict.1 continuousOn_separationPolytopeMap).subtype_mk
      fun D ↦ D.property.separationPolytopeMap_mem)

@[simp]
theorem isSeparationMatrixHomeomorphSeparationPolytope_apply_coe (hS : Fintype.card S ≤ 3)
    (D : {D : S → S → EReal // IsSeparationMatrix D}) :
    (isSeparationMatrixHomeomorphSeparationPolytope hS D : S → ℝ) =
      separationPolytopeMap D.val :=
  (rfl)

end TauCeti
