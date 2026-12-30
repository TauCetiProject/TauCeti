/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Matrix.EuclideanLin.QuadraticForm
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.LinearAlgebra.Matrix.PosDef.CauchySchwarz
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# The shape of Fieller's confidence set for a ratio

For an observation `y = (y₀, y₁)`, a matrix `V` and a threshold `c`, Fieller's set
`y.fiellerSet V c` is the set of the real `r` with
`(y₀ - r y₁)² ≤ c (V₀₀ - 2 r V₀₁ + r² V₁₁)`. For `V` positive definite, `s ≠ 0` and
`c = q² s²`, where `s²` is the variance estimate and `s² V` is the estimated covariance matrix of
`y`, it is the set of the ratios `r` at which the two-sided `t` test of `μ₀ - r μ₁ = 0` with
critical value `|q|` does not reject.

Membership is the quadratic inequality `a r² - 2 b r + e ≤ 0` with `a = y₁² - c V₁₁`,
`b = y₀ y₁ - c V₀₁` and `e = y₀² - c V₀₀`. For `V` positive definite and
`Q = ⟪y, V⁻¹ y⟫`, the reduced discriminant `b² - a e` is `c det V (Q - c)`, the coordinate bound
`Matrix.PosDef.sq_le_dotProduct_mulVec_mul_inv_apply` for `V⁻¹` gives `y₁² ≤ V₁₁ Q`, and the
Cauchy-Schwarz inequality `Matrix.PosDef.dotProduct_sq_le_mul_inv` gives
`(y₀ - r y₁)² ≤ (V₀₀ - 2 r V₀₁ + r² V₁₁) Q`.

## Main definitions

* `EuclideanSpace.fiellerSet`: Fieller's set.

## Main statements

* `Matrix.IsSymm.mem_fiellerSet_iff_inner_sq_le`: for `V` symmetric and `w = (1, -r)`,
  membership of `r` in Fieller's set is `⟪w, y⟫² ≤ c ⟪w, V w⟫`.
* `EuclideanSpace.fiellerSet_eq_setOf_quadratic_nonpos`: Fieller's set is the set where a quadratic
  polynomial in `r` is nonpositive.
* `Matrix.IsHermitian.discrim_fiellerSet_quadratic`: for `V` Hermitian with `det V ≠ 0`, the
  discriminant of this quadratic polynomial is `4 c (Q - c) det V`.
* `Matrix.PosDef.fiellerSet_cases`: for `V` positive definite and `0 < c`, Fieller's set is a closed
  bounded interval with distinct ends if `0 < a`, the union of two disjoint closed half-lines if
  `a < 0` and `c < Q`, one closed half-line if `a = 0` and `c < Q`, and the whole line if
  `Q ≤ c`. The four cases are also stated separately, each with the hypotheses that it uses:
  `Matrix.PosDef.exists_lt_and_fiellerSet_eq_Icc`,
  `Matrix.PosSemidef.exists_lt_and_fiellerSet_eq_Iic_union_Ici`,
  `Matrix.PosDef.exists_fiellerSet_eq_Iic_or_Ici` and `Matrix.PosDef.fiellerSet_eq_univ`.

The source states the cases `0 < a`, `a < 0 < Q - c` and `Q ≤ c`. The case `a = 0` and
`c < Q` is not in the source.

## References

* U. von Luxburg and V. H. Franz, *A geometric approach to confidence sets for ratios: Fieller's
  theorem, generalizations, and bootstrap*, arXiv:0711.0198v1 (2007), Definition 2.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace TauCeti

/-- Fieller's set for the observation `y = (y₀, y₁)`, the matrix `V` and the threshold `c`: the
real `r` with `(y₀ - r y₁)² ≤ c (V₀₀ - 2 r V₀₁ + r² V₁₁)`. -/
def _root_.EuclideanSpace.fiellerSet (y : EuclideanSpace ℝ (Fin 2))
    (V : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) : Set ℝ :=
  {r | (y 0 - r * y 1) ^ 2 ≤ c * (V 0 0 - 2 * r * V 0 1 + r ^ 2 * V 1 1)}

/-- Fieller's set unfolded. -/
theorem _root_.EuclideanSpace.fiellerSet_def (y : EuclideanSpace ℝ (Fin 2))
    (V : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    y.fiellerSet V c = {r | (y 0 - r * y 1) ^ 2 ≤ c * (V 0 0 - 2 * r * V 0 1 + r ^ 2 * V 1 1)} :=
  (rfl)

/-- Membership in Fieller's set is its defining inequality. -/
@[simp]
theorem mem_fiellerSet {y : EuclideanSpace ℝ (Fin 2)} {V : Matrix (Fin 2) (Fin 2) ℝ} {c r : ℝ} :
    r ∈ y.fiellerSet V c ↔ (y 0 - r * y 1) ^ 2 ≤ c * (V 0 0 - 2 * r * V 0 1 + r ^ 2 * V 1 1) :=
  Iff.rfl

/-- For `V` symmetric, `r` is in Fieller's set if and only if the projection `⟪w, y⟫` of the
observation on `w = (1, -r)` satisfies `⟪w, y⟫² ≤ c ⟪w, V w⟫`. -/
theorem _root_.Matrix.IsSymm.mem_fiellerSet_iff_inner_sq_le {y : EuclideanSpace ℝ (Fin 2)}
    {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.IsSymm) {c r : ℝ} :
    r ∈ y.fiellerSet V c ↔
      ⟪!₂[1, -r], y⟫ ^ 2 ≤ c * ⟪!₂[1, -r], V.toEuclideanLin !₂[1, -r]⟫ := by
  have hy : ⟪!₂[1, -r], y⟫ = y 0 - r * y 1 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
      star_trivial]
    ring
  have hw : ⟪!₂[1, -r], V.toEuclideanLin !₂[1, -r]⟫ =
      V 0 0 - 2 * r * V 0 1 + r ^ 2 * V 1 1 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.ofLp_toLpLin,
      Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.star_apply, star_trivial, hV.apply 0 1]
    ring
  rw [mem_fiellerSet, hy, hw]

/-- Fieller's set is the set where the quadratic polynomial
`(y₁² - c V₁₁) r² - 2 (y₀ y₁ - c V₀₁) r + (y₀² - c V₀₀)` is nonpositive. -/
theorem _root_.EuclideanSpace.fiellerSet_eq_setOf_quadratic_nonpos (y : EuclideanSpace ℝ (Fin 2))
    (V : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    y.fiellerSet V c = {r | (y 1 ^ 2 - c * V 1 1) * (r * r) + -2 * (y 0 * y 1 - c * V 0 1) * r +
      (y 0 ^ 2 - c * V 0 0) ≤ 0} := by
  ext r
  rw [mem_fiellerSet, Set.mem_ofPred_eq, ← sub_nonpos]
  apply iff_of_eq
  congr 1
  ring

/-- For `V` Hermitian with `det V ≠ 0` and `Q = ⟪y, V⁻¹ y⟫`, the discriminant of the quadratic
polynomial `(y₁² - c V₁₁) r² - 2 (y₀ y₁ - c V₀₁) r + (y₀² - c V₀₀)` is `4 c (Q - c) det V`. -/
theorem _root_.Matrix.IsHermitian.discrim_fiellerSet_quadratic {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V.IsHermitian) (hd : V.det ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    discrim (y 1 ^ 2 - c * V 1 1) (-2 * (y 0 * y 1 - c * V 0 1)) (y 0 ^ 2 - c * V 0 0) =
      4 * c * ((⟪y, (V⁻¹).toEuclideanLin y⟫ - c) * V.det) := by
  rw [discrim, sub_mul, hV.inner_inv_toEuclideanLin_mul_det_fin_two hd, hV.isSymm.det_fin_two]
  ring

/-- For `V` positive definite, `0 < c` and `0 < y₁² - c V₁₁`, Fieller's set is a closed bounded
interval with distinct ends. -/
theorem _root_.Matrix.PosDef.exists_lt_and_fiellerSet_eq_Icc {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V.PosDef) (y : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c)
    (ha : 0 < y 1 ^ 2 - c * V 1 1) :
    ∃ l₁ l₂, l₁ < l₂ ∧ y.fiellerSet V c = Set.Icc l₁ l₂ := by
  -- The coordinate bound for `V⁻¹`: `y₁² ≤ Q V₁₁`, so `c V₁₁ < Q V₁₁`.
  have hQ : c < ⟪y, (V⁻¹).toEuclideanLin y⟫ := by
    have h := hV.inv.sq_le_dotProduct_mulVec_mul_inv_apply y.ofLp 1
    rw [Matrix.nonsing_inv_nonsing_inv V hV.det_pos.ne'.isUnit] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
      dotProduct_comm]
    exact lt_of_mul_lt_mul_right ((sub_pos.1 ha).trans_le h) (hV.diag_pos (i := 1)).le
  have hD : 0 < discrim (y 1 ^ 2 - c * V 1 1) (-2 * (y 0 * y 1 - c * V 0 1))
      (y 0 ^ 2 - c * V 0 0) := by
    rw [hV.isHermitian.discrim_fiellerSet_quadratic hV.det_pos.ne']
    exact mul_pos (mul_pos four_pos hc) (mul_pos (sub_pos.2 hQ) hV.det_pos)
  have h2a : 0 < 2 * (y 1 ^ 2 - c * V 1 1) := by linarith
  exact ⟨_, _, (div_lt_div_iff_of_pos_right h2a).2 (by linarith [Real.sqrt_pos.2 hD]),
    (y.fiellerSet_eq_setOf_quadratic_nonpos V c).trans <| Set.ext
      (quadratic_nonpos_iff_of_pos ha (Real.mul_self_sqrt hD.le).symm (Real.sqrt_nonneg _))⟩

/-- For `V` positive semidefinite, `y₁² - c V₁₁ < 0` and `c < ⟪y, V⁻¹ y⟫`, Fieller's set is the
union of two disjoint closed half-lines. -/
theorem _root_.Matrix.PosSemidef.exists_lt_and_fiellerSet_eq_Iic_union_Ici
    {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef) (y : EuclideanSpace ℝ (Fin 2)) {c : ℝ}
    (ha : y 1 ^ 2 - c * V 1 1 < 0) (hQ : c < ⟪y, (V⁻¹).toEuclideanLin y⟫) :
    ∃ l₁ l₂, l₁ < l₂ ∧ y.fiellerSet V c = Set.Iic l₁ ∪ Set.Ici l₂ := by
  -- A singular `V` gives `Q = 0`, so `c < 0` and `0 ≤ y₁² - c V₁₁`.
  have hV' : V.PosDef := hV.posDef_iff_det_ne_zero.2 fun hdet ↦ by
    rw [Matrix.inner_inv_toEuclideanLin_fin_two, hdet, div_zero] at hQ
    nlinarith [sq_nonneg (y 1), hV.diag_nonneg (i := 1)]
  have hc : 0 < c := by nlinarith [sq_nonneg (y 1), hV'.diag_pos (i := 1)]
  have hD : 0 < discrim (y 1 ^ 2 - c * V 1 1) (-2 * (y 0 * y 1 - c * V 0 1))
      (y 0 ^ 2 - c * V 0 0) := by
    rw [hV'.isHermitian.discrim_fiellerSet_quadratic hV'.det_pos.ne']
    exact mul_pos (mul_pos four_pos hc) (mul_pos (sub_pos.2 hQ) hV'.det_pos)
  have h2a : 2 * (y 1 ^ 2 - c * V 1 1) < 0 := by linarith
  exact ⟨_, _, (div_lt_div_right_of_neg h2a).2 (by linarith [Real.sqrt_pos.2 hD]),
    (y.fiellerSet_eq_setOf_quadratic_nonpos V c).trans <| Set.ext
      (quadratic_nonpos_iff_of_neg ha (Real.mul_self_sqrt hD.le).symm (Real.sqrt_nonneg _))⟩

/-- For `V` positive definite, `c ≠ 0`, `y₁² - c V₁₁ = 0` and `c < ⟪y, V⁻¹ y⟫`, Fieller's set is
a closed half-line. -/
theorem _root_.Matrix.PosDef.exists_fiellerSet_eq_Iic_or_Ici {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V.PosDef) (y : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0)
    (ha : y 1 ^ 2 - c * V 1 1 = 0) (hQ : c < ⟪y, (V⁻¹).toEuclideanLin y⟫) :
    ∃ l, y.fiellerSet V c = Set.Iic l ∨ y.fiellerSet V c = Set.Ici l := by
  have hc' : 0 < c :=
    lt_of_le_of_ne (by nlinarith [sq_nonneg (y 1), hV.diag_pos (i := 1)]) hc.symm
  -- For `a = 0` the reduced discriminant `b² - a e` is `b²`.
  have hb : 0 < (y 0 * y 1 - c * V 0 1) ^ 2 := by
    have h := hV.isHermitian.discrim_fiellerSet_quadratic hV.det_pos.ne' y c
    rw [ha, discrim] at h
    nlinarith [mul_pos hc' (mul_pos (sub_pos.2 hQ) hV.det_pos)]
  have hb0 : y 0 * y 1 - c * V 0 1 ≠ 0 := fun h ↦ by simp [h] at hb
  have hmem (r : ℝ) : r ∈ y.fiellerSet V c ↔
      y 0 ^ 2 - c * V 0 0 ≤ r * (2 * (y 0 * y 1 - c * V 0 1)) := by
    have h0 : r ^ 2 * (y 1 ^ 2 - c * V 1 1) = 0 := by rw [ha, mul_zero]
    rw [mem_fiellerSet]
    constructor <;> intro h <;> linarith
  rcases hb0.lt_or_gt with hneg | hpos
  · refine ⟨(y 0 ^ 2 - c * V 0 0) / (2 * (y 0 * y 1 - c * V 0 1)), Or.inl ?_⟩
    ext r
    rw [hmem, Set.mem_Iic, le_div_iff_of_neg (by linarith)]
  · refine ⟨(y 0 ^ 2 - c * V 0 0) / (2 * (y 0 * y 1 - c * V 0 1)), Or.inr ?_⟩
    ext r
    rw [hmem, Set.mem_Ici, div_le_iff₀ (by linarith)]

/-- For `V` positive definite and `⟪y, V⁻¹ y⟫ ≤ c`, Fieller's set is the whole line. -/
theorem _root_.Matrix.PosDef.fiellerSet_eq_univ {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosDef)
    (y : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hQ : ⟪y, (V⁻¹).toEuclideanLin y⟫ ≤ c) :
    y.fiellerSet V c = Set.univ := by
  refine Set.eq_univ_of_forall fun r ↦ ?_
  have hv := hV.posSemidef.dotProduct_mulVec_nonneg ![1, -r]
  rw [star_trivial] at hv
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
    dotProduct_comm] at hQ
  rw [hV.isHermitian.isSymm.mem_fiellerSet_iff_inner_sq_le,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.ofLp_toLpLin, dotProduct_comm y.ofLp, dotProduct_comm (V.mulVec _)]
  -- Cauchy-Schwarz with `x = (1, -r)`: `(y₀ - r y₁)² ≤ v Q` with `v = V₀₀ - 2 r V₀₁ + r² V₁₁`.
  calc (![1, -r] ⬝ᵥ y.ofLp) ^ 2
      ≤ (![1, -r] ⬝ᵥ V.mulVec ![1, -r]) * (y.ofLp ⬝ᵥ V⁻¹.mulVec y.ofLp) :=
        hV.dotProduct_sq_le_mul_inv ![1, -r] y.ofLp
    _ ≤ c * (![1, -r] ⬝ᵥ V.mulVec ![1, -r]) := by
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left hQ hv

/-- **The shape of Fieller's set.** For `V` positive definite and `0 < c`, write
`a = y₁² - c V₁₁` and `Q = ⟪y, V⁻¹ y⟫`. If `0 < a`, the set is a closed bounded interval with
distinct ends; if `a < 0` and `c < Q`, it is the union of two disjoint closed half-lines; if
`a = 0` and `c < Q`, it is one closed half-line; if `Q ≤ c`, it is the whole line. -/
theorem _root_.Matrix.PosDef.fiellerSet_cases {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosDef)
    (y : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c) :
    (0 < y 1 ^ 2 - c * V 1 1 →
        ∃ l₁ l₂, l₁ < l₂ ∧ y.fiellerSet V c = Set.Icc l₁ l₂) ∧
      (y 1 ^ 2 - c * V 1 1 < 0 → c < ⟪y, (V⁻¹).toEuclideanLin y⟫ →
        ∃ l₁ l₂, l₁ < l₂ ∧ y.fiellerSet V c = Set.Iic l₁ ∪ Set.Ici l₂) ∧
      (y 1 ^ 2 - c * V 1 1 = 0 → c < ⟪y, (V⁻¹).toEuclideanLin y⟫ →
        ∃ l, y.fiellerSet V c = Set.Iic l ∨ y.fiellerSet V c = Set.Ici l) ∧
      (⟪y, (V⁻¹).toEuclideanLin y⟫ ≤ c → y.fiellerSet V c = Set.univ) :=
  ⟨hV.exists_lt_and_fiellerSet_eq_Icc y hc,
    hV.posSemidef.exists_lt_and_fiellerSet_eq_Iic_union_Ici y,
    hV.exists_fiellerSet_eq_Iic_or_Ici y hc.ne', hV.fiellerSet_eq_univ y⟩

/-! ### Examples for `V = [[2, 1], [1, 1]]` -/

example : ⟪!₂[3, 4], ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin !₂[3, 4]⟫ =
    (17 : ℝ) := by
  rw [Matrix.inner_inv_toEuclideanLin_fin_two, Matrix.det_fin_two]
  norm_num

example : EuclideanSpace.fiellerSet !₂[3, 4] !![2, 1; 1, 1] 1 = Set.Icc (7 / 15) 1 := by
  ext r
  simp only [mem_fiellerSet, Set.mem_Icc, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)]

example : EuclideanSpace.fiellerSet !₂[3, 1] !![2, 1; 1, 1] 1 = Set.Ici (7 / 4) := by
  ext r
  simp only [mem_fiellerSet, Set.mem_Ici, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  constructor <;> intro h <;> nlinarith

example : ⟪!₂[1, 1], ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin !₂[1, 1]⟫ =
    (1 : ℝ) := by
  rw [Matrix.inner_inv_toEuclideanLin_fin_two, Matrix.det_fin_two]
  norm_num

example : ⟪!₂[1 / 2, 1 / 4], ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin
    !₂[1 / 2, 1 / 4]⟫ = (1 / 8 : ℝ) := by
  rw [Matrix.inner_inv_toEuclideanLin_fin_two, Matrix.det_fin_two]
  norm_num

example : EuclideanSpace.fiellerSet !₂[1 / 2, 1 / 4] !![2, 1; 1, 1] 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun r ↦ ?_
  simp only [mem_fiellerSet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one]
  nlinarith [sq_nonneg (r - 14 / 15)]

example : EuclideanSpace.fiellerSet !₂[1, 1] !![2, 1; 1, 1] 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun r ↦ ?_
  simp only [mem_fiellerSet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one]
  nlinarith

/-- At `c = 0` the case `0 < a` gives a single point, so `0 < c` is needed for distinct ends. -/
example : EuclideanSpace.fiellerSet !₂[3, 4] !![2, 1; 1, 1] 0 = {3 / 4} := by
  ext r
  simp only [mem_fiellerSet, Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul]
  constructor
  · intro h
    nlinarith [sq_nonneg (3 - r * 4)]
  · rintro rfl
    norm_num

end TauCeti
