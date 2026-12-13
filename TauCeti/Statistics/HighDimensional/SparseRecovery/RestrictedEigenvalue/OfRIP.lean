/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.RestrictedIsometry
public import TauCeti.Statistics.HighDimensional.SparseRecovery.RestrictedEigenvalue.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.DecreasingBlocks
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Restricted eigenvalues from restricted isometry

If `n^{-1/2} X` has the restricted isometry property of order `37 |S|` with constant `1/2`, then
`X` satisfies the restricted eigenvalue condition on the cone
`C_3(S) = {δ | ‖δ_{Sᶜ}‖₁ ≤ 3 ‖δ_S‖₁}` with constant `κ₀ = ((2/3)(1/√2 - √6/4))² ≈ 0.003989`.
For `S = ∅` the cone is `{0}` and the condition holds trivially, so `S` need not be nonempty.

The proof is the block argument. The coordinates of `δ_{Sᶜ}` are sorted by decreasing absolute
value and cut into blocks `T₁, T₂, …` of `36 |S|` coordinates; `T₀ = S ∪ T₁`. Every coordinate of
a block is at most the average of the preceding block, so on the cone
`∑_{k ≥ 2} ‖δ_{T_k}‖ ≤ ‖δ_{Sᶜ}‖₁ / √(36 |S|) ≤ 3 √|S| ‖δ_S‖ / (6 √|S|) ≤ ‖δ_{T₀}‖ / 2`. Hence
`‖δ‖ ≤ (3/2) ‖δ_{T₀}‖`, and the two restricted isometry bounds, on `δ_{T₀}` (at most `37 |S|`
coordinates) and on each `δ_{T_k}`, give by the triangle inequality
`‖A δ‖ ≥ √(1/2) ‖δ_{T₀}‖ - √(3/2) ∑_{k ≥ 2} ‖δ_{T_k}‖ ≥ (1/√2 - √6/4) ‖δ_{T₀}‖` for
`A = n^{-1/2} X`.

## Main results

* `Matrix.HasRIP.mul_norm_le_norm_toEuclideanLin`: for `A` with the restricted
  isometry property of order `37 |S|` with constant `1/2`,
  `(2/3)(1/√2 - √6/4) ‖δ‖ ≤ ‖A δ‖` on `C_3(S)`.
* `Matrix.hasRestrictedEigenvalue_of_rip`: the restricted eigenvalue condition for `X` from the
  restricted isometry property of `n^{-1/2} X`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Lemma 6.10 and the proof of Thm 6.9 (p. 142), for the block decomposition.
-/

public section

noncomputable section

open Finset EuclideanSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- `δ` is its truncation to `S ∪ B₀` plus the truncations of `δ_{Sᶜ}` to the later blocks
`Bₖ₊₁ = {j | ℓ j = k + 1}`, for a block index `ℓ` with values below `N`. -/
private theorem eq_toLp_indicator_add_sum (δ : EuclideanSpace ℝ ι) (S : Finset ι) {ℓ : ι → ℕ}
    {N : ℕ} (hℓ : ∀ j, ℓ j < N) :
    δ = WithLp.toLp 2 (((S ∪ ({j | ℓ j = 0} : Finset ι) : Finset ι) : Set ι).indicator
        (WithLp.ofLp δ)) +
      ∑ k ∈ range N, WithLp.toLp 2 ((({j | ℓ j = k + 1} : Finset ι) : Set ι).indicator
        (WithLp.ofLp (WithLp.toLp 2 (((Sᶜ : Finset ι) : Set ι).indicator (WithLp.ofLp δ))))) := by
  have hv := EuclideanSpace.sum_toLp_indicator_fiber
    (WithLp.toLp 2 (((Sᶜ : Finset ι) : Set ι).indicator (WithLp.ofLp δ))) (N := N + 1)
    fun j ↦ (hℓ j).trans (Nat.lt_succ_self N)
  rw [sum_range_succ'] at hv
  rw [eq_sub_of_add_eq hv]
  ext j
  by_cases hS : j ∈ S <;> by_cases h0 : ℓ j = 0 <;> simp [hS, h0]

/-- The constant `1/√2 - √6/4` of the block argument is nonnegative. -/
private theorem sqrt_six_div_four_le : √6 / 4 ≤ 1 / √2 := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h12 : √6 * √2 ≤ 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 6]
  rw [le_div_iff₀ h2]
  linarith

/-- The last step of the block argument: if `δ = w + ∑ₖ uₖ` with `√(1 - 1/2) ‖w‖ ≤ ‖A w‖`,
`‖A uₖ‖ ≤ √(1 + 1/2) ‖uₖ‖` and `∑ₖ ‖uₖ‖ ≤ ‖w‖ / 2`, then `(2/3)(1/√2 - √6/4) ‖δ‖ ≤ ‖A δ‖`, by
the triangle inequality, as `√(1 - 1/2) = 1/√2` and `√(1 + 1/2) = 2 (√6/4)`. -/
private theorem mul_norm_le_of_decomp {A : Matrix m ι ℝ} {δ w : EuclideanSpace ℝ ι}
    {u : ℕ → EuclideanSpace ℝ ι} {N : ℕ} (hdec : δ = w + ∑ k ∈ range N, u k)
    (hw : √(1 - 1 / 2) * ‖w‖ ≤ ‖toEuclideanLin A w‖)
    (hu : ∀ k, ‖toEuclideanLin A (u k)‖ ≤ √(1 + 1 / 2) * ‖u k‖)
    (htail : ∑ k ∈ range N, ‖u k‖ ≤ ‖w‖ / 2) :
    2 / 3 * (1 / √2 - √6 / 4) * ‖δ‖ ≤ ‖toEuclideanLin A δ‖ := by
  have h₁ : √(1 - 1 / 2 : ℝ) = 1 / √2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h₂ : √(1 + 1 / 2 : ℝ) = 2 * (√6 / 4) := by
    rw [show (1 : ℝ) + 1 / 2 = 6 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  rw [h₁] at hw
  simp only [h₂] at hu
  have hAw : ‖toEuclideanLin A w‖ ≤
      ‖toEuclideanLin A δ‖ + ∑ k ∈ range N, ‖toEuclideanLin A (u k)‖ := by
    have h : toEuclideanLin A w = toEuclideanLin A δ - ∑ k ∈ range N, toEuclideanLin A (u k) := by
      rw [hdec, map_add, map_sum, add_sub_cancel_right]
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have hD : ‖δ‖ ≤ ‖w‖ + ∑ k ∈ range N, ‖u k‖ := by
    conv_lhs => rw [hdec]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have hAu := sum_le_sum fun k (_ : k ∈ range N) ↦ hu k
  rw [← mul_sum] at hAu
  have hc := sqrt_six_div_four_le
  have hq : 0 ≤ √6 / 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hD (sub_nonneg.2 hc),
    mul_le_mul_of_nonneg_left htail (sub_nonneg.2 hc), mul_le_mul_of_nonneg_left htail hq]

namespace HasRIP

/-- **The block argument.** If `A` has the restricted isometry property of order `37 |S|` with
constant `1/2`, then `(2/3)(1/√2 - √6/4) ‖δ‖ ≤ ‖A δ‖` for every `δ` in the cone
`‖δ_{Sᶜ}‖₁ ≤ 3 ‖δ_S‖₁`. For `S = ∅` the cone is `{0}`. -/
theorem mul_norm_le_norm_toEuclideanLin {A : Matrix m ι ℝ} {S : Finset ι}
    (hA : A.HasRIP (37 * #S) (1 / 2)) {δ : EuclideanSpace ℝ ι}
    (hδ : δ.restrictedL1Norm Sᶜ ≤ 3 * δ.restrictedL1Norm S) :
    2 / 3 * (1 / √2 - √6 / 4) * ‖δ‖ ≤ ‖toEuclideanLin A δ‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [restrictedL1Norm_empty, mul_zero, compl_empty] at hδ
    have h0 := restrictedL1Norm_eq_zero_iff.1 (le_antisymm hδ (restrictedL1Norm_nonneg _ _))
    obtain rfl : δ = 0 := by ext j; simpa using h0 j (mem_univ j)
    simp
  have hS0 := hS.card_pos
  set v : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (((Sᶜ : Finset ι) : Set ι).indicator (WithLp.ofLp δ))
  obtain ⟨ℓ, hcmp, hcard, hfull, hℓ⟩ := v.exists_decreasing_blocks (s := 36 * #S) (by omega)
  set w : EuclideanSpace ℝ ι := WithLp.toLp 2
    (((S ∪ ({j | ℓ j = 0} : Finset ι) : Finset ι) : Set ι).indicator (WithLp.ofLp δ))
  set u : ℕ → EuclideanSpace ℝ ι := fun k ↦
    WithLp.toLp 2 ((({j | ℓ j = k + 1} : Finset ι) : Set ι).indicator (WithLp.ofLp v))
  set N := Fintype.card ι
  have hdec : δ = w + ∑ k ∈ range N, u k := eq_toLp_indicator_add_sum δ S hℓ
  -- The later blocks: `∑ₖ ‖uₖ‖ ≤ ‖δ_S‖ / 2 ≤ ‖w‖ / 2`.
  have hX := v.sum_norm_toLp_indicator_succ_le hcmp hcard hfull N
  have hv1 : v.restrictedL1Norm univ = δ.restrictedL1Norm Sᶜ := by
    rw [restrictedL1Norm_toLp_indicator, univ_inter]
  have hSw : ‖WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp δ))‖ ≤ ‖w‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_toLp_indicator, norm_sq_toLp_indicator]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left fun j _ _ ↦ sq_nonneg _
  have hsq : √((36 * #S : ℕ) : ℝ) = 6 * √(#S : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by norm_num), show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have htail : ∑ k ∈ range N, ‖u k‖ ≤ ‖w‖ / 2 := by
    rw [hv1, hsq, le_div_iff₀ (by positivity)] at hX
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 6 * √(#S : ℝ))
    calc (∑ k ∈ range N, ‖u k‖) * (6 * √(#S : ℝ)) ≤ δ.restrictedL1Norm Sᶜ := hX
      _ ≤ 3 * (√(#S : ℝ) * ‖WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp δ))‖) :=
        hδ.trans (by gcongr; exact δ.restrictedL1Norm_le_sqrt_card_mul_norm_toLp_indicator S)
      _ ≤ 3 * (√(#S : ℝ) * ‖w‖) := by gcongr
      _ = ‖w‖ / 2 * (6 * √(#S : ℝ)) := by ring
  -- The restricted isometry bounds on `w` and on each `uₖ`.
  have hw : √(1 - 1 / 2) * ‖w‖ ≤ ‖toEuclideanLin A w‖ :=
    hA.sqrt_one_sub_mul_norm_le <| (δ.hammingNorm_toLp_indicator_le _).trans
      ((card_union_le _ _).trans (by have := hcard 0; omega))
  have hu (k : ℕ) : ‖toEuclideanLin A (u k)‖ ≤ √(1 + 1 / 2) * ‖u k‖ :=
    hA.norm_le_sqrt_one_add_mul <|
      (v.hammingNorm_toLp_indicator_le _).trans ((hcard (k + 1)).trans (by omega))
  exact mul_norm_le_of_decomp hdec hw hu htail

end HasRIP

/-- **Restricted eigenvalues from restricted isometry.** If `n^{-1/2} X` has the restricted
isometry property of order `37 |S|` with constant `1/2`, then `X` satisfies the
restricted eigenvalue condition on the cone `‖δ_{Sᶜ}‖₁ ≤ 3 ‖δ_S‖₁` with constant
`((2/3)(1/√2 - √6/4))²`. -/
theorem hasRestrictedEigenvalue_of_rip {n : ℕ} (X : Matrix (Fin n) ι ℝ) {S : Finset ι}
    (hX : HasRIP ((√(n : ℝ))⁻¹ • X) (37 * S.card) (1 / 2)) :
    HasRestrictedEigenvalue X S 3 (((2 / 3) * (1 / √2 - √6 / 4)) ^ 2) := by
  rw [hasRestrictedEigenvalue_def]
  intro δ hδ
  have h := hX.mul_norm_le_norm_toEuclideanLin hδ
  have hc : 0 ≤ 2 / 3 * (1 / √2 - √6 / 4) * ‖δ‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 sqrt_six_div_four_le)) (norm_nonneg _)
  have hn : ‖toEuclideanLin ((√(n : ℝ))⁻¹ • X) δ‖ ^ 2 = ‖toEuclideanLin X δ‖ ^ 2 / n := by
    rw [map_smul, LinearMap.smul_apply, TauCeti.norm_inv_sqrt_smul_sq (Nat.cast_nonneg _)]
  calc ((2 / 3) * (1 / √2 - √6 / 4)) ^ 2 * ‖δ‖ ^ 2 = (2 / 3 * (1 / √2 - √6 / 4) * ‖δ‖) ^ 2 := by
        ring
    _ ≤ _ := pow_le_pow_left₀ hc h 2
    _ = _ := hn

end Matrix
