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

The proof is the block argument, first in general form. The coordinates of `v_{Sᶜ}` are sorted
by decreasing absolute value and cut into blocks `T₁, T₂, …` of `t` coordinates; `T₀ = S ∪ T₁`.
Every coordinate of a block is at most the average of the preceding block, so on the cone
`C_L(S) = {v | ‖v_{Sᶜ}‖₁ ≤ L ‖v_S‖₁}` with `|S| ≤ s`,
`√t ∑_{k ≥ 2} ‖v_{T_k}‖ ≤ ‖v_{Sᶜ}‖₁ ≤ L √s ‖v_{T₀}‖`. Restricted isometry of order `s + t` with
constant `δ`, on `v_{T₀}` and on each `v_{T_k}`, gives by the triangle inequality
`‖A v‖ ≥ √(1 - δ) ‖v_{T₀}‖ - √(1 + δ) ∑_{k ≥ 2} ‖v_{T_k}‖`, while
`‖v‖ ≤ ‖v_{T₀}‖ + ∑_{k ≥ 2} ‖v_{T_k}‖`. With `s = |S|`, `t = 36 |S|`, `L = 3` and `δ = 1/2` this
gives the constant `(2/3)(1/√2 - √6/4)` for `A = n^{-1/2} X`.

## Main results

* `Matrix.HasRIP.mul_norm_le_mul_norm_toEuclideanLin`: under restricted isometry of order
  `s + t` with constant `δ`, every `v` in the cone `C_L(S)` with `|S| ≤ s` satisfies
  `(√(1 - δ) √t - L √s √(1 + δ)) ‖v‖ ≤ (√t + L √s) ‖A v‖`.
* `Matrix.HasRIP.hasRestrictedEigenvalue`: the resulting restricted eigenvalue condition for `X`
  on `C_L(S)` when `n^{-1/2} X` has the restricted isometry property.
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

/-- The constant `1/√2 - √6/4` of the block argument is nonnegative. -/
private theorem sqrt_six_div_four_le : √6 / 4 ≤ 1 / √2 := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h12 : √6 * √2 ≤ 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 6]
  rw [le_div_iff₀ h2]
  linarith

/-- With `s = k`, `t = 36 k`, `L = 3` and `δ = 1/2`, the coefficients
`√(1 - δ) √t - L √s √(1 + δ)` and `√t + L √s` of the general block estimate are
`6 √k (1/√2 - √6/4)` and `9 √k`. -/
private theorem block_coefficients (k : ℕ) :
    √(1 - 1 / 2 : ℝ) * √((36 * k : ℕ) : ℝ) - 3 * √(k : ℝ) * √(1 + 1 / 2) =
      6 * √(k : ℝ) * (1 / √2 - √6 / 4) ∧
    √((36 * k : ℕ) : ℝ) + 3 * √(k : ℝ) = 9 * √(k : ℝ) := by
  have h36 : √((36 * k : ℕ) : ℝ) = 6 * √(k : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by norm_num), show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h₁ : √(1 - 1 / 2 : ℝ) = 1 / √2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h₂ : √(1 + 1 / 2 : ℝ) = 2 * (√6 / 4) := by
    rw [show (1 : ℝ) + 1 / 2 = 6 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  rw [h36, h₁, h₂]
  constructor <;> ring

namespace HasRIP

/-- **The block estimate on a cone.** Let `A` have the restricted isometry property of order
`s + t` with constant `δ`, let `S` have at most `s` elements, and let `v` lie in the cone
`‖v_{Sᶜ}‖₁ ≤ L ‖v_S‖₁`. Then `(√(1 - δ) √t - L √s √(1 + δ)) ‖v‖ ≤ (√t + L √s) ‖A v‖`
(compare Foucart–Rauhut, proof of Thm 6.9, for kernel vectors). -/
theorem mul_norm_le_mul_norm_toEuclideanLin {A : Matrix m ι ℝ} {s t : ℕ} {δ : ℝ}
    (hA : A.HasRIP (s + t) δ) {S : Finset ι} (hS : #S ≤ s) {L : ℝ} {v : EuclideanSpace ℝ ι}
    (hv : v.restrictedL1Norm Sᶜ ≤ L * v.restrictedL1Norm S) :
    (√(1 - δ) * √(t : ℝ) - L * √(s : ℝ) * √(1 + δ)) * ‖v‖ ≤
      (√(t : ℝ) + L * √(s : ℝ)) * ‖toEuclideanLin A v‖ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  -- A nonzero vector of the cone has `‖v_S‖₁ > 0`, so `L ≥ 0`.
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((v.restrictedL1Norm_nonneg _).trans hv) (restrictedL1Norm_pos_of_compl_le hv0 hv)
  have hM : 0 ≤ L * √(s : ℝ) := by positivity
  have hP := Real.sqrt_nonneg (1 - δ)
  have hQ := Real.sqrt_nonneg (1 + δ)
  have hZ := norm_nonneg (toEuclideanLin A v)
  have hD := norm_nonneg v
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [CharP.cast_eq_zero, Real.sqrt_zero, mul_zero, zero_sub, zero_add]
    nlinarith [mul_nonneg (mul_nonneg hM hQ) hD, mul_nonneg hM hZ]
  obtain ⟨u, w, hdecomp, hsp0, hsp, hSu, hlater⟩ := v.exists_add_sum_eq_sparse S ht
  set V := ∑ k ∈ range (Fintype.card ι), ‖w k‖
  have hT : 0 < √(t : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 ht)
  -- `√t ∑ₖ ‖wₖ‖ ≤ ‖v_{Sᶜ}‖₁ ≤ L ‖v_S‖₁ ≤ L √s ‖u‖`.
  have hVU : √(t : ℝ) * V ≤ L * √(s : ℝ) * ‖u‖ := by
    have h1 := v.restrictedL1Norm_le_sqrt_card_mul_norm_toLp_indicator S
    have h2 : √(#S : ℝ) ≤ √(s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hS)
    calc √(t : ℝ) * V ≤ L * v.restrictedL1Norm S := hlater.trans hv
      _ ≤ L * (√(s : ℝ) * ‖u‖) := by
          gcongr
          exact h1.trans (mul_le_mul h2 hSu (norm_nonneg _) (Real.sqrt_nonneg _))
      _ = L * √(s : ℝ) * ‖u‖ := by ring
  -- `‖v‖ ≤ ‖u‖ + ∑ₖ ‖wₖ‖`.
  have hnorm : ‖v‖ ≤ ‖u‖ + V := by
    conv_lhs => rw [← hdecomp]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  -- Restricted isometry on the blocks: `√(1 - δ) ‖u‖ ≤ ‖A v‖ + √(1 + δ) ∑ₖ ‖wₖ‖`.
  have hAv : √(1 - δ) * ‖u‖ ≤ ‖toEuclideanLin A v‖ + √(1 + δ) * V := by
    have h : toEuclideanLin A u =
        toEuclideanLin A v - ∑ k ∈ range (Fintype.card ι), toEuclideanLin A (w k) := by
      rw [← hdecomp, map_add, map_sum, add_sub_cancel_right]
    refine (hA.sqrt_one_sub_mul_norm_le (hsp0.trans (by omega))).trans ?_
    rw [h, mul_sum]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum
      fun k _ ↦ hA.norm_le_sqrt_one_add_mul ((hsp k).trans (by omega)))))
  -- Combine: when the coefficient of `‖v‖` is positive, the right side minus the left side is
  -- at least `(√(1 - δ) + √(1 + δ)) (L √s ‖u‖ - √t ∑ₖ ‖wₖ‖) ≥ 0`.
  rcases le_or_gt (√(1 - δ) * √(t : ℝ) - L * √(s : ℝ) * √(1 + δ)) 0 with hc | hc
  · nlinarith [mul_nonneg (add_nonneg hT.le hM) hZ]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hc.le,
    mul_le_mul_of_nonneg_left hAv (add_nonneg hT.le hM),
    mul_nonneg (add_nonneg hP hQ) (sub_nonneg.2 hVU)]

/-- **Restricted eigenvalues from restricted isometry, general form.** If `n^{-1/2} X` has the
restricted isometry property of order `s + t` with constant `δ`, `S` has at most `s` elements
and `L √s √(1 + δ) ≤ √(1 - δ) √t`, then `X` satisfies the restricted eigenvalue condition on
the cone `C_L(S)` with constant `((√(1 - δ) √t - L √s √(1 + δ)) / (√t + L √s))²`. -/
theorem hasRestrictedEigenvalue {n : ℕ} {X : Matrix (Fin n) ι ℝ} {s t : ℕ} {δ : ℝ}
    (hX : ((√(n : ℝ))⁻¹ • X).HasRIP (s + t) δ) {S : Finset ι} (hS : #S ≤ s) {L : ℝ}
    (hc : L * √(s : ℝ) * √(1 + δ) ≤ √(1 - δ) * √(t : ℝ)) :
    X.HasRestrictedEigenvalue S L
      (((√(1 - δ) * √(t : ℝ) - L * √(s : ℝ) * √(1 + δ)) / (√(t : ℝ) + L * √(s : ℝ))) ^ 2) := by
  rw [hasRestrictedEigenvalue_def]
  intro v hv
  -- `‖n^{-1/2} X v‖² = ‖X v‖² / n`.
  rw [← TauCeti.norm_inv_sqrt_smul_sq (Nat.cast_nonneg n), ← LinearMap.smul_apply, ← map_smul]
  set c := √(1 - δ) * √(t : ℝ) - L * √(s : ℝ) * √(1 + δ)
  set d := √(t : ℝ) + L * √(s : ℝ)
  set z := ‖toEuclideanLin ((√(n : ℝ))⁻¹ • X) v‖
  have h : (c * ‖v‖) ^ 2 ≤ (d * z) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hc) (norm_nonneg _))
      (hX.mul_norm_le_mul_norm_toEuclideanLin hS hv) 2
  rcases eq_or_ne d 0 with hd | hd
  · rw [hd, div_zero, zero_pow two_ne_zero, zero_mul]
    positivity
  calc (c / d) ^ 2 * ‖v‖ ^ 2 = (c * ‖v‖) ^ 2 / d ^ 2 := by field_simp
    _ ≤ (d * z) ^ 2 / d ^ 2 := by gcongr
    _ = z ^ 2 := by field_simp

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
  -- The general block estimate with `s = |S|`, `t = 36 |S|` and `L = 3`.
  have hA' : A.HasRIP (#S + 36 * #S) (1 / 2) := by rwa [show #S + 36 * #S = 37 * #S by ring]
  have h := hA'.mul_norm_le_mul_norm_toEuclideanLin le_rfl hδ
  rw [(block_coefficients #S).1, (block_coefficients #S).2] at h
  have hs : 0 < √(#S : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hS.card_pos)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 9 * √(#S : ℝ))
  calc 9 * √(#S : ℝ) * (2 / 3 * (1 / √2 - √6 / 4) * ‖δ‖)
        = 6 * √(#S : ℝ) * (1 / √2 - √6 / 4) * ‖δ‖ := by ring
    _ ≤ 9 * √(#S : ℝ) * ‖toEuclideanLin A δ‖ := h

end HasRIP

/-- **Restricted eigenvalues from restricted isometry.** If `n^{-1/2} X` has the restricted
isometry property of order `37 |S|` with constant `1/2`, then `X` satisfies the
restricted eigenvalue condition on the cone `‖δ_{Sᶜ}‖₁ ≤ 3 ‖δ_S‖₁` with constant
`((2/3)(1/√2 - √6/4))²`. -/
theorem hasRestrictedEigenvalue_of_rip {n : ℕ} (X : Matrix (Fin n) ι ℝ) {S : Finset ι}
    (hX : HasRIP ((√(n : ℝ))⁻¹ • X) (37 * S.card) (1 / 2)) :
    HasRestrictedEigenvalue X S 3 (((2 / 3) * (1 / √2 - √6 / 4)) ^ 2) := by
  -- For `S = ∅` the cone is `{0}`.
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine (hasRestrictedEigenvalue_def _ _ _ _).2 fun δ hδ ↦ ?_
    rcases eq_or_ne δ 0 with rfl | hδ0
    · simp
    exact absurd (restrictedL1Norm_pos_of_compl_le hδ0 hδ) (by simp)
  -- The general form with `s = |S|`, `t = 36 |S|`, `L = 3` and `δ = 1/2`.
  have hX' : ((√(n : ℝ))⁻¹ • X).HasRIP (#S + 36 * #S) (1 / 2) := by
    rwa [show #S + 36 * #S = 37 * #S by ring]
  obtain ⟨hc, hd⟩ := block_coefficients #S
  have hs : 0 < √(#S : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hS.card_pos)
  have hcoef : 3 * √(#S : ℝ) * √(1 + 1 / 2) ≤ √(1 - 1 / 2) * √((36 * #S : ℕ) : ℝ) := by
    rw [← sub_nonneg, hc]
    exact mul_nonneg (by positivity) (sub_nonneg.2 sqrt_six_div_four_le)
  have h := hX'.hasRestrictedEigenvalue (L := 3) le_rfl hcoef
  rwa [hc, hd, show 6 * √(#S : ℝ) * (1 / √2 - √6 / 4) / (9 * √(#S : ℝ)) =
    2 / 3 * (1 / √2 - √6 / 4) by field_simp; ring] at h

end Matrix
