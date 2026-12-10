/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.RestrictedIsometry
public import TauCeti.Statistics.HighDimensional.SparseRecovery.Nullspace
public import TauCeti.Statistics.HighDimensional.SparseRecovery.RestrictedEigenvalue
import TauCeti.Analysis.InnerProductSpace.Euclidean.DecreasingBlocks

/-!
# Consequences of the restricted isometry property: restricted nullspace and eigenvalues

If `n^{-1/2} X` has the restricted isometry property of order `2s` with a constant `δ < 1/3`,
then `X` has the restricted nullspace property with respect to every set `S` of at most `s`
coordinates (Wainwright, Prop 7.11). The proof sorts the coordinates of a kernel vector `v` by
decreasing absolute value and cuts them into blocks `B₀, B₁, …` of `s` coordinates. Restricted
orthogonality of the leading block against the others gives `(1 - δ) ‖v_{B₀}‖ ≤ δ ∑ₖ ‖v_{Bₖ₊₁}‖`
(`Matrix.HasRIP.one_sub_mul_norm_le`); each block is dominated by the average of the preceding
one, so `∑ₖ ‖v_{Bₖ₊₁}‖ ≤ ‖v‖₁ / √s`; and `‖v_S‖₁ ≤ ‖v_{B₀}‖₁ ≤ √s ‖v_{B₀}‖`. Together,
`(1 - δ) ‖v_S‖₁ ≤ δ ‖v‖₁`, which for `δ < 1/3` rules out `‖v_{Sᶜ}‖₁ ≤ ‖v_S‖₁` unless `v = 0`.

The same block decomposition bounds `‖A v‖` from below on the cone
`C_L(S) = {v | ‖v_{Sᶜ}‖₁ ≤ L ‖v_S‖₁}`, which is the restricted eigenvalue condition
`Matrix.HasRestrictedEigenvalue` used for the error bounds of the lasso. Here `v_{Sᶜ}` is cut into
blocks `T₁, T₂, …` of `t` coordinates and `T₀ = S ∪ T₁`. On the cone,
`√t ∑_{k ≥ 2} ‖v_{T_k}‖ ≤ ‖v_{Sᶜ}‖₁ ≤ L √s ‖v_{T₀}‖`, so restricted isometry of order `s + t`
gives `‖A v‖ ≥ √(1 - δ) ‖v_{T₀}‖ - √(1 + δ) ∑_{k ≥ 2} ‖v_{T_k}‖` while
`‖v‖ ≤ ‖v_{T₀}‖ + ∑_{k ≥ 2} ‖v_{T_k}‖`. With `t = 36 |S|`, `L = 3` and `δ = 1/2` this gives the
constant `κ₀ = ((2/3) (1/√2 - √6/4))²`.

## Main results

* `Matrix.HasRIP.one_sub_mul_restrictedL1Norm_le`: for `s > 0`, `A` with the restricted
  isometry property of order `2s` with constant `δ` and `v` in the kernel of `A`,
  `(1 - δ) ‖v_S‖₁ ≤ δ ‖v‖₁` for every set `S` of at most `s` coordinates.
* `Matrix.HasRIP.hasRestrictedNullspace`: restricted isometry of order `2s` with constant
  `δ < 1/3` gives the restricted nullspace property with respect to every `S` with `|S| ≤ s`.
* `Matrix.hasRestrictedNullspace_of_rip`: the normalized form, for `n^{-1/2} X`.
* `Matrix.HasRIP.mul_norm_le_mul_norm_toEuclideanLin`: under restricted isometry of order
  `s + t` with constant `δ`, every `v` in the cone `C_L(S)` with `|S| ≤ s` satisfies
  `(√(1 - δ) √t - L √s √(1 + δ)) ‖v‖ ≤ (√t + L √s) ‖A v‖`.
* `Matrix.HasRIP.hasRestrictedEigenvalue`: the resulting restricted eigenvalue condition for `X`
  when `n^{-1/2} X` has the restricted isometry property.
* `Matrix.hasRestrictedEigenvalue_of_rip`: restricted isometry of `n^{-1/2} X` of order `37 |S|`
  with constant `1/2` gives the restricted eigenvalue condition on `C_3(S)` with constant `κ₀`.

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, Prop 7.11 (p. 204), Def 7.12 (p. 208).
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Thm 6.9 and its proof, with Lemma 6.10 (pp. 141–142).

The proof of the restricted nullspace property is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Nonparametric/SparseRecovery/Nullspace.lean`
(`hasNullspaceProperty_of_hasRestrictedIsometry`), restated for the non-strict cone of
`Matrix.HasRestrictedNullspace`, for matrices on arbitrary finite index types, and without the
hypothesis `0 ≤ δ`. The restricted eigenvalue bound follows the block decomposition of the proof
of Foucart–Rauhut, Thm 6.9, applied on the cone `C_L(S)` instead of the kernel.
-/

public section

noncomputable section

open Finset EuclideanSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

namespace HasRIP

variable {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ}

/-- **The key estimate of the block argument.** For `s > 0`, if `A` has the restricted isometry
property of order `2s` with constant `δ` and `A v = 0`, then `(1 - δ) ‖v_S‖₁ ≤ δ ‖v‖₁` for every
set `S` of at most `s` coordinates. -/
theorem one_sub_mul_restrictedL1Norm_le (hA : A.HasRIP (2 * s) δ) (hs : 0 < s)
    {v : EuclideanSpace ℝ ι} (hv : toEuclideanLin A v = 0) {S : Finset ι} (hS : #S ≤ s) :
    (1 - δ) * v.restrictedL1Norm S ≤ δ * v.restrictedL1Norm univ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [restrictedL1Norm_def, Finset.eq_empty_of_isEmpty]
  obtain ⟨ℓ, hcmp, hcard, hfull, hℓ⟩ := v.exists_decreasing_blocks hs
  set N := Fintype.card ι
  -- The truncations `u k` of `v` to the blocks `{j | ℓ j = k}`.
  set u : ℕ → EuclideanSpace ℝ ι := fun k ↦
    WithLp.toLp 2 (((({j | ℓ j = k} : Finset ι)) : Set ι).indicator (WithLp.ofLp v)) with hu_def
  have hs' : (0 : ℝ) < √(s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
  have hX := v.sum_norm_toLp_indicator_succ_le hcmp hcard hfull N
  have hSB := v.restrictedL1Norm_le_sqrt_mul_norm_toLp_indicator hcmp (hfull 0) hS
  -- The restricted isometry step on the leading block.
  have hdecomp : u 0 + ∑ k ∈ range N, u (k + 1) = v := by
    rw [add_comm, ← sum_range_succ']
    exact v.sum_toLp_indicator_fiber fun j ↦ (hℓ j).trans (Nat.lt_succ_self N)
  have hA' : A.HasRIP (s + s) δ := two_mul s ▸ hA
  have hstep := hA'.one_sub_mul_norm_le
    (by simpa only [hu_def] using (v.hammingNorm_toLp_indicator_le _).trans (hcard 0))
    (fun k _ ↦ by
      simpa only [hu_def] using (v.hammingNorm_toLp_indicator_le _).trans (hcard (k + 1)))
    (fun k _ ↦ v.inner_toLp_indicator_toLp_indicator_of_disjoint v
      (disjoint_filter.2 fun j _ h0 h1 ↦ by omega))
    (hdecomp ▸ hv)
  rcases le_or_gt 1 δ with h1 | h1
  · nlinarith [v.restrictedL1Norm_nonneg S, v.restrictedL1Norm_nonneg univ, hA.nonneg (by omega)]
  calc (1 - δ) * v.restrictedL1Norm S ≤ (1 - δ) * (√(s : ℝ) * ‖u 0‖) := by
        gcongr
    _ = √(s : ℝ) * ((1 - δ) * ‖u 0‖) := by ring
    _ ≤ √(s : ℝ) * (δ * ∑ k ∈ range N, ‖u (k + 1)‖) := by gcongr
    _ = δ * (√(s : ℝ) * ∑ k ∈ range N, ‖u (k + 1)‖) := by ring
    _ ≤ δ * v.restrictedL1Norm univ := by
        gcongr
        · exact hA.nonneg (by omega)
        · rwa [le_div_iff₀' hs'] at hX

/-- **Restricted isometry gives the restricted nullspace property.** If `A` has the restricted
isometry property of order `2s` with a constant `δ < 1/3`, then `A` has the restricted nullspace
property with respect to every set `S` of at most `s` coordinates. -/
theorem hasRestrictedNullspace (hA : A.HasRIP (2 * s) δ) (hδ : δ < 1 / 3) {S : Finset ι}
    (hS : #S ≤ s) : A.HasRestrictedNullspace S := by
  rw [hasRestrictedNullspace_def]
  intro v hv hcone
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain rfl : S = ∅ := card_eq_zero.1 (Nat.le_zero.1 hS)
    exact (A.hasRestrictedNullspace_def ∅).1 A.hasRestrictedNullspace_empty v hv hcone
  have hkey := hA.one_sub_mul_restrictedL1Norm_le hs hv hS
  have hsplit := v.restrictedL1Norm_add_restrictedL1Norm_compl S
  have ha := v.restrictedL1Norm_nonneg S
  have hb := v.restrictedL1Norm_nonneg Sᶜ
  -- `(1 - δ) ‖v_S‖₁ ≤ δ (‖v_S‖₁ + ‖v_{Sᶜ}‖₁) ≤ 2 δ ‖v_S‖₁` forces `‖v_S‖₁ = 0`.
  have hS0 : v.restrictedL1Norm S = 0 := by
    refine le_antisymm ?_ ha
    rcases le_or_gt 0 δ with _ | _ <;> nlinarith
  have h0 : v.restrictedL1Norm univ = 0 := by linarith
  ext j
  simpa only [PiLp.zero_apply] using restrictedL1Norm_eq_zero_iff.1 h0 j (mem_univ j)

/-- **The block estimate on a cone.** Let `A` have the restricted isometry property of order
`s + t` with constant `δ`, let `S` have at most `s` elements, and let `v` lie in the cone
`‖v_{Sᶜ}‖₁ ≤ L ‖v_S‖₁`. Then `(√(1 - δ) √t - L √s √(1 + δ)) ‖v‖ ≤ (√t + L √s) ‖A v‖`
(compare Foucart–Rauhut, proof of Thm 6.9, for kernel vectors). -/
theorem mul_norm_le_mul_norm_toEuclideanLin {t : ℕ} (hA : A.HasRIP (s + t) δ) {S : Finset ι}
    (hS : #S ≤ s) {L : ℝ} {v : EuclideanSpace ℝ ι}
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

/-- **Restricted eigenvalues from restricted isometry.** If `n^{-1/2} X` has the restricted
isometry property of order `s + t` with constant `δ`, `S` has at most `s` elements and
`L √s √(1 + δ) ≤ √(1 - δ) √t`, then `X` satisfies the restricted eigenvalue condition on the cone
`C_L(S)` with constant `((√(1 - δ) √t - L √s √(1 + δ)) / (√t + L √s))²`. -/
theorem hasRestrictedEigenvalue {n : ℕ} {X : Matrix (Fin n) ι ℝ} {t : ℕ}
    (hX : ((√(n : ℝ))⁻¹ • X).HasRIP (s + t) δ) {S : Finset ι} (hS : #S ≤ s) {L : ℝ}
    (hc : L * √(s : ℝ) * √(1 + δ) ≤ √(1 - δ) * √(t : ℝ)) :
    X.HasRestrictedEigenvalue S L
      (((√(1 - δ) * √(t : ℝ) - L * √(s : ℝ) * √(1 + δ)) / (√(t : ℝ) + L * √(s : ℝ))) ^ 2) := by
  rw [hasRestrictedEigenvalue_def]
  intro v hv
  -- `‖n^{-1/2} X v‖² = ‖X v‖² / n`.
  have hscale : ‖toEuclideanLin ((√(n : ℝ))⁻¹ • X) v‖ ^ 2 = ‖toEuclideanLin X v‖ ^ 2 / n := by
    rw [map_smul, LinearMap.smul_apply, norm_smul, mul_pow, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      inv_mul_eq_div]
  rw [← hscale]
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

end HasRIP

/-- **Wainwright, Prop 7.11.** If `n^{-1/2} X` has the restricted isometry property of order
`2s` with a constant `δ < 1/3`, then `X` has the restricted nullspace property with respect to
every set `S` of at most `s` coordinates. -/
theorem hasRestrictedNullspace_of_rip {n : ℕ} (X : Matrix (Fin n) ι ℝ) {s : ℕ} {δ : ℝ}
    (hδ : δ < 1 / 3) (hX : HasRIP ((√(n : ℝ))⁻¹ • X) (2 * s) δ) (S : Finset ι)
    (hS : S.card ≤ s) : HasRestrictedNullspace X S :=
  (hX.hasRestrictedNullspace hδ hS).of_smul

/-- **Restricted eigenvalues from restricted isometry of order `37 |S|`.** If `n^{-1/2} X` has
the restricted isometry property of order `37 |S|` with constant `1/2`, then `X` satisfies the
restricted eigenvalue condition on the cone `C_3(S)` with constant
`κ₀ = ((2/3) (1/√2 - √6/4))² ≈ 0.003989`. -/
theorem hasRestrictedEigenvalue_of_rip {n : ℕ} (X : Matrix (Fin n) ι ℝ) (S : Finset ι)
    (hX : ((√(n : ℝ))⁻¹ • X).HasRIP (37 * #S) (1 / 2)) :
    X.HasRestrictedEigenvalue S 3 ((2 / 3 * (1 / √2 - √6 / 4)) ^ 2) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · -- The cone `C_3(∅)` is `{0}`.
    rw [hasRestrictedEigenvalue_def]
    intro v hv
    obtain rfl : v = 0 := by
      by_contra hv0
      exact (restrictedL1Norm_pos_of_compl_le hv0 hv).ne' (restrictedL1Norm_empty v)
    simp
  have hs : 0 < √(#S : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hS.card_pos)
  have h36 : √((36 * #S : ℕ) : ℝ) = 6 * √(#S : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by norm_num), show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h1 : √(1 - 1 / 2 : ℝ) = 1 / √2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.sqrt_inv, one_div]
  have h2 : √(1 + 1 / 2 : ℝ) = √6 / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = 6 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hX' : ((√(n : ℝ))⁻¹ • X).HasRIP (#S + 36 * #S) (1 / 2) := by
    rwa [show #S + 36 * #S = 37 * #S by ring]
  have hineq : 3 * √(#S : ℝ) * √(1 + 1 / 2) ≤ √(1 - 1 / 2) * √((36 * #S : ℕ) : ℝ) := by
    rw [h36, h1, h2, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    -- `√6 √2 = √12 ≤ 4`.
    have h12 : √6 * √2 ≤ 4 := by
      rw [← Real.sqrt_mul (by norm_num), show (4 : ℝ) = √(4 ^ 2) by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  refine (hX'.hasRestrictedEigenvalue le_rfl hineq).mono le_rfl (le_of_eq ?_)
  rw [h36, h1, h2]
  field_simp
  ring

end Matrix
