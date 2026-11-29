/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.RestrictedIsometry
public import TauCeti.Statistics.HighDimensional.SparseRecovery.Nullspace
import TauCeti.Analysis.InnerProductSpace.Euclidean.DecreasingBlocks

/-!
# From the restricted isometry property to the restricted nullspace property

If `n^{-1/2} X` has the restricted isometry property of order `2s` with a constant `δ < 1/3`,
then `X` has the restricted nullspace property with respect to every set `S` of at most `s`
coordinates (Wainwright, Prop 7.11). The proof sorts the coordinates of a kernel vector `v` by
decreasing absolute value and cuts them into blocks `B₀, B₁, …` of `s` coordinates. Restricted
orthogonality of the leading block against the others gives `(1 - δ) ‖v_{B₀}‖ ≤ δ ∑ₖ ‖v_{Bₖ₊₁}‖`
(`Matrix.HasRIP.one_sub_mul_norm_le`); each block is dominated by the average of the preceding
one, so `∑ₖ ‖v_{Bₖ₊₁}‖ ≤ ‖v‖₁ / √s`; and `‖v_S‖₁ ≤ ‖v_{B₀}‖₁ ≤ √s ‖v_{B₀}‖`. Together,
`(1 - δ) ‖v_S‖₁ ≤ δ ‖v‖₁`, which for `δ < 1/3` rules out `‖v_{Sᶜ}‖₁ ≤ ‖v_S‖₁` unless `v = 0`.

## Main results

* `Matrix.HasRIP.one_sub_mul_restrictedL1Norm_le`: for `A` with the restricted isometry
  property of order `2s` with constant `δ` and `v` in the kernel of `A`,
  `(1 - δ) ‖v_S‖₁ ≤ δ ‖v‖₁` for every set `S` of at most `s` coordinates.
* `Matrix.HasRIP.hasRestrictedNullspace`: restricted isometry of order `2s` with constant
  `δ < 1/3` gives the restricted nullspace property with respect to every `S` with `|S| ≤ s`.
* `Matrix.HasRestrictedNullspace.of_smul`: the property passes from `c • X` to `X`.
* `Matrix.hasRestrictedNullspace_of_rip`: the normalized form, for `n^{-1/2} X`.

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, Prop 7.11 (p. 204).
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Thm 6.9 (p. 141).

The proof is adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Nonparametric/SparseRecovery/Nullspace.lean`
(`hasNullspaceProperty_of_hasRestrictedIsometry`), restated for the non-strict cone of
`Matrix.HasRestrictedNullspace`, for matrices on arbitrary finite index types, and without the
hypothesis `0 ≤ δ`.
-/

public section

noncomputable section

open Finset EuclideanSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

namespace HasRIP

variable {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ}

/-- **The key estimate of the block argument.** If `A` has the restricted isometry property of
order `2s` with constant `δ` and `A v = 0`, then `(1 - δ) ‖v_S‖₁ ≤ δ ‖v‖₁` for every set `S` of
at most `s` coordinates. -/
theorem one_sub_mul_restrictedL1Norm_le (hA : A.HasRIP (2 * s) δ) (hs : 0 < s)
    {v : EuclideanSpace ℝ ι} (hv : toEuclideanLin A v = 0) {S : Finset ι} (hS : #S ≤ s) :
    (1 - δ) * v.restrictedL1Norm S ≤ δ * v.restrictedL1Norm univ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [restrictedL1Norm_def, Finset.eq_empty_of_isEmpty]
  obtain ⟨ℓ, hcmp, hcard, hfull, hℓ⟩ := v.exists_decreasing_blocks hs
  set N := Fintype.card ι
  -- The truncations `u k` of `v` to the blocks `{j | ℓ j = k}`.
  set u : ℕ → EuclideanSpace ℝ ι := fun k ↦
    WithLp.toLp 2 (((({j | ℓ j = k} : Finset ι)) : Set ι).indicator (WithLp.ofLp v))
  have hs' : (0 : ℝ) < √(s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
  have hX := v.sum_norm_toLp_indicator_succ_le hcmp hcard hfull hℓ
  have hSB := v.restrictedL1Norm_le_sqrt_mul_norm_toLp_indicator hcmp (hcard 0) (hfull 0) hS
  -- The restricted isometry step on the leading block.
  have hdecomp : u 0 + ∑ k ∈ range N, u (k + 1) = v := by
    rw [add_comm, ← sum_range_succ']
    exact v.sum_toLp_indicator_fiber fun j ↦ (hℓ j).trans (Nat.lt_succ_self N)
  have hstep := hA.one_sub_mul_norm_le
    (v.hammingNorm_indicator_le _ |>.trans (hcard 0))
    (fun k _ ↦ v.hammingNorm_indicator_le _ |>.trans (hcard (k + 1)))
    (fun k _ j ↦ by
      by_cases h : ℓ j = 0
      · exact Or.inr (Set.indicator_of_notMem (by simp [h]) _)
      · exact Or.inl (Set.indicator_of_notMem (by simpa using h) _))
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
  exact restrictedL1Norm_eq_zero_iff.1 h0 j (mem_univ j)

end HasRIP

omit [Fintype m] in
/-- The restricted nullspace property passes from `c • X` to `X`, since the kernel of `X` is
contained in the kernel of `c • X`. -/
theorem HasRestrictedNullspace.of_smul {X : Matrix m ι ℝ} {S : Finset ι} {c : ℝ}
    (h : (c • X).HasRestrictedNullspace S) : X.HasRestrictedNullspace S := by
  rw [hasRestrictedNullspace_def] at h ⊢
  exact fun v hv hcone ↦ h v (by rw [map_smul, LinearMap.smul_apply, hv, smul_zero]) hcone

/-- **Wainwright, Prop 7.11.** If `n^{-1/2} X` has the restricted isometry property of order
`2s` with a constant `δ < 1/3`, then `X` has the restricted nullspace property with respect to
every set `S` of at most `s` coordinates. -/
theorem hasRestrictedNullspace_of_rip {n : ℕ} (X : Matrix (Fin n) ι ℝ) {s : ℕ} {δ : ℝ}
    (hδ : δ < 1 / 3) (hX : HasRIP ((√(n : ℝ))⁻¹ • X) (2 * s) δ) (S : Finset ι)
    (hS : S.card ≤ s) : HasRestrictedNullspace X S :=
  (hX.hasRestrictedNullspace hδ hS).of_smul

end Matrix
