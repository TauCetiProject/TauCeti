/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.SparseRecovery.Robust.At
public import TauCeti.Analysis.Matrix.RestrictedIsometry
public import TauCeti.Analysis.InnerProductSpace.Euclidean.LpSparsity
import TauCeti.Analysis.InnerProductSpace.Euclidean.DecreasingBlocks
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The robust nullspace property and stable sparse recovery

A real matrix `A` has the `ℓ²`-robust nullspace property of order `s` with constants `ρ` and `τ`
when
`‖v_S‖ ≤ ρ ‖v_{Sᶜ}‖₁ / √s + τ ‖A v‖` for every real vector `v` and every set `S` of at most `s`
coordinates (Foucart–Rauhut, Def 4.21, for real or complex matrices; here only the real case is
treated). Under this property of order `s > 0` with `0 ≤ ρ < 1` and
`τ ≥ 0`, every feasible `ℓ¹` minimizer `β♯` on the set `{b | ‖A b - y‖ ≤ η}` recovers every `β` with
`‖A β - y‖ ≤ η` up to `‖β♯ - β‖₁ ≤ C σₛ(β)₁ + D √s η` and `‖β♯ - β‖ ≤ C σₛ(β)₁ / √s + D η`,
with `C = 2 (1 + ρ)² / (1 - ρ)` and `D = 2 (3 + ρ) τ / (1 - ρ)` (Foucart–Rauhut, Thm 4.22 with
the constants of Thm 4.25). More generally the error is controlled in every `ℓᵖ` norm with
`1 ≤ p ≤ 2`, by `C s^{1/p - 1} σₛ(β)₁ + D s^{1/p - 1/2} η`: for a vector `v` and a set `S` of `s`
largest coordinates of `|v|`, Stechkin's bound gives `‖v_{Sᶜ}‖_p ≤ s^{1/p - 1} ‖v‖₁`, the power
mean inequality gives `‖v_S‖_p ≤ s^{1/p - 1/2} ‖v_S‖₂`, and the robust nullspace property bounds
`‖v_S‖₂`. The `ℓ²` bounds are the case `p = 2`.

The restricted isometry property of order `2s` with constant `δ < 4/√41` gives the robust
nullspace property (Foucart–Rauhut, Thm 6.13). The proof refines the block argument of
`Matrix.HasRIP.hasRestrictedNullspace`: the coordinates of `v` are sorted by decreasing absolute
value and cut into blocks `B₀, B₁, …` of `s` coordinates;
`EuclideanSpace.sum_norm_toLp_indicator_succ_le_add` bounds `∑ₖ ‖v_{Bₖ₊₁}‖` by
`‖v_{B₀ᶜ}‖₁ / √s + ‖v_{B₀}‖ / 4`, and `Matrix.HasRIP.mul_norm_le_of_sum_norm_le` turns this into a
bound on `‖v_{B₀}‖`.

## Main definitions

* `Matrix.HasRobustNullspace A s ρ τ`: the `ℓ²`-robust nullspace property.

## Main results

* `Matrix.HasRIP.hasRobustNullspace`: restricted isometry of order `2s` with constant `δ` and
  `δ < 4 √(1 - δ²)` gives the robust nullspace property with
  `ρ = δ / (√(1 - δ²) - δ/4)` and `τ = √(1 + δ) / (√(1 - δ²) - δ/4)`.
* `Matrix.HasRIP.hasRobustNullspace_of_lt`: any RIP bound `0 ≤ δ < 4/√41` gives explicit
  coefficients `0 ≤ ρ < 1` and `τ > 0`, including `ρ = 0` and `τ = 1` at zero deviation.
* `Matrix.hasRobustNullspace_of_restrictedIsometryConstant_lt`: the explicit coefficients
  satisfy `0 ≤ ρ < 1` and `τ > 0` below the threshold `4/√41`.
* `Matrix.hasRobustNullspace_of_rip`: for `δ < 4/√41` the constants can be chosen with
  `0 < ρ < 1` and `τ > 0`, depending only on `δ`.
* `Matrix.HasRobustNullspace.restrictedL1Norm_sub_le`: the `ℓ¹` error bound implied by the robust
  nullspace property of order `s > 0` with `-1 ≤ ρ < 1`.
* `Matrix.HasRobustNullspace.lpNorm_le`: for `s > 0`, `ρ ≥ 0` and `1 ≤ p ≤ 2`,
  `‖v‖_p ≤ (1 + ρ) s^{1/p - 1} ‖v‖₁ + τ s^{1/p - 1/2} ‖A v‖`; its case `p = 2` is
  `Matrix.HasRobustNullspace.norm_le`.
* `Matrix.lpNorm_sub_le_of_hasRobustNullspace`: the `ℓᵖ` comparison inequality, `1 ≤ p ≤ 2`, for
  `s ≥ 1` and `0 ≤ ρ < 1`.
* `Matrix.lpNorm_sub_le_of_isMinOn`: robustness of quadratically constrained basis pursuit in
  `ℓᵖ`, `1 ≤ p ≤ 2`, interpolating between the `ℓ¹` and `ℓ²` bounds.
* `Matrix.stable_recovery`: stable recovery under the robust nullspace property; its `ℓ²` bound is
  the case `p = 2` of `Matrix.lpNorm_sub_le_of_isMinOn`.
* `Matrix.stable_recovery_of_rip`: stable recovery under restricted isometry of order `2s`, `s > 0`,
  with constant `δ < 4/√41`.
* `Matrix.HasRIP.stable_recovery_of_lt`: explicit error bounds for `s > 0` and a fixed RIP bound
  `0 ≤ δ < 4/√41` of order `2s`, with `C = 2` and `D = 6` at `δ = 0`.
* `Matrix.isBasisPursuitSolution_iff_of_restrictedIsometryConstant_lt`: unique recovery
  of every `s`-sparse signal below the threshold, including `s = 0`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Def 4.21, Thm 4.22 and Thm 4.25 (pp. 87–89), Thm 6.12 and Thm 6.13 (p. 144).

The proofs are adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Nonparametric/SparseRecovery/Robust.lean` (`HasRobustNullspaceProperty`,
`hasRobustNullspaceProperty_of_hasRestrictedIsometry`,
`restrictedL1Norm_sub_le_of_hasRobustNullspaceProperty`, `norm_le_of_hasRobustNullspaceProperty`
and `exists_basisPursuit_error_bound`), restated for matrices on arbitrary finite index types,
with explicit constants and the constants `C` and `D` of Foucart–Rauhut, Thm 4.25.
-/

public section

noncomputable section

open Finset EuclideanSpace
open scoped RealInnerProductSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-! ### The robust nullspace property -/

/-- The `ℓ²`-robust nullspace property of order `s` with constants `ρ` and `τ`
(Foucart–Rauhut, Def 4.21): `‖v_S‖ ≤ ρ ‖v_{Sᶜ}‖₁ / √s + τ ‖A v‖` for every `v` and every set
`S` of at most `s` coordinates. It is used for `s ≥ 1`; at `s = 0` the term `/ √0` is the junk
value `0`. -/
def HasRobustNullspace (A : Matrix m ι ℝ) (s : ℕ) (ρ τ : ℝ) : Prop :=
  ∀ (v : EuclideanSpace ℝ ι) (S : Finset ι), #S ≤ s →
    √(∑ j ∈ S, v j ^ 2) ≤ ρ * v.restrictedL1Norm Sᶜ / √(s : ℝ) + τ * ‖toEuclideanLin A v‖

/-- The robust nullspace property bounds `‖v_S‖` for every `v` and every `S` with `|S| ≤ s`. -/
theorem hasRobustNullspace_def (A : Matrix m ι ℝ) (s : ℕ) (ρ τ : ℝ) :
    A.HasRobustNullspace s ρ τ ↔ ∀ (v : EuclideanSpace ℝ ι) (S : Finset ι), #S ≤ s →
      √(∑ j ∈ S, v j ^ 2) ≤ ρ * v.restrictedL1Norm Sᶜ / √(s : ℝ) + τ * ‖toEuclideanLin A v‖ :=
  Iff.rfl

namespace HasRobustNullspace

variable {A : Matrix m ι ℝ} {s : ℕ} {ρ τ : ℝ}

/-- The robust nullspace property passes to larger constants. -/
theorem mono (hA : A.HasRobustNullspace s ρ τ) {ρ' τ' : ℝ} (hρ : ρ ≤ ρ') (hτ : τ ≤ τ') :
    A.HasRobustNullspace s ρ' τ' := by
  intro v S hS
  refine (hA v S hS).trans (add_le_add ?_ ?_)
  · gcongr
    exact v.restrictedL1Norm_nonneg _
  · gcongr

/-- The `ℓ¹` form of the robust nullspace property: for `s > 0` and `|S| ≤ s`,
`‖v_S‖₁ ≤ ρ ‖v_{Sᶜ}‖₁ + τ √s ‖A v‖`. -/
theorem hasRobustNullspaceAt (hA : A.HasRobustNullspace s ρ τ) (hs : 0 < s)
    {S : Finset ι} (hS : #S ≤ s) : A.HasRobustNullspaceAt S ρ (τ * √(s : ℝ)) := by
  refine (hasRobustNullspaceAt_def A S ρ _).2 fun v ↦ ?_
  have h := v.restrictedL1Norm_le_sqrt_card_mul_norm_toLp_indicator S
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_indicator] at h
  calc v.restrictedL1Norm S ≤ √(s : ℝ) * √(∑ j ∈ S, v j ^ 2) := by
        refine h.trans ?_
        gcongr
    _ ≤ √(s : ℝ) * (ρ * v.restrictedL1Norm Sᶜ / √(s : ℝ) + τ * ‖toEuclideanLin A v‖) := by
        gcongr
        exact hA v S hS
    _ = _ := by field_simp

end HasRobustNullspace

namespace HasRIP

variable {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ}

/-- **Restricted isometry gives the robust nullspace property** (Foucart–Rauhut, Thm 6.13). If
`A` has the restricted isometry property of order `2s` with constant `δ` and
`δ < 4 √(1 - δ²)` (for `δ ≥ 0`, that is, `δ < 4/√17`), then `A` has the `ℓ²`-robust nullspace
property of order `s` with
`ρ = δ / (√(1 - δ²) - δ/4)` and `τ = √(1 + δ) / (√(1 - δ²) - δ/4)`. -/
theorem hasRobustNullspace (hA : A.HasRIP (2 * s) δ) (hδ : δ < 4 * √(1 - δ ^ 2)) :
    A.HasRobustNullspace s (δ / (√(1 - δ ^ 2) - δ / 4))
      (√(1 + δ) / (√(1 - δ ^ 2) - δ / 4)) := by
  intro v S hS
  have hden : 0 < √(1 - δ ^ 2) - δ / 4 := by linarith
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain rfl : S = ∅ := card_eq_zero.1 (Nat.le_zero.1 hS)
    simp only [sum_empty, Real.sqrt_zero, CharP.cast_eq_zero, div_zero, zero_add]
    exact mul_nonneg (div_nonneg (by positivity) hden.le) (norm_nonneg _)
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.eq_empty_of_isEmpty S, Subsingleton.elim v 0]
  have hδ0 : 0 ≤ δ := hA.nonneg (by omega)
  obtain ⟨ℓ, hcmp, hcard, hfull, hℓ⟩ := v.exists_decreasing_blocks hs
  set u : ℕ → EuclideanSpace ℝ ι := fun k ↦
    WithLp.toLp 2 (((({j | ℓ j = k} : Finset ι)) : Set ι).indicator (WithLp.ofLp v)) with hu_def
  have hdecomp : u 0 + ∑ k ∈ range (Fintype.card ι), u (k + 1) = v := by
    rw [add_comm, ← sum_range_succ']
    exact v.sum_toLp_indicator_fiber fun j ↦ (hℓ j).trans (Nat.lt_succ_self _)
  have hA' : A.HasRIP (s + s) δ := two_mul s ▸ hA
  have hmain := hA'.mul_norm_le_of_sum_norm_le hδ0
    (by simpa only [hu_def] using (v.hammingNorm_toLp_indicator_le _).trans (hcard 0))
    (fun k _ ↦ by
      simpa only [hu_def] using (v.hammingNorm_toLp_indicator_le _).trans (hcard (k + 1)))
    (fun k _ ↦ v.inner_toLp_indicator_toLp_indicator_of_disjoint v
      (disjoint_filter.2 fun j _ h0 h1 ↦ by omega))
    (v.sum_norm_toLp_indicator_succ_le_add hs hcmp hfull (Fintype.card ι))
  rw [hdecomp] at hmain
  -- `‖v_S‖₁ ≤ ‖v_{B₀}‖₁` and `‖v_S‖ ≤ ‖v_{B₀}‖`: the leading block carries the largest
  -- coordinates.
  have h1 := v.restrictedL1Norm_le_restrictedL1Norm_block_zero hcmp (hfull 0) hS
  have h2 := restrictedL1Norm_le_restrictedL1Norm_block_zero
    (WithLp.toLp 2 fun j ↦ v j ^ 2 : EuclideanSpace ℝ ι) (s := s) (ℓ := ℓ)
    (fun i j h ↦ by simpa [sq_le_sq] using hcmp i j h) (hfull 0) hS
  simp only [restrictedL1Norm_def, abs_sq] at h2
  have h3 : √(∑ j ∈ S, v j ^ 2) ≤ ‖u 0‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (u 0)), hu_def, norm_sq_toLp_indicator]
    exact Real.sqrt_le_sqrt h2
  have hsplit := v.restrictedL1Norm_add_restrictedL1Norm_compl S
  refine h3.trans (le_of_mul_le_mul_left ?_ (sub_pos.mpr hδ))
  calc (4 * √(1 - δ ^ 2) - δ) * ‖u 0‖ ≤ 4 * δ * (v.restrictedL1Norm Sᶜ / √(s : ℝ)) +
        4 * √(1 + δ) * ‖toEuclideanLin A v‖ := by
        refine hmain.trans ?_
        gcongr
        linarith
    _ = _ := by field_simp

end HasRIP

-- The scalar bounds are uniform in the matrix and the sparsity order.
private theorem robustNullspace_bounds {d : ℝ} (hd0 : 0 ≤ d) (hdlt : d < 4 / √41) :
    d < 4 * √(1 - d ^ 2) ∧ 0 ≤ d / (√(1 - d ^ 2) - d / 4) ∧
      d / (√(1 - d ^ 2) - d / 4) < 1 ∧ 0 < √(1 + d) / (√(1 - d ^ 2) - d / 4) := by
  have hd : d * √41 < 4 := (lt_div_iff₀ (by positivity)).1 hdlt
  have h41 : √41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hd2 : 41 * d ^ 2 < 16 := by
    have := pow_lt_pow_left₀ hd (by positivity) two_ne_zero
    rw [mul_pow, h41] at this
    linarith
  have hR2 : √(1 - d ^ 2) ^ 2 = 1 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  have h5 : 5 * d < 4 * √(1 - d ^ 2) := by nlinarith [Real.sqrt_nonneg (1 - d ^ 2)]
  have hden : 0 < √(1 - d ^ 2) - d / 4 := by linarith
  exact ⟨by linarith, div_nonneg hd0 hden.le, (div_lt_one hden).2 (by linarith),
    div_pos (by positivity) hden⟩

/-- **Explicit robust nullspace constants** (Foucart–Rauhut, Thm 6.13). Every nonnegative
RIP bound below `4/√41` gives admissible coefficients, with `ρ = 0` and `τ = 1` at `δ = 0`. -/
theorem HasRIP.hasRobustNullspace_of_lt {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.HasRIP (2 * s) δ) (h0 : 0 ≤ δ) (hδ : δ < 4 / √41) :
    0 ≤ δ / (√(1 - δ ^ 2) - δ / 4) ∧ δ / (√(1 - δ ^ 2) - δ / 4) < 1 ∧
      0 < √(1 + δ) / (√(1 - δ ^ 2) - δ / 4) ∧
      A.HasRobustNullspace s (δ / (√(1 - δ ^ 2) - δ / 4))
        (√(1 + δ) / (√(1 - δ ^ 2) - δ / 4)) := by
  obtain ⟨hlt, hρ0, hρ, hτ⟩ := robustNullspace_bounds h0 hδ
  exact ⟨hρ0, hρ, hτ, hA.hasRobustNullspace hlt⟩

/-- The optimal restricted isometry constant of order `2s` gives explicit robust nullspace
coefficients whenever it is below `4/√41`. -/
theorem hasRobustNullspace_of_restrictedIsometryConstant_lt {A : Matrix m ι ℝ} {s : ℕ}
    {δ : ℝ} (hδA : A.restrictedIsometryConstant (2 * s) = δ) (hδ : δ < 4 / √41) :
    0 ≤ δ / (√(1 - δ ^ 2) - δ / 4) ∧ δ / (√(1 - δ ^ 2) - δ / 4) < 1 ∧
      0 < √(1 + δ) / (√(1 - δ ^ 2) - δ / 4) ∧
      A.HasRobustNullspace s (δ / (√(1 - δ ^ 2) - δ / 4))
        (√(1 + δ) / (√(1 - δ ^ 2) - δ / 4)) := by
  subst δ
  exact (A.hasRIP_restrictedIsometryConstant _).hasRobustNullspace_of_lt
    (A.restrictedIsometryConstant_nonneg _) hδ

/-- **Foucart–Rauhut, Thm 6.13.** For `δ < 4/√41` there are constants `0 < ρ < 1` and `τ > 0`,
depending only on `δ`, such that every real matrix with the restricted isometry property of order
`2s` and constant `δ` has the `ℓ²`-robust nullspace property of order `s` with
constants `ρ` and `τ`. -/
theorem hasRobustNullspace_of_rip {δ : ℝ} (hδ : δ < 4 / √41) :
    ∃ ρ τ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧
      ∀ (n p s : ℕ) (A : Matrix (Fin n) (Fin p) ℝ), HasRIP A (2 * s) δ →
        HasRobustNullspace A s ρ τ := by
  set d := max δ 0
  have hd0 : 0 ≤ d := le_max_right _ _
  have hdlt : d < 4 / √41 := max_lt hδ (by positivity)
  obtain ⟨_, _, hρ, hτ⟩ := robustNullspace_bounds hd0 hdlt
  refine ⟨max (d / (√(1 - d ^ 2) - d / 4)) (1 / 2), √(1 + d) / (√(1 - d ^ 2) - d / 4),
    lt_max_of_lt_right (by norm_num), max_lt hρ (by norm_num), hτ, fun n p s A hA ↦ ?_⟩
  obtain ⟨_, _, _, h⟩ := (hA.mono le_rfl (le_max_left δ 0)).hasRobustNullspace_of_lt hd0 hdlt
  exact h.mono (le_max_left _ _) le_rfl

/-! ### Stable recovery -/

namespace HasRobustNullspace

variable {A : Matrix m ι ℝ} {s : ℕ} {ρ τ : ℝ}

/-- **The `ℓ¹` error bound** (Foucart–Rauhut, proof of Thm 4.25). Under the
`ℓ²`-robust nullspace property of order `s > 0` with `-1 ≤ ρ < 1`, every `b` with
`‖b‖₁ ≤ ‖β‖₁` satisfies `‖b - β‖₁ ≤ 2 (1 + ρ) / (1 - ρ) σₛ(β)₁ + 2 τ / (1 - ρ) √s ‖A (b - β)‖`. -/
theorem restrictedL1Norm_sub_le (hA : A.HasRobustNullspace s ρ τ) (hs : 0 < s) (hρ1 : -1 ≤ ρ)
    (hρ : ρ < 1) {β b : EuclideanSpace ℝ ι}
    (hb : b.restrictedL1Norm univ ≤ β.restrictedL1Norm univ) :
    (b - β).restrictedL1Norm univ ≤ 2 * (1 + ρ) / (1 - ρ) * β.bestSparseL1Error s +
      2 * τ / (1 - ρ) * √(s : ℝ) * ‖toEuclideanLin A (b - β)‖ := by
  obtain ⟨S, hS, hσ⟩ := β.exists_restrictedL1Norm_compl_eq_bestSparseL1Error s
  have hcmp := (hasRobustNullspaceAt_iff hρ1 hρ).1 (hA.hasRobustNullspaceAt hs hS) β b
  have hcoef : 0 ≤ (1 + ρ) / (1 - ρ) := div_nonneg (by linarith) (by linarith)
  refine hcmp.trans ?_
  calc
    _ ≤ (1 + ρ) / (1 - ρ) * (2 * β.restrictedL1Norm Sᶜ) +
        2 * (τ * √(s : ℝ)) / (1 - ρ) * ‖toEuclideanLin A (b - β)‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) hcoef) le_rfl
    _ = _ := by rw [hσ]; ring

/-- **The `ℓᵖ` bound** (Foucart–Rauhut, proof of Theorem 4.25). Under the `ℓ²`-robust null space
property of order `s > 0` with `ρ ≥ 0`, for `1 ≤ p ≤ 2` every `v` satisfies
`‖v‖_p ≤ (1 + ρ) s^{1/p - 1} ‖v‖₁ + τ s^{1/p - 1/2} ‖A v‖`. At `p = 2` this is
`Matrix.HasRobustNullspace.norm_le`. -/
theorem lpNorm_le (hA : A.HasRobustNullspace s ρ τ) (hs : 0 < s) (hρ : 0 ≤ ρ) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (v : EuclideanSpace ℝ ι) :
    v.lpNorm p ≤ (1 + ρ) * (s : ℝ) ^ (p⁻¹ - 1) * v.restrictedL1Norm univ +
      τ * (s : ℝ) ^ (p⁻¹ - 1 / 2) * ‖toEuclideanLin A v‖ := by
  set L := v.restrictedL1Norm univ
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have he : 0 ≤ p⁻¹ - 2⁻¹ := sub_nonneg.2 (inv_anti₀ (by linarith) hp2)
  -- A set `S` of `min s N` largest coordinates of `|v|`.
  obtain ⟨S, hS, hmax⟩ := v.exists_card_eq_and_forall_abs_le (min_le_right s (Fintype.card ι))
  have hSs : #S ≤ s := hS ▸ min_le_left _ _
  -- The tail: Stechkin's bound, or `0` when `S` is everything.
  have htail : v.restrictedLpNorm p Sᶜ ≤ (s : ℝ) ^ (p⁻¹ - 1) * L := by
    by_cases hfull : S = univ
    · rw [hfull, compl_univ, restrictedLpNorm_empty v (by linarith)]
      exact mul_nonneg (by positivity) (v.restrictedL1Norm_nonneg _)
    have hSs' : #S = s := by
      have := (card_lt_iff_ne_univ S).2 hfull
      omega
    exact restrictedLpNorm_compl_le hp1 hs v S hSs' hmax
  -- The head: the power mean inequality, then the robust null space property.
  have hS2 : v.restrictedLpNorm 2 S = √(∑ j ∈ S, v j ^ 2) := by
    rw [← restrictedLpNorm_sq, Real.sqrt_sq (v.restrictedLpNorm_nonneg 2 S)]
  have hhead : v.restrictedLpNorm p S ≤
      (s : ℝ) ^ (p⁻¹ - 2⁻¹) * (ρ / √(s : ℝ) * L + τ * ‖toEuclideanLin A v‖) := by
    have hb : √(∑ j ∈ S, v j ^ 2) ≤ ρ / √(s : ℝ) * L + τ * ‖toEuclideanLin A v‖ := by
      refine ((hasRobustNullspace_def A s ρ τ).1 hA v S hSs).trans ?_
      rw [mul_div_right_comm]
      gcongr
      exact v.restrictedL1Norm_mono (subset_univ _)
    calc v.restrictedLpNorm p S ≤ (#S : ℝ) ^ (p⁻¹ - 2⁻¹) * √(∑ j ∈ S, v j ^ 2) := by
          simpa only [hS2] using v.restrictedLpNorm_le_card_rpow_mul (by linarith) hp2 S
      _ ≤ (s : ℝ) ^ (p⁻¹ - 2⁻¹) * √(∑ j ∈ S, v j ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast hSs) he) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  -- `v` is the sum of its truncations to `S` and `Sᶜ`.
  have hsplit : v = WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp v)) +
      WithLp.toLp 2 (((Sᶜ : Finset ι) : Set ι).indicator (WithLp.ofLp v)) := by
    ext j
    by_cases hj : j ∈ S <;> simp [hj]
  have hv : v.lpNorm p ≤ v.restrictedLpNorm p S + v.restrictedLpNorm p Sᶜ := by
    conv_lhs => rw [hsplit]
    exact (lpNorm_add_le _ _ hp1).trans_eq (by rw [lpNorm_toLp_indicator, lpNorm_toLp_indicator])
  have hrs : (s : ℝ) ^ (p⁻¹ - 2⁻¹) / √(s : ℝ) = (s : ℝ) ^ (p⁻¹ - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hs']
    congr 1
    ring
  refine hv.trans ((add_le_add hhead htail).trans_eq ?_)
  rw [one_div, ← hrs]
  ring

/-- **The `ℓ²` error bound** (Foucart–Rauhut, proof of Thm 4.22). Under the `ℓ²`-robust nullspace
property of order `s > 0` with `ρ ≥ 0`, `‖v‖ ≤ (1 + ρ) / √s ‖v‖₁ + τ ‖A v‖` for every `v`: the case
`p = 2` of `Matrix.HasRobustNullspace.lpNorm_le`. -/
theorem norm_le (hA : A.HasRobustNullspace s ρ τ) (hs : 0 < s) (hρ : 0 ≤ ρ)
    (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ (1 + ρ) / √(s : ℝ) * v.restrictedL1Norm univ + τ * ‖toEuclideanLin A v‖ := by
  have h := hA.lpNorm_le hs hρ (by norm_num) le_rfl v
  have hexp : (s : ℝ) ^ ((2 : ℝ)⁻¹ - 1) = (√(s : ℝ))⁻¹ := by
    rw [show (2 : ℝ)⁻¹ - 1 = -(1 / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
      Real.sqrt_eq_rpow]
  rw [lpNorm_two, hexp, show (2 : ℝ)⁻¹ - 1 / 2 = 0 by norm_num, Real.rpow_zero] at h
  simpa only [div_eq_mul_inv, mul_one] using h

end HasRobustNullspace

/-- **The `ℓᵖ` comparison inequality** (Foucart–Rauhut, Theorem 4.25 with `q = 2`). Under the
`ℓ²`-robust null space property of order `s ≥ 1` with `0 ≤ ρ < 1`, for `1 ≤ p ≤ 2` and all `x`,
`z`, `‖z - x‖_p ≤ C s^{1/p - 1} (‖z‖₁ - ‖x‖₁ + 2 σₛ(x)₁) + D s^{1/p - 1/2} ‖A (z - x)‖` with
`C = (1 + ρ)² / (1 - ρ)` and `D = (3 + ρ) τ / (1 - ρ)`. -/
theorem lpNorm_sub_le_of_hasRobustNullspace {A : Matrix m ι ℝ} {s : ℕ} {ρ τ p : ℝ}
    (hs : 1 ≤ s) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hA : A.HasRobustNullspace s ρ τ) (x z : EuclideanSpace ℝ ι) :
    (z - x).lpNorm p ≤
      (1 + ρ) ^ 2 / (1 - ρ) / (s : ℝ) ^ (1 - p⁻¹) *
          (z.restrictedL1Norm univ - x.restrictedL1Norm univ + 2 * x.bestSparseL1Error s) +
        (3 + ρ) * τ / (1 - ρ) * (s : ℝ) ^ (p⁻¹ - 1 / 2) *
          ‖toEuclideanLin A (z - x)‖ := by
  have hs0 : 0 < s := hs
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs0
  -- The `ℓ¹` comparison inequality at a set `T` attaining `σₛ(x)₁`.
  obtain ⟨T, hT, hσ⟩ := x.exists_restrictedL1Norm_compl_eq_bestSparseL1Error s
  have hcmp := (hasRobustNullspaceAt_iff (by linarith) hρ).1 (hA.hasRobustNullspaceAt hs0 hT) x z
  rw [hσ] at hcmp
  have hc : 0 ≤ (1 + ρ) * (s : ℝ) ^ (p⁻¹ - 1) := by positivity
  have hpow : (s : ℝ) ^ (p⁻¹ - 1 / 2) = (s : ℝ) ^ (p⁻¹ - 1) * √(s : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs']
    congr 1
    ring
  have hdiv : 1 / (s : ℝ) ^ (1 - p⁻¹) = (s : ℝ) ^ (p⁻¹ - 1) := by
    rw [one_div, ← Real.rpow_neg hs'.le, neg_sub]
  refine ((hA.lpNorm_le hs0 hρ0 hp1 hp2 (z - x)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hcmp hc) _)).trans_eq ?_
  rw [div_eq_mul_one_div _ ((s : ℝ) ^ (1 - p⁻¹)), hdiv, hpow]
  field_simp
  ring

/-- **Robustness in `ℓᵖ`** (Foucart–Rauhut, Theorem 4.22 with the constants of Theorem 4.25).
Under the `ℓ²`-robust null space property of order `s ≥ 1` with `0 ≤ ρ < 1`, let
`‖A x - y‖ ≤ η`, and let `x♯` be feasible, `‖A x♯ - y‖ ≤ η`, and minimize the `ℓ¹` norm on the
feasible set. Then for `1 ≤ p ≤ 2`,
`‖x - x♯‖_p ≤ 2 C s^{1/p - 1} σₛ(x)₁ + 2 D s^{1/p - 1/2} η` with `C = (1 + ρ)² / (1 - ρ)` and
`D = (3 + ρ) τ / (1 - ρ)`, `τ ≥ 0`. -/
theorem lpNorm_sub_le_of_isMinOn {A : Matrix m ι ℝ} {s : ℕ} {ρ τ p : ℝ}
    (hs : 1 ≤ s) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hτ : 0 ≤ τ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hA : A.HasRobustNullspace s ρ τ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ m) {η : ℝ}
    (hx : ‖toEuclideanLin A x - y‖ ≤ η) {xs : EuclideanSpace ℝ ι}
    (hxs : ‖toEuclideanLin A xs - y‖ ≤ η)
    (hmin : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ z.restrictedL1Norm univ)
      {z | ‖toEuclideanLin A z - y‖ ≤ η} xs) :
    (x - xs).lpNorm p ≤
      2 * (1 + ρ) ^ 2 / (1 - ρ) / (s : ℝ) ^ (1 - p⁻¹) * x.bestSparseL1Error s +
        2 * (3 + ρ) * τ / (1 - ρ) * (s : ℝ) ^ (p⁻¹ - 1 / 2) * η := by
  have hAv : ‖toEuclideanLin A (xs - x)‖ ≤ 2 * η := by
    rw [map_sub, show toEuclideanLin A xs - toEuclideanLin A x =
      (toEuclideanLin A xs - y) - (toEuclideanLin A x - y) by abel]
    linarith [norm_sub_le (toEuclideanLin A xs - y) (toEuclideanLin A x - y)]
  have hl1 : xs.restrictedL1Norm univ ≤ x.restrictedL1Norm univ := hmin hx
  have h := lpNorm_sub_le_of_hasRobustNullspace hs hρ0 hρ hp1 hp2 hA x xs
  rw [← lpNorm_neg, neg_sub]
  refine h.trans ?_
  -- The `ℓ¹` difference is `≤ 0` and `‖A (x♯ - x)‖ ≤ 2 η`.
  calc _ ≤ (1 + ρ) ^ 2 / (1 - ρ) / (s : ℝ) ^ (1 - p⁻¹) * (2 * x.bestSparseL1Error s) +
        (3 + ρ) * τ / (1 - ρ) * (s : ℝ) ^ (p⁻¹ - 1 / 2) * (2 * η) := by
        gcongr
        linarith
    _ = _ := by ring

/-- **Stable recovery** (Foucart–Rauhut, Thm 4.22 with the constants of Thm 4.25). Under the
`ℓ²`-robust nullspace property of order `s > 0` with `0 ≤ ρ < 1` and `τ ≥ 0`, let
`‖A β - y‖ ≤ η`, and let `β♯` be feasible, `‖A β♯ - y‖ ≤ η`, and minimize the `ℓ¹` norm on the
feasible set. Then `‖β♯ - β‖₁ ≤ C σₛ(β)₁ + D √s η` and `‖β♯ - β‖ ≤ C σₛ(β)₁ / √s + D η`, with
`C = 2 (1 + ρ)² / (1 - ρ)` and `D = 2 (3 + ρ) τ / (1 - ρ)`. -/
theorem stable_recovery {s : ℕ} (hs : 0 < s) {A : Matrix m ι ℝ} {ρ τ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1) (hτ : 0 ≤ τ) (hA : A.HasRobustNullspace s ρ τ) (β : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ m) {η : ℝ} (hβ : ‖toEuclideanLin A β - y‖ ≤ η)
    {βs : EuclideanSpace ℝ ι} (hβs : ‖toEuclideanLin A βs - y‖ ≤ η)
    (hmin : IsMinOn (fun b : EuclideanSpace ℝ ι ↦ b.restrictedL1Norm univ)
      {b | ‖toEuclideanLin A b - y‖ ≤ η} βs) :
    (βs - β).restrictedL1Norm univ ≤
        2 * (1 + ρ) ^ 2 / (1 - ρ) * β.bestSparseL1Error s +
          2 * (3 + ρ) * τ / (1 - ρ) * √(s : ℝ) * η ∧
      ‖βs - β‖ ≤ 2 * (1 + ρ) ^ 2 / (1 - ρ) * β.bestSparseL1Error s / √(s : ℝ) +
          2 * (3 + ρ) * τ / (1 - ρ) * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hβ
  have hq : 0 < √(s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
  have hσ := β.bestSparseL1Error_nonneg s
  -- The `ℓ¹` bound with `C₁ = 2 (1 + ρ) / (1 - ρ)` and `D₁ = 4 τ / (1 - ρ)`.
  have hl1 : (βs - β).restrictedL1Norm univ ≤
      2 * (1 + ρ) / (1 - ρ) * β.bestSparseL1Error s + 4 * τ / (1 - ρ) * √(s : ℝ) * η := by
    have h := restrictedL1Norm_sub_le_of_hasRobustNullspaceAt (by linarith) hρ
      (mul_nonneg hτ hq.le) (fun S hS ↦ hA.hasRobustNullspaceAt hs hS) β y hβ hβs hmin
    rw [← neg_sub, restrictedL1Norm_neg] at h
    convert h using 1
    ring
  refine ⟨hl1.trans ?_, ?_⟩
  · rw [← sub_nonneg]
    have e : 2 * (1 + ρ) ^ 2 / (1 - ρ) * β.bestSparseL1Error s +
        2 * (3 + ρ) * τ / (1 - ρ) * √(s : ℝ) * η -
        (2 * (1 + ρ) / (1 - ρ) * β.bestSparseL1Error s + 4 * τ / (1 - ρ) * √(s : ℝ) * η) =
        2 * (1 + ρ) * (ρ * β.bestSparseL1Error s + τ * √(s : ℝ) * η) / (1 - ρ) := by
      field_simp
      ring
    rw [e]
    have := mul_nonneg hρ0 hσ
    have := mul_nonneg (mul_nonneg hτ hq.le) hη
    positivity
  · -- The case `p = 2` of the `ℓᵖ` robustness bound.
    have h := lpNorm_sub_le_of_isMinOn (p := 2) hs hρ0 hρ hτ (by norm_num) le_rfl hA β y hβ hβs hmin
    have hsq : (s : ℝ) ^ (1 - (2 : ℝ)⁻¹) = √(s : ℝ) := by
      rw [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rwa [lpNorm_two, norm_sub_rev, hsq, show (2 : ℝ)⁻¹ - 1 / 2 = 0 by norm_num, Real.rpow_zero,
      mul_one, div_mul_eq_mul_div] at h

/-- **Foucart–Rauhut, Thm 6.12.** For `δ < 4/√41` there are constants `C, D > 0`, depending only
on `δ`, such that for every real matrix with the restricted isometry property of order `2s` and
constant `δ`, `s > 0`, the two bounds of `Matrix.stable_recovery` hold with `C` and `D`. -/
theorem stable_recovery_of_rip {δ : ℝ} (hδ : δ < 4 / √41) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (n p s : ℕ) (A : Matrix (Fin n) (Fin p) ℝ), 0 < s → HasRIP A (2 * s) δ →
        ∀ (β : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin n)) (η : ℝ),
          ‖toEuclideanLin A β - y‖ ≤ η →
          ∀ βs, ‖toEuclideanLin A βs - y‖ ≤ η →
            IsMinOn (fun b : EuclideanSpace ℝ (Fin p) ↦ b.restrictedL1Norm univ)
              {b | ‖toEuclideanLin A b - y‖ ≤ η} βs →
            (βs - β).restrictedL1Norm univ ≤
                C * β.bestSparseL1Error s + D * √(s : ℝ) * η ∧
              ‖βs - β‖ ≤ C * β.bestSparseL1Error s / √(s : ℝ) + D * η := by
  obtain ⟨ρ, τ, hρ0, hρ1, hτ, h⟩ := hasRobustNullspace_of_rip hδ
  exact ⟨2 * (1 + ρ) ^ 2 / (1 - ρ), 2 * (3 + ρ) * τ / (1 - ρ), by positivity, by positivity,
    fun n p s A hs hA β y η hβ βs hβs hmin ↦
      stable_recovery hs hρ0.le hρ1 hτ.le (h n p s A hA) β y hβ hβs hmin⟩

variable {A : Matrix m ι ℝ} {s : ℕ}

/-- Explicit ℓ¹ and Euclidean error bounds for every feasible ℓ¹ minimizer at noise radius
`η`, uniform over matrices with the same restricted isometry bound `0 ≤ δ < 4/√41` of order `2s`,
`s > 0`. -/
theorem HasRIP.stable_recovery_of_lt {δ : ℝ} (hA : A.HasRIP (2 * s) δ)
    (h0 : 0 ≤ δ) (hδ : δ < 4 / √41) (hs : 0 < s)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ m) {η : ℝ} (hx : ‖toEuclideanLin A x - y‖ ≤ η)
    {b : EuclideanSpace ℝ ι} (hb : ‖toEuclideanLin A b - y‖ ≤ η)
    (hmin : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ z.restrictedL1Norm univ)
      {z | ‖toEuclideanLin A z - y‖ ≤ η} b) :
    (b - x).restrictedL1Norm univ ≤
        2 * (1 + δ / (√(1 - δ ^ 2) - δ / 4)) ^ 2 / (1 - δ / (√(1 - δ ^ 2) - δ / 4)) *
          x.bestSparseL1Error s +
        2 * (3 + δ / (√(1 - δ ^ 2) - δ / 4)) * (√(1 + δ) / (√(1 - δ ^ 2) - δ / 4)) /
          (1 - δ / (√(1 - δ ^ 2) - δ / 4)) * √(s : ℝ) * η ∧
      ‖b - x‖ ≤
        2 * (1 + δ / (√(1 - δ ^ 2) - δ / 4)) ^ 2 / (1 - δ / (√(1 - δ ^ 2) - δ / 4)) *
          x.bestSparseL1Error s / √(s : ℝ) +
        2 * (3 + δ / (√(1 - δ ^ 2) - δ / 4)) * (√(1 + δ) / (√(1 - δ ^ 2) - δ / 4)) /
          (1 - δ / (√(1 - δ ^ 2) - δ / 4)) * η := by
  obtain ⟨hρ0, hρ, hτ, h⟩ := hA.hasRobustNullspace_of_lt h0 hδ
  exact stable_recovery hs hρ0 hρ hτ.le h x y hx hb hmin

/-- Below the restricted isometry threshold, an `s`-sparse vector is the unique basis
pursuit solution for its measurements. This includes order zero. -/
theorem isBasisPursuitSolution_iff_of_restrictedIsometryConstant_lt
    (hδ : A.restrictedIsometryConstant (2 * s) < 4 / √41)
    (x : EuclideanSpace ℝ ι) (hx : hammingNorm (WithLp.ofLp x) ≤ s) (b : EuclideanSpace ℝ ι) :
    A.IsBasisPursuitSolution (toEuclideanLin A x) b ↔ b = x := by
  -- The cardinality of this support is the definition of the Hamming norm.
  have hS : #{j | x j ≠ 0} ≤ s := hx
  refine (A.hasRestrictedNullspace_iff_basisPursuit {j | x j ≠ 0}).1 ?_
    x (fun j hj ↦ by simpa using hj) b
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]
    exact A.hasRestrictedNullspace_empty
  obtain ⟨_, hρ, _, hA⟩ :=
    hasRobustNullspace_of_restrictedIsometryConstant_lt (A := A) (s := s) rfl hδ
  exact (hA.hasRobustNullspaceAt hs hS).hasStableNullspace.hasRestrictedNullspace hρ

end Matrix
