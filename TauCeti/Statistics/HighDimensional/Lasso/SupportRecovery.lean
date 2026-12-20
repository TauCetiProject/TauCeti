/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DesignCol
public import TauCeti.Statistics.HighDimensional.Lasso.Basic
import TauCeti.Basic.Real.Sign

/-!
# Support recovery by the primal–dual witness

Let `y = Xβ + ε` with `β` supported in a nonempty set `S` of columns, let `X_S` be the design
restricted to the columns in `S`, `G = X_SᵀX_S / n`, and let `Π` be the orthogonal projection onto
the orthogonal complement of the column span of `X_S`. Suppose that

* `G` has smallest eigenvalue at least `c_min > 0`, stated as the quadratic-form inequality
  `c_min ‖v‖² ≤ ‖X_S v‖² / n` for every `v`;
* the mutual incoherence condition holds: `∑_{k ∈ S} |((X_SᵀX_S)⁻¹ X_SᵀX_j)ₖ| ≤ α` for every
  `j ∉ S`, with `α < 1`;
* `λ > 0` and `λ ≥ (2 / (1 - α)) |⟪X_j, Πε⟫| / n` for every `j ∉ S`.

Then the lasso has exactly one solution `β̂`, it vanishes outside `S`, and
`|β̂ⱼ - βⱼ| ≤ B` for `j ∈ S`, where `B` is the largest over `j ∈ S` of
`|(G⁻¹X_Sᵀε / n)ⱼ| + λ ∑ₖ |(G⁻¹)ⱼₖ|`. In particular `β̂ⱼ` has the sign of `βⱼ` whenever
`|βⱼ| > B`.

## Main results

* `TauCeti.lasso_support_recovery`: the deterministic support-recovery theorem for the lasso.

## Implementation notes

The proof follows the primal–dual witness construction. A solution of the lasso restricted to
the columns in `S` exists, and its extension `β̂` by zero has residual `r = y - Xβ̂` with
`|⟪X_k, r⟫| / n ≤ λ` for `k ∈ S`. For `j ∉ S`, split `⟪X_j, r⟫` along the projection onto the
column span of `X_S` and its complement: the complement part is `⟪X_j, Πε⟫`, because `r - ε` lies
in the column span, and the span part is `⟪u_j, X_Sᵀr⟫` with `u_j = (X_SᵀX_S)⁻¹X_SᵀX_j`, since the
projection of `X_j` is `X_S u_j`. Incoherence and the choice of `λ` give the strict dual
feasibility `|⟪X_j, r⟫| / n ≤ (1 + α) λ / 2 < λ`, so `β̂` satisfies the optimality conditions
of the full lasso. Every solution has the same fit (`TauCeti.IsLassoSolution.toEuclideanLin_eq`),
hence the same residual, so strict dual feasibility forces it to vanish outside `S`, and the
injectivity of `X_S` makes it equal to `β̂`. On `S`, `G(β̂ - β) = X_Sᵀ(ε - r) / n` gives the error
bound.

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, Theorem 7.21, p. 220, Lemma 7.23, p. 223, and §7.5.2, pp. 222–224.
-/

public section

noncomputable section

open Finset Matrix
open scoped RealInnerProductSpace Matrix

namespace TauCeti

variable {n : ℕ} {ι : Type*} [DecidableEq ι] {X : Matrix (Fin n) ι ℝ}
  {S : Finset ι}

omit [DecidableEq ι] in
/-- Under the quadratic-form eigenvalue bound, the design restricted to the columns in `S` is
injective. -/
private theorem injective_mulVec_submatrix {cmin : ℝ} (hcmin : 0 < cmin)
    (hmin : ∀ v : S → ℝ, cmin * ∑ k, v k ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (∑ k : S, X i k * v k) ^ 2) :
    Function.Injective (X.submatrix id (Subtype.val : S → ι)).mulVec :=
  mulVec_injective_of_mul_sum_norm_sq_le (a := (n : ℝ)⁻¹) hcmin fun v ↦ by
    simpa only [Real.norm_eq_abs, sq_abs, mulVec, dotProduct, submatrix_apply, id_eq] using hmin v

omit [DecidableEq ι] in
/-- The quadratic-form eigenvalue bound for a nonempty set of columns needs at least one
observation. -/
private theorem natCast_pos_of_mul_sum_sq_le (hS : S.Nonempty) {cmin : ℝ} (hcmin : 0 < cmin)
    (hmin : ∀ v : S → ℝ, cmin * ∑ k, v k ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (∑ k : S, X i k * v k) ^ 2) :
    (0 : ℝ) < n := by
  refine n.cast_nonneg.lt_of_ne' fun hn ↦ ?_
  have h := hmin fun _ ↦ 1
  simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hn, _root_.inv_zero,
    zero_mul] at h
  exact h.not_gt (mul_pos hcmin (Nat.cast_pos.2 (Fintype.card_pos_iff.2 hS.coe_sort)))

/-- The dual bound off the support: if `r - ε` lies in the column span `K` of `X_S`, the Gram
matrix of the columns in `S` is invertible, and `|⟪X_k, r⟫| ≤ c` for `k ∈ S`, then for `j ∉ S`,
`|⟪X_j, r⟫| ≤ |⟪X_j, Π ε⟫| + α c`, with `Π` the projection onto `Kᗮ` and `α` the incoherence
bound at `j`. -/
private theorem abs_inner_designCol_le
    (hA : IsUnit ((Xᵀ * X).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det) {α c : ℝ}
    (hc : 0 ≤ c) {j : ι}
    (hinc : ∑ k : S, |(((Xᵀ * X).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))⁻¹ *ᵥ
      (fun l : S ↦ ∑ i, X i l * X i j)) k| ≤ α)
    {ε r : EuclideanSpace ℝ (Fin n)}
    (hr : r - ε ∈ X.columnSpan S)
    (hg : ∀ k : S, |⟪X.designCol k, r⟫| ≤ c) :
    |⟪X.designCol j, r⟫| ≤ |⟪X.designCol j, (X.columnSpan S)ᗮ.starProjection ε⟫| + α * c := by
  set K := X.columnSpan S
  set u := ((Xᵀ * X).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))⁻¹ *ᵥ
    (fun l : S ↦ ∑ i, X i l * X i j) with hu
  have hε : Kᗮ.starProjection r = Kᗮ.starProjection ε := by
    have h := K.starProjection_add_starProjection_orthogonal (r - ε)
    rw [K.starProjection_eq_self_iff.2 hr, add_eq_left, map_sub, sub_eq_zero] at h
    exact h
  have hspan : ⟪X.designCol j, K.starProjection r⟫ = ∑ k : S, ⟪X.designCol k, r⟫ * u k := by
    have hP : K.starProjection (X.designCol j) =
        toEuclideanLin (X.submatrix id (Subtype.val : S → ι)) (WithLp.toLp 2 u) := by
      rw [starProjection_columnSpan_apply
        (by simpa only [conjTranspose_eq_transpose_of_trivial] using hA), hu]
      simp only [conjTranspose_eq_transpose_of_trivial, mulVec, dotProduct, transpose_apply,
        designCol_apply]
    rw [← Submodule.inner_starProjection_left_eq_right, hP, real_inner_comm,
      inner_toEuclideanLin_eq_sum]
    simp only [transpose_submatrix, toEuclideanLin_submatrix_apply, inner_designCol]
  rw [← K.starProjection_add_starProjection_orthogonal r, inner_add_right, hε, hspan, add_comm]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  calc |∑ k : S, ⟪X.designCol k, r⟫ * u k| ≤ ∑ k : S, c * |u k| :=
        (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg k) (abs_nonneg _)
    _ = c * ∑ k : S, |u k| := (mul_sum _ _ _).symm
    _ ≤ α * c := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hinc hc

variable [Fintype ι]

/-- The error bound on the support: if `β̂` and `β` vanish outside `S`, the Gram matrix of the
columns in `S` is invertible, and the residual `r = ε - X(β̂ - β)` has `|⟪X_k, r⟫| / n ≤ λ`
for `k ∈ S`, then `|β̂ⱼ - βⱼ| ≤ |(G⁻¹X_Sᵀε / n)ⱼ| + λ ∑ₖ |(G⁻¹)ⱼₖ|` with
`G = X_SᵀX_S / n`. -/
private theorem abs_sub_le_of_isUnit_det_gram {βh β : EuclideanSpace ℝ ι}
    (hβh : ∀ j ∉ S, βh j = 0) (hβ : ∀ j ∉ S, β j = 0)
    (hA : IsUnit ((Xᵀ * X).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det)
    (ε : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hg : ∀ k : S, |⟪X.designCol k, ε - toEuclideanLin X (βh - β)⟫| / n ≤ lam) (j : S) :
    |βh j - β j| ≤
      |(((n : ℝ)⁻¹ • (Xᵀ * X).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))⁻¹ *ᵥ
          fun l : S ↦ ⟪X.designCol l, ε⟫ / n) j| +
        lam * ∑ k,
          |((n : ℝ)⁻¹ • (Xᵀ * X).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))⁻¹ j k| := by
  have hn : (n : ℝ) ≠ 0 := by
    intro hn
    obtain rfl : n = 0 := Nat.cast_eq_zero.1 hn
    have : Nonempty S := ⟨j⟩
    exact hA.ne_zero (by simp [Subsingleton.elim X 0])
  set A := (Xᵀ * X).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) with hA_def
  set G := (n : ℝ)⁻¹ • A
  set d : S → ℝ := fun k ↦ βh k - β k
  set e : S → ℝ := fun l ↦ ⟪X.designCol l, ε⟫ / n
  set g : S → ℝ := fun l ↦ ⟪X.designCol l, ε - toEuclideanLin X (βh - β)⟫ / n
  have hG : IsUnit G.det := by
    rw [det_smul]
    exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ (inv_ne_zero hn))).mul hA
  have hfit : toEuclideanLin X (βh - β) =
      toEuclideanLin (X.submatrix id (Subtype.val : S → ι)) (WithLp.toLp 2 d) :=
    X.toEuclideanLin_eq_toEuclideanLin_submatrix fun j hj ↦ by simp [hβh j hj, hβ j hj]
  have hGd : G *ᵥ d = e - g := by
    ext k
    have hk : ⟪X.designCol k, toEuclideanLin X (βh - β)⟫ = (A *ᵥ d) k := by
      rw [hfit, inner_designCol, ← toEuclideanLin_submatrix_apply, hA_def,
        submatrix_mul _ _ _ _ _ Function.bijective_id, ← mulVec_mulVec]
      simp [toLpLin_apply]
    simp only [G, smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, e, g, inner_sub_right,
      hk]
    ring
  have hd : d = G⁻¹ *ᵥ e - G⁻¹ *ᵥ g := by
    rw [← mulVec_sub, ← hGd, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]
  have hgj : |(G⁻¹ *ᵥ g) j| ≤ lam * ∑ k, |G⁻¹ j k| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [abs_div, Nat.abs_cast]; exact hg k) (abs_nonneg _)
  have hdj : βh j - β j = (G⁻¹ *ᵥ e) j - (G⁻¹ *ᵥ g) j := congrFun hd j
  rw [hdj]
  exact (abs_sub _ _).trans (add_le_add le_rfl hgj)

/-- Uniqueness: if `X_S` satisfies the quadratic-form eigenvalue bound, a lasso solution `β̂`
vanishing outside `S` whose residual satisfies the strict dual bound `|⟪X_j, y - Xβ̂⟫| / n < λ`
for `j ∉ S` is the only lasso solution. -/
private theorem eq_of_isLassoSolution {y : EuclideanSpace ℝ (Fin n)} {lam cmin : ℝ}
    (hlam : 0 < lam) (hcmin : 0 < cmin)
    (hmin : ∀ v : S → ℝ, cmin * ∑ k, v k ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (∑ k : S, X i k * v k) ^ 2)
    {βh b : EuclideanSpace ℝ ι} (hβh : ∀ j ∉ S, βh j = 0) (hsol : IsLassoSolution X y lam βh)
    (hoff : ∀ j ∉ S, |toEuclideanLin Xᵀ (y - toEuclideanLin X βh) j / n| < lam)
    (hb : IsLassoSolution X y lam b) : b = βh := by
  have hfit := hb.toEuclideanLin_eq hlam.le hsol
  have hb0 (j : ι) (hj : j ∉ S) : b j = 0 := by
    by_contra hne
    have h := hoff j hj
    rw [← hfit, ((isLassoSolution_iff X y hlam.le b).1 hb j).1 hne, abs_mul, abs_of_pos hlam,
      Real.abs_sign_of_ne_zero hne, mul_one] at h
    exact lt_irrefl _ h
  rw [X.toEuclideanLin_eq_toEuclideanLin_submatrix hb0,
    X.toEuclideanLin_eq_toEuclideanLin_submatrix hβh] at hfit
  have hd := (injective_toEuclideanLin_iff _).2 (injective_mulVec_submatrix hcmin hmin) hfit
  ext j
  by_cases hj : j ∈ S
  · simpa using congrArg (fun v ↦ v ⟨j, hj⟩) hd
  · rw [hb0 j hj, hβh j hj]

/-- The restricted solution: a solution of the lasso for the design `X_S`, extended by zero
outside `S`, satisfies the optimality conditions of the full lasso at every `j ∈ S`. -/
private theorem exists_restricted_isLassoSolution (X : Matrix (Fin n) ι ℝ) (S : Finset ι)
    (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ βh : EuclideanSpace ℝ ι, (∀ j ∉ S, βh j = 0) ∧ ∀ j ∈ S,
      (βh j ≠ 0 → toEuclideanLin Xᵀ (y - toEuclideanLin X βh) j / n = lam * Real.sign (βh j)) ∧
        |toEuclideanLin Xᵀ (y - toEuclideanLin X βh) j / n| ≤ lam := by
  obtain ⟨βc, hβc⟩ := exists_isLassoSolution (X.submatrix id (Subtype.val : S → ι)) y hlam
  set βh : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ if h : j ∈ S then βc ⟨j, h⟩ else 0
  have hβh0 (j : ι) (hj : j ∉ S) : βh j = 0 := by simp [βh, hj]
  have hβhS (k : S) : βh k = βc k := by simp [βh]
  have hfit : toEuclideanLin X βh = toEuclideanLin (X.submatrix id (Subtype.val : S → ι)) βc := by
    rw [X.toEuclideanLin_eq_toEuclideanLin_submatrix hβh0]
    congr 1
    ext k
    exact hβhS k
  refine ⟨βh, hβh0, fun j hj ↦ ?_⟩
  have h := (isLassoSolution_iff _ y hlam βc).1 hβc ⟨j, hj⟩
  rw [← hfit, transpose_submatrix, toEuclideanLin_submatrix_apply, ← hβhS ⟨j, hj⟩] at h
  refine ⟨h.1, ?_⟩
  by_cases h0 : βh j = 0
  · exact h.2 h0
  · rw [h.1 h0, abs_mul, abs_of_nonneg hlam]
    exact mul_le_of_le_one_right hlam (Real.abs_sign_le_one _)

/-- **Support recovery for the lasso by the primal–dual witness.** Let `y = Xβ + ε` with `β`
vanishing outside a nonempty set `S`, let `X_S` be the design restricted to the columns in `S`,
`G = X_SᵀX_S / n`, and `Π` the orthogonal projection onto the orthogonal complement of the
column span of `X_S`. Suppose `c_min ‖v‖² ≤ ‖X_S v‖² / n` for every `v` with `c_min > 0`, the
incoherence `∑ₖ |((X_SᵀX_S)⁻¹X_SᵀX_j)ₖ| ≤ α` for `j ∉ S` with `α < 1`, `λ > 0`, and
`(2 / (1 - α)) |⟪X_j, Πε⟫| / n ≤ λ` for `j ∉ S`. Then the lasso has exactly one solution `β̂`;
it vanishes outside `S`; `|β̂ⱼ - βⱼ| ≤ B` for `j ∈ S`, where `B` is the largest over `j ∈ S` of
`|(G⁻¹X_Sᵀε / n)ⱼ| + λ ∑ₖ |(G⁻¹)ⱼₖ|`; and `β̂ⱼ` has the sign of `βⱼ` for `j ∈ S` with
`|βⱼ| > B`. -/
theorem lasso_support_recovery (X : Matrix (Fin n) ι ℝ) (S : Finset ι) (hS : S.Nonempty)
    {β : EuclideanSpace ℝ ι} (hβ : ∀ j ∉ S, β j = 0) (ε : EuclideanSpace ℝ (Fin n))
    {cmin α lam : ℝ} (hcmin : 0 < cmin)
    (hmin : ∀ v : S → ℝ, cmin * ∑ k, v k ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (∑ k : S, X i k * v k) ^ 2)
    (hα1 : α < 1)
    (hinc : ∀ j ∉ S, ∑ k : S, |(((Xᵀ * X).submatrix (Subtype.val : S → ι) Subtype.val)⁻¹ *ᵥ
      (fun l : S ↦ ∑ i, X i l * X i j)) k| ≤ α)
    (Pr : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hPr : Pr = (X.columnSpan S)ᗮ.starProjection)
    (hlam : ∀ j ∉ S, 2 / (1 - α) * (|⟪designCol X j, Pr ε⟫| / n) ≤ lam) (hlam0 : 0 < lam) :
    let G : Matrix S S ℝ := (n : ℝ)⁻¹ • (Xᵀ * X).submatrix Subtype.val Subtype.val
    let B : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.2 hS.coe_sort)
        (fun j : S ↦ |(G⁻¹ *ᵥ (fun l : S ↦ ⟪designCol X l, ε⟫ / n)) j| +
          lam * ∑ k, |G⁻¹ j k|)
    ∃ βh, (∀ b, IsLassoSolution X (toEuclideanLin X β + ε) lam b ↔ b = βh) ∧
      (∀ j ∉ S, βh j = 0) ∧ (∀ j ∈ S, |βh j - β j| ≤ B) ∧
      (∀ j ∈ S, B < |β j| → Real.sign (βh j) = Real.sign (β j)) := by
  intro G B
  subst hPr
  have hn0 : (0 : ℝ) < n := natCast_pos_of_mul_sum_sq_le hS hcmin hmin
  have hnl : 0 < n * lam := mul_pos hn0 hlam0
  have hA : IsUnit ((Xᵀ * X).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isUnit_det_submatrix_conjTranspose_mul_self (injective_mulVec_submatrix hcmin hmin)
  obtain ⟨βh, hβh0, hkkt⟩ := exists_restricted_isLassoSolution X S (toEuclideanLin X β + ε)
    hlam0.le
  set r := toEuclideanLin X β + ε - toEuclideanLin X βh
  have hg (k : S) : |⟪X.designCol k, r⟫| ≤ n * lam := by
    have h := (hkkt k k.property).2
    rwa [← inner_designCol, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), mul_comm] at h
  have hr : r - ε = toEuclideanLin X (β - βh) := by
    simp only [r, map_sub]
    abel
  have hrS : r - ε ∈ X.columnSpan S :=
    hr ▸ X.toEuclideanLin_mem_columnSpan _ fun j hj ↦ by simp [hβ j hj, hβh0 j hj]
  have hoff (j : ι) (hj : j ∉ S) : |toEuclideanLin Xᵀ r j / n| < lam := by
    have h := abs_inner_designCol_le hA hnl.le (hinc j hj) hrS hg
    have hl := hlam j hj
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos (sub_pos.2 hα1) hn0)] at hl
    rw [← inner_designCol, abs_div, Nat.abs_cast, div_lt_iff₀ hn0]
    nlinarith [mul_pos (sub_pos.2 hα1) hnl]
  have hsol : IsLassoSolution X (toEuclideanLin X β + ε) lam βh :=
    (isLassoSolution_iff X _ hlam0.le βh).2 fun j ↦ by
      by_cases hj : j ∈ S
      · exact ⟨(hkkt j hj).1, fun _ ↦ (hkkt j hj).2⟩
      · exact ⟨fun hne ↦ absurd (hβh0 j hj) hne, fun _ ↦ (hoff j hj).le⟩
  have herr (j : ι) (hj : j ∈ S) : |βh j - β j| ≤ B := by
    refine (abs_sub_le_of_isUnit_det_gram hβh0 hβ hA ε (lam := lam) (fun k ↦ ?_)
      ⟨j, hj⟩).trans
      (Finset.le_sup' (f := fun j : S ↦ |(G⁻¹ *ᵥ fun l : S ↦ ⟪X.designCol l, ε⟫ / n) j| +
        lam * ∑ k, |G⁻¹ j k|) (mem_univ (⟨j, hj⟩ : S)))
    have hεr : ε - toEuclideanLin X (βh - β) = r := by
      simp only [r, map_sub]
      abel
    rw [hεr, div_le_iff₀ hn0, mul_comm]
    exact hg k
  exact ⟨βh, fun b ↦ ⟨fun hb ↦ eq_of_isLassoSolution hlam0 hcmin hmin hβh0 hsol hoff hb,
    fun h ↦ h ▸ hsol⟩, hβh0, herr,
    fun j hj hB ↦ Real.sign_eq_of_abs_sub_lt ((herr j hj).trans_lt hB)⟩

end TauCeti
