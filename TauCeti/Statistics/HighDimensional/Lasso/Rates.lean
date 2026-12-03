/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.Lasso.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The lasso on the noise event: the cone condition and rates

Let `y = Xβ + ε` for a design `X : Matrix (Fin n) ι ℝ`, a parameter `β` and a noise vector `ε`,
and let `β̂` be any lasso solution (`TauCeti.IsLassoSolution`) at penalty level `λ`, with error
`Δ = β̂ - β`. The noise event says that `2 |⟪X_j, ε⟫| / n ≤ λ` for every column `X_j` of `X`,
where `⟪X_j, ε⟫` is the `j`-th coordinate of `Xᵀε`. It is the event `‖Xᵀε / n‖∞ ≤ λ / 2` of the
sources, on which the error of the lasso is controlled deterministically: every probabilistic
rate for the lasso is a bound for the probability of this event combined with the results here.

The rates compare `‖Δ_S‖₁` with the prediction error `‖XΔ‖² / n` through a design constant on the
cone `C_L(S) = {δ | ‖δ_{Sᶜ}‖₁ ≤ L ‖δ_S‖₁}`, where `‖δ_S‖₁` is the restricted `ℓ¹` norm
`EuclideanSpace.restrictedL1Norm δ S`.

## Main definitions

* `TauCeti.LassoNoiseEvent X ε λ`: the noise event `∀ j, 2 |(Xᵀε)ⱼ| / n ≤ λ`.
* `Matrix.compatibilityConstant X S L`: the compatibility constant `φ(S, L)`, the infimum of
  `|S| ‖Xδ‖² / (n ‖δ_S‖₁²)` over the nonzero `δ ∈ C_L(S)` (van de Geer, Def 2.1, where it is
  `φ̂²(L, S)`). It is `0` for `S = ∅` (`Matrix.compatibilityConstant_empty`).
* `Matrix.HasRestrictedEigenvalue X S L κ`: the restricted eigenvalue condition
  `κ ‖δ‖² ≤ ‖Xδ‖² / n` for every `δ ∈ C_L(S)` (Wainwright, Def 7.12).

## Main results

* `TauCeti.LassoNoiseEvent.abs_inner_div_le`: on the noise event,
  `|⟪ε, Xd⟫| / n ≤ (λ / 2) ‖d‖₁` for every `d`.
* `TauCeti.lasso_basic_inequality`: on the noise event,
  `‖XΔ‖² / n ≤ (λ / 2) ‖Δ‖₁ + λ (‖β‖₁ - ‖β̂‖₁)`.
* `TauCeti.lasso_slow_rate`: on the noise event, `‖XΔ‖² / n ≤ (3λ/2) ‖β‖₁ - (λ/2) ‖β̂‖₁`, with
  no sparsity or design condition.
* `TauCeti.lasso_cone`: if `β` vanishes off `S`, then on the noise event
  `‖XΔ‖² / n + (λ/2) ‖Δ_{Sᶜ}‖₁ ≤ (3λ/2) ‖Δ_S‖₁`; for `λ > 0` this places `Δ` in the cone
  `C_3(S)` (`TauCeti.lasso_restrictedL1Norm_compl_le`).
* `Matrix.compatibilityConstant_mul_sq_le`, `Matrix.le_compatibilityConstant_iff`: the
  compatibility constant is the largest `c` with `c ‖δ_S‖₁² ≤ |S| ‖Xδ‖² / n` on `C_L(S)`.
* `TauCeti.lasso_compatibility`: if `β` vanishes off `S`, `φ = φ(S, 3) > 0` and `λ > 0`, then on
  the noise event `‖XΔ‖² / n ≤ 9 λ² |S| / (4φ)` and `‖Δ‖₁ ≤ 2 λ |S| / φ` (van de Geer, Thm 2.1,
  with her `λ_ε = λ / 2`, and the `ℓ¹` bound by the argument of her Thm 2.2).
* `TauCeti.lasso_restrictedEigenvalue`: under the restricted eigenvalue condition on `C_3(S)`
  with `κ > 0`, on the noise event `‖Δ‖ ≤ 3 λ √|S| / (2κ)` (Wainwright, Thm 7.13(a), by the same
  argument; the printed constant is `3 √s λ / κ`).
* `Matrix.HasRestrictedEigenvalue.le_compatibilityConstant`: for nonempty `S` and `L ≥ 0`, the
  restricted eigenvalue constant is at most `φ(S, L)`, since `‖δ_S‖₁² ≤ |S| ‖δ‖²`.

None of the rates assumes `n ≥ 1`, and no sign of `λ` beyond the stated one: the noise event
forces `λ ≥ 0` as soon as there is a coordinate (`TauCeti.LassoNoiseEvent.nonneg`).

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, §7.3: Def 7.12 (p. 208), Thm 7.13 (p. 210), Thm 7.20 (p. 217).
* S. van de Geer, *Estimation and Testing Under Sparsity*, Lecture Notes in Mathematics 2159,
  Springer, 2016, §2.4–2.6: Def 2.1 (p. 11), Thm 2.1 (p. 12), Thm 2.2 (p. 14).

The basic inequality, the cone condition and the compatibility bounds also appear in the
lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Nonparametric/HighDimensional/Lasso.lean` (`IsLassoEstimator.norm_apply_sub_sq_div_le`,
`IsLassoEstimator.restrictedL1Norm_compl_sub_le`,
`IsLassoEstimator.norm_apply_sub_sq_div_le_of_hasCompatibility`,
`IsLassoEstimator.restrictedL1Norm_sub_le`), stated there for a noise event quantified over all
directions, a compatibility condition (`HasCompatibility`) in place of the constant, and the
`ℓ¹` constant `6` in place of `2`. The proofs here are new: they derive everything from the
variational inequality `TauCeti.IsLassoSolution.variational`.
-/

public section

noncomputable section

open Finset EuclideanSpace
open scoped RealInnerProductSpace Matrix

/-! ### The noise event -/

namespace TauCeti

variable {n : ℕ} {ι : Type*} {X : Matrix (Fin n) ι ℝ} {ε : EuclideanSpace ℝ (Fin n)}
  {lam lam' : ℝ}

/-- The noise event of the lasso: `2 |⟪X_j, ε⟫| / n ≤ λ` for every column `X_j` of the design,
where `⟪X_j, ε⟫` is the `j`-th coordinate of `Xᵀε`. -/
def LassoNoiseEvent (X : Matrix (Fin n) ι ℝ) (ε : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  ∀ j, 2 * |Matrix.toEuclideanLin Xᵀ ε j| / n ≤ lam

/-- The noise event says that `2 |(Xᵀε)ⱼ| / n ≤ λ` for every `j`. -/
theorem lassoNoiseEvent_def :
    LassoNoiseEvent X ε lam ↔ ∀ j, 2 * |Matrix.toEuclideanLin Xᵀ ε j| / n ≤ lam :=
  Iff.rfl

/-- The noise event at `λ` implies the noise event at every larger `λ'`. -/
theorem LassoNoiseEvent.mono (h : LassoNoiseEvent X ε lam) (hle : lam ≤ lam') :
    LassoNoiseEvent X ε lam' :=
  fun j ↦ (h j).trans hle

/-- Zero noise lies in the noise event at every `λ ≥ 0`. -/
theorem lassoNoiseEvent_zero (hlam : 0 ≤ lam) : LassoNoiseEvent X 0 lam :=
  fun j ↦ by simpa using hlam

/-- If there is a coordinate, the noise event forces `λ ≥ 0`. -/
theorem LassoNoiseEvent.nonneg [Nonempty ι] (h : LassoNoiseEvent X ε lam) : 0 ≤ lam :=
  le_trans (by positivity) (h (Classical.arbitrary ι))

variable [Fintype ι] [DecidableEq ι]

/-- On the noise event, `|⟪ε, Xd⟫| / n ≤ (λ / 2) ‖d‖₁` for every `d`. -/
theorem LassoNoiseEvent.abs_inner_div_le (h : LassoNoiseEvent X ε lam)
    (d : EuclideanSpace ℝ ι) :
    |⟪ε, Matrix.toEuclideanLin X d⟫| / n ≤ lam / 2 * d.restrictedL1Norm univ := by
  rw [Matrix.inner_toEuclideanLin_eq_sum, restrictedL1Norm_def, mul_sum]
  calc |∑ j, Matrix.toEuclideanLin Xᵀ ε j * d j| / n
      ≤ (∑ j, |Matrix.toEuclideanLin Xᵀ ε j| * |d j|) / n := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ j, |Matrix.toEuclideanLin Xᵀ ε j| / n * |d j| := by
        rw [sum_div]
        exact sum_congr rfl fun j _ ↦ div_mul_eq_mul_div _ _ _ |>.symm
    _ ≤ ∑ j, lam / 2 * |d j| := by
        refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hj := h j
        rw [mul_div_assoc] at hj
        linarith

/-! ### Rates on the noise event -/

variable {β βh : EuclideanSpace ℝ ι} {S : Finset ι}

/-- **The basic inequality of the lasso.** On the noise event, every lasso solution `β̂` for
`y = Xβ + ε` satisfies `‖X(β̂ - β)‖² / n ≤ (λ / 2) ‖β̂ - β‖₁ + λ (‖β‖₁ - ‖β̂‖₁)`. -/
theorem lasso_basic_inequality (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n ≤
      lam / 2 * (βh - β).restrictedL1Norm univ +
        lam * (β.restrictedL1Norm univ - βh.restrictedL1Norm univ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim βh β]
  have hv := h.variational hε.nonneg β
  rw [add_sub_cancel_left] at hv
  have hle : ⟪ε, Matrix.toEuclideanLin X (βh - β)⟫ / n ≤
      |⟪ε, Matrix.toEuclideanLin X (βh - β)⟫| / n :=
    div_le_div_of_nonneg_right (le_abs_self _) n.cast_nonneg
  linarith [hε.abs_inner_div_le (βh - β)]

/-- **The slow rate of the lasso.** On the noise event, every lasso solution `β̂` for
`y = Xβ + ε` satisfies `‖X(β̂ - β)‖² / n ≤ (3λ/2) ‖β‖₁ - (λ/2) ‖β̂‖₁`, with no sparsity or
design condition. -/
theorem lasso_slow_rate (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n ≤
      3 * lam / 2 * β.restrictedL1Norm univ - lam / 2 * βh.restrictedL1Norm univ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim βh β, restrictedL1Norm_def]
  have hb := lasso_basic_inequality hε h
  have htri : (βh - β).restrictedL1Norm univ ≤
      βh.restrictedL1Norm univ + β.restrictedL1Norm univ := by
    simpa [sub_eq_add_neg] using βh.restrictedL1Norm_add_le (-β) univ
  linarith [mul_le_mul_of_nonneg_left htri hε.nonneg]

/-- **The cone condition of the lasso.** If `β` vanishes off `S`, then on the noise event every
lasso solution `β̂` for `y = Xβ + ε` satisfies
`‖X(β̂ - β)‖² / n + (λ/2) ‖(β̂ - β)_{Sᶜ}‖₁ ≤ (3λ/2) ‖(β̂ - β)_S‖₁`. -/
theorem lasso_cone (hβ : ∀ j ∉ S, β j = 0) (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n + lam / 2 * (βh - β).restrictedL1Norm Sᶜ ≤
      3 * lam / 2 * (βh - β).restrictedL1Norm S := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim βh β]
  have hb := lasso_basic_inequality hε h
  rw [← (βh - β).restrictedL1Norm_add_restrictedL1Norm_compl S] at hb
  have hdec := restrictedL1Norm_univ_add_restrictedL1Norm_compl_le hβ (βh - β)
  rw [add_sub_cancel] at hdec
  linarith [mul_le_mul_of_nonneg_left hdec hε.nonneg]

/-- For `λ > 0`, on the noise event the error of every lasso solution lies in the cone `C_3(S)`:
`‖(β̂ - β)_{Sᶜ}‖₁ ≤ 3 ‖(β̂ - β)_S‖₁`, if `β` vanishes off `S`. -/
theorem lasso_restrictedL1Norm_compl_le (hlam : 0 < lam) (hβ : ∀ j ∉ S, β j = 0)
    (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    (βh - β).restrictedL1Norm Sᶜ ≤ 3 * (βh - β).restrictedL1Norm S := by
  have hc := lasso_cone hβ hε h
  have hP : 0 ≤ ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n := by positivity
  refine le_of_mul_le_mul_left ?_ (half_pos hlam)
  linarith

end TauCeti

/-! ### Design constants on the cone -/

namespace Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The compatibility constant `φ(S, L)` of the design `X`: the infimum of
`|S| ‖Xδ‖² / (n ‖δ_S‖₁²)` over the nonzero `δ` in the cone `‖δ_{Sᶜ}‖₁ ≤ L ‖δ_S‖₁`. If there is
no such `δ`, as for `S = ∅`, it is `0`. -/
def compatibilityConstant (X : Matrix (Fin n) ι ℝ) (S : Finset ι) (L : ℝ) : ℝ :=
  ⨅ δ : {δ : EuclideanSpace ℝ ι // δ ≠ 0 ∧ δ.restrictedL1Norm Sᶜ ≤ L * δ.restrictedL1Norm S},
    #S * ‖toEuclideanLin X δ‖ ^ 2 / (n * (δ : EuclideanSpace ℝ ι).restrictedL1Norm S ^ 2)

/-- The compatibility constant is the infimum of `|S| ‖Xδ‖² / (n ‖δ_S‖₁²)` over the nonzero `δ`
of the cone `C_L(S)`. -/
theorem compatibilityConstant_def (X : Matrix (Fin n) ι ℝ) (S : Finset ι) (L : ℝ) :
    X.compatibilityConstant S L =
      ⨅ δ : {δ : EuclideanSpace ℝ ι // δ ≠ 0 ∧
          δ.restrictedL1Norm Sᶜ ≤ L * δ.restrictedL1Norm S},
        #S * ‖toEuclideanLin X δ‖ ^ 2 / (n * (δ : EuclideanSpace ℝ ι).restrictedL1Norm S ^ 2) :=
  (rfl)

/-- The compatibility constant is nonnegative. -/
theorem compatibilityConstant_nonneg (X : Matrix (Fin n) ι ℝ) (S : Finset ι) (L : ℝ) :
    0 ≤ X.compatibilityConstant S L :=
  Real.iInf_nonneg fun _ ↦ by positivity

/-- The compatibility constant on the empty set is `0`: the cone `C_L(∅)` is `{0}`. -/
@[simp]
theorem compatibilityConstant_empty (X : Matrix (Fin n) ι ℝ) (L : ℝ) :
    X.compatibilityConstant ∅ L = 0 := by
  have : IsEmpty {δ : EuclideanSpace ℝ ι // δ ≠ 0 ∧
      δ.restrictedL1Norm ∅ᶜ ≤ L * δ.restrictedL1Norm ∅} :=
    ⟨fun δ ↦ (restrictedL1Norm_pos_of_compl_le δ.property.1 δ.property.2).ne'
      (restrictedL1Norm_empty _)⟩
  exact Real.iInf_of_isEmpty _

/-- If the compatibility constant is positive, then `S` is nonempty. -/
theorem nonempty_of_compatibilityConstant_pos {X : Matrix (Fin n) ι ℝ} {S : Finset ι} {L : ℝ}
    (h : 0 < X.compatibilityConstant S L) : S.Nonempty :=
  ne_empty_iff_nonempty.1 fun hS ↦ by simp [hS] at h

/-- **The compatibility inequality.** Every `δ` in the cone `‖δ_{Sᶜ}‖₁ ≤ L ‖δ_S‖₁` satisfies
`φ(S, L) ‖δ_S‖₁² ≤ |S| ‖Xδ‖² / n`. -/
theorem compatibilityConstant_mul_sq_le (X : Matrix (Fin n) ι ℝ) {S : Finset ι} {L : ℝ}
    {δ : EuclideanSpace ℝ ι} (hδ : δ.restrictedL1Norm Sᶜ ≤ L * δ.restrictedL1Norm S) :
    X.compatibilityConstant S L * δ.restrictedL1Norm S ^ 2 ≤
      #S * ‖toEuclideanLin X δ‖ ^ 2 / n := by
  rcases eq_or_ne δ 0 with rfl | hδ0
  · simp
  have ha := restrictedL1Norm_pos_of_compl_le hδ0 hδ
  have hle : X.compatibilityConstant S L ≤
      #S * ‖toEuclideanLin X δ‖ ^ 2 / (n * δ.restrictedL1Norm S ^ 2) :=
    ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
      (⟨δ, hδ0, hδ⟩ : {δ : EuclideanSpace ℝ ι // δ ≠ 0 ∧
        δ.restrictedL1Norm Sᶜ ≤ L * δ.restrictedL1Norm S})
  calc X.compatibilityConstant S L * δ.restrictedL1Norm S ^ 2
      ≤ #S * ‖toEuclideanLin X δ‖ ^ 2 / (n * δ.restrictedL1Norm S ^ 2) *
          δ.restrictedL1Norm S ^ 2 := by gcongr
    _ = #S * ‖toEuclideanLin X δ‖ ^ 2 / n := by
        rw [← div_div, div_mul_cancel₀ _ (by positivity)]

/-- For nonempty `S` and `L ≥ 0`, `c ≤ φ(S, L)` iff `c ‖δ_S‖₁² ≤ |S| ‖Xδ‖² / n` for every `δ` in
the cone `‖δ_{Sᶜ}‖₁ ≤ L ‖δ_S‖₁`. -/
theorem le_compatibilityConstant_iff (X : Matrix (Fin n) ι ℝ) {S : Finset ι} (hS : S.Nonempty)
    {L : ℝ} (hL : 0 ≤ L) {c : ℝ} :
    c ≤ X.compatibilityConstant S L ↔ ∀ δ : EuclideanSpace ℝ ι,
      δ.restrictedL1Norm Sᶜ ≤ L * δ.restrictedL1Norm S →
        c * δ.restrictedL1Norm S ^ 2 ≤ #S * ‖toEuclideanLin X δ‖ ^ 2 / n := by
  refine ⟨fun hc δ hδ ↦ (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
    (X.compatibilityConstant_mul_sq_le hδ), fun H ↦ ?_⟩
  obtain ⟨j, hj⟩ := hS
  -- The unit vector `e_j` with `j ∈ S` lies in the cone, so the infimum is over a nonempty set.
  have hcompl : (EuclideanSpace.single j (1 : ℝ)).restrictedL1Norm Sᶜ = 0 :=
    restrictedL1Norm_eq_zero_iff.2 fun k hk ↦ by
      simp [ne_of_mem_of_not_mem hj (mem_compl.1 hk) |>.symm]
  have : Nonempty {δ : EuclideanSpace ℝ ι // δ ≠ 0 ∧
      δ.restrictedL1Norm Sᶜ ≤ L * δ.restrictedL1Norm S} :=
    ⟨⟨EuclideanSpace.single j 1, by simp, by
      rw [hcompl]
      exact mul_nonneg hL (restrictedL1Norm_nonneg _ _)⟩⟩
  refine le_ciInf fun δ ↦ ?_
  have ha := restrictedL1Norm_pos_of_compl_le δ.property.1 δ.property.2
  rw [← div_div, le_div_iff₀ (by positivity)]
  exact H δ δ.property.2

/-- The restricted eigenvalue condition with constant `κ` on the cone `C_L(S)`:
`κ ‖δ‖² ≤ ‖Xδ‖² / n` for every `δ` with `‖δ_{Sᶜ}‖₁ ≤ L ‖δ_S‖₁`. -/
def HasRestrictedEigenvalue (X : Matrix (Fin n) ι ℝ) (S : Finset ι) (L κ : ℝ) : Prop :=
  ∀ δ : EuclideanSpace ℝ ι, δ.restrictedL1Norm Sᶜ ≤ L * δ.restrictedL1Norm S →
    κ * ‖δ‖ ^ 2 ≤ ‖toEuclideanLin X δ‖ ^ 2 / n

/-- The restricted eigenvalue condition says that `κ ‖δ‖² ≤ ‖Xδ‖² / n` on the cone `C_L(S)`. -/
theorem hasRestrictedEigenvalue_def (X : Matrix (Fin n) ι ℝ) (S : Finset ι) (L κ : ℝ) :
    X.HasRestrictedEigenvalue S L κ ↔ ∀ δ : EuclideanSpace ℝ ι,
      δ.restrictedL1Norm Sᶜ ≤ L * δ.restrictedL1Norm S →
        κ * ‖δ‖ ^ 2 ≤ ‖toEuclideanLin X δ‖ ^ 2 / n :=
  Iff.rfl

/-- For nonempty `S` and `L ≥ 0`, the restricted eigenvalue constant is at most the compatibility
constant: `κ ≤ φ(S, L)`, since `‖δ_S‖₁² ≤ |S| ‖δ‖²`. -/
theorem HasRestrictedEigenvalue.le_compatibilityConstant {X : Matrix (Fin n) ι ℝ}
    {S : Finset ι} {L κ : ℝ} (h : X.HasRestrictedEigenvalue S L κ) (hS : S.Nonempty)
    (hL : 0 ≤ L) : κ ≤ X.compatibilityConstant S L := by
  rcases lt_or_ge κ 0 with hκ | hκ
  · exact hκ.le.trans (X.compatibilityConstant_nonneg S L)
  refine (X.le_compatibilityConstant_iff hS hL).2 fun δ hδ ↦ ?_
  have h2 : δ.restrictedL1Norm S ^ 2 ≤ #S * ‖δ‖ ^ 2 := by
    calc δ.restrictedL1Norm S ^ 2 ≤ (√(#S : ℝ) * ‖δ‖) ^ 2 :=
          pow_le_pow_left₀ (restrictedL1Norm_nonneg _ _)
            (δ.restrictedL1Norm_le_sqrt_card_mul_norm S) 2
      _ = #S * ‖δ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc κ * δ.restrictedL1Norm S ^ 2 ≤ κ * (#S * ‖δ‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hκ
    _ = #S * (κ * ‖δ‖ ^ 2) := by ring
    _ ≤ #S * (‖toEuclideanLin X δ‖ ^ 2 / n) := by gcongr; exact h δ hδ
    _ = #S * ‖toEuclideanLin X δ‖ ^ 2 / n := (mul_div_assoc _ _ _).symm

end Matrix

/-! ### Rates under design conditions -/

namespace TauCeti

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : Matrix (Fin n) ι ℝ} {ε : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
  {β βh : EuclideanSpace ℝ ι} {S : Finset ι}

/-- **Lasso rates under compatibility.** If `β` vanishes off `S`, `φ = φ(S, 3) > 0` and `λ > 0`,
then on the noise event every lasso solution `β̂` for `y = Xβ + ε` satisfies the prediction bound
`‖X(β̂ - β)‖² / n ≤ 9 λ² |S| / (4φ)` and the `ℓ¹` bound `‖β̂ - β‖₁ ≤ 2 λ |S| / φ`. -/
theorem lasso_compatibility (hφ : 0 < X.compatibilityConstant S 3) (hβ : ∀ j ∉ S, β j = 0)
    (hlam : 0 < lam) (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n ≤
        9 * lam ^ 2 * #S / (4 * X.compatibilityConstant S 3) ∧
      (βh - β).restrictedL1Norm univ ≤ 2 * lam * #S / X.compatibilityConstant S 3 := by
  have hs : (0 : ℝ) < #S := by
    exact_mod_cast (Matrix.nonempty_of_compatibilityConstant_pos hφ).card_pos
  have hc := lasso_cone hβ hε h
  have hsplit := (βh - β).restrictedL1Norm_add_restrictedL1Norm_compl S
  have hcomp := X.compatibilityConstant_mul_sq_le (lasso_restrictedL1Norm_compl_le hlam hβ hε h)
  set φ := X.compatibilityConstant S 3
  set P := ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n with hPdef
  set a := (βh - β).restrictedL1Norm S
  set b := (βh - β).restrictedL1Norm Sᶜ
  rw [mul_div_assoc, ← hPdef] at hcomp
  have hP : 0 ≤ P := by positivity
  have hb : 0 ≤ b := restrictedL1Norm_nonneg _ _
  have h1 : P ≤ 3 * lam / 2 * a := by nlinarith
  constructor
  · rcases hP.eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    -- Square `P ≤ (3λ/2) a` and use `φ a² ≤ |S| P`.
    have h3 : P ^ 2 * (4 * φ) ≤ 9 * lam ^ 2 * #S * P := by
      calc P ^ 2 * (4 * φ) ≤ (3 * lam / 2 * a) ^ 2 * (4 * φ) := by gcongr
        _ = 9 * lam ^ 2 * (φ * a ^ 2) := by ring
        _ ≤ 9 * lam ^ 2 * (#S * P) := by gcongr
        _ = 9 * lam ^ 2 * #S * P := by ring
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by linarith) hpos
  · -- `2λa ≤ P + λ² |S| / φ`, from `φ a² ≤ |S| P` and the AM-GM inequality.
    have key : 2 * lam * a * φ ≤ P * φ + lam ^ 2 * #S := by
      refine le_of_mul_le_mul_right ?_ hs
      nlinarith [sq_nonneg (φ * a - lam * #S), mul_le_mul_of_nonneg_left hcomp hφ.le]
    rw [← hsplit, le_div_iff₀ hφ]
    refine le_of_mul_le_mul_left ?_ hlam
    nlinarith [mul_le_mul_of_nonneg_right hc hφ.le]

/-- **The lasso rate under a restricted eigenvalue condition.** If `β` vanishes off `S`, `X`
satisfies the restricted eigenvalue condition on `C_3(S)` with `κ > 0`, and `λ > 0`, then on the
noise event every lasso solution `β̂` for `y = Xβ + ε` satisfies `‖β̂ - β‖ ≤ 3 λ √|S| / (2κ)`. -/
theorem lasso_restrictedEigenvalue {κ : ℝ} (hκ : 0 < κ) (hRE : X.HasRestrictedEigenvalue S 3 κ)
    (hβ : ∀ j ∉ S, β j = 0) (hlam : 0 < lam) (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖βh - β‖ ≤ 3 * lam * √(#S : ℝ) / (2 * κ) := by
  have hc := lasso_cone hβ hε h
  have h1 := hRE _ (lasso_restrictedL1Norm_compl_le hlam hβ hε h)
  have h2 := (βh - β).restrictedL1Norm_le_sqrt_card_mul_norm S
  have hb : 0 ≤ (βh - β).restrictedL1Norm Sᶜ := restrictedL1Norm_nonneg _ _
  -- `κ ‖Δ‖² ≤ ‖XΔ‖² / n ≤ (3λ/2) ‖Δ_S‖₁ ≤ (3λ/2) √|S| ‖Δ‖`.
  have h3 : κ * ‖βh - β‖ ^ 2 ≤ 3 * lam / 2 * (√(#S : ℝ) * ‖βh - β‖) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * lam / 2)]
  rw [le_div_iff₀ (by positivity)]
  rcases (norm_nonneg (βh - β)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    positivity
  exact le_of_mul_le_mul_right (by linarith) hpos

end TauCeti
