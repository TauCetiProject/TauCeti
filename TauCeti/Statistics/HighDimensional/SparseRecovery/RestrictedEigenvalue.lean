/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity

/-!
# The compatibility constant and the restricted eigenvalue condition

A design `X : Matrix (Fin n) ι ℝ` acts on `EuclideanSpace ℝ ι` by `Matrix.toEuclideanLin X`. The
error bounds of `ℓ¹`-penalized estimators such as the lasso compare `‖δ_S‖₁` with the prediction
error `‖Xδ‖² / n` on the cone `C_L(S) = {δ | ‖δ_{Sᶜ}‖₁ ≤ L ‖δ_S‖₁}`, where `‖δ_S‖₁` is the
restricted `ℓ¹` norm `EuclideanSpace.restrictedL1Norm δ S`. This file defines the two design
constants on the cone used for this comparison.

## Main definitions

* `Matrix.compatibilityConstant X S L`: the compatibility constant `φ(S, L)`, the infimum of
  `|S| ‖Xδ‖² / (n ‖δ_S‖₁²)` over the nonzero `δ ∈ C_L(S)` (van de Geer, Def 2.1, where it is
  `φ̂²(L, S)`). It is `0` for `S = ∅` (`Matrix.compatibilityConstant_empty`).
* `Matrix.HasRestrictedEigenvalue X S L κ`: the restricted eigenvalue condition
  `κ ‖δ‖² ≤ ‖Xδ‖² / n` for every `δ ∈ C_L(S)` (Wainwright, Def 7.12).

## Main results

* `Matrix.compatibilityConstant_mul_sq_le`, `Matrix.le_compatibilityConstant_iff`: for nonempty
  `S` and `L ≥ 0`, the compatibility constant is the largest `c` with
  `c ‖δ_S‖₁² ≤ |S| ‖Xδ‖² / n` on `C_L(S)`.
* `Matrix.compatibilityConstant_anti`, `Matrix.HasRestrictedEigenvalue.mono`: both constants
  weaken as the cone grows.
* `Matrix.HasRestrictedEigenvalue.le_compatibilityConstant`: for nonempty `S` and `L ≥ 0`, the
  restricted eigenvalue constant is at most `φ(S, L)`, since `‖δ_S‖₁² ≤ |S| ‖δ‖²`.

## References

* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, §7.3: Def 7.12 (p. 208).
* S. van de Geer, *Estimation and Testing Under Sparsity*, Lecture Notes in Mathematics 2159,
  Springer, 2016, §2.4: Def 2.1 (p. 11).
-/

public section

noncomputable section

open Finset EuclideanSpace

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

/-- The compatibility constant is antitone in `L ≥ 0`: a larger cone gives a smaller constant,
`φ(S, L') ≤ φ(S, L)` for `0 ≤ L ≤ L'`. -/
theorem compatibilityConstant_anti (X : Matrix (Fin n) ι ℝ) (S : Finset ι) {L L' : ℝ}
    (hL0 : 0 ≤ L) (hL : L ≤ L') : X.compatibilityConstant S L' ≤ X.compatibilityConstant S L := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  exact (X.le_compatibilityConstant_iff hS hL0).2 fun δ hδ ↦ X.compatibilityConstant_mul_sq_le
    (hδ.trans (mul_le_mul_of_nonneg_right hL (restrictedL1Norm_nonneg _ _)))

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

/-- Under the restricted eigenvalue condition, `κ ‖δ‖² ≤ ‖Xδ‖² / n` for every `δ` in the cone
`‖δ_{Sᶜ}‖₁ ≤ L ‖δ_S‖₁`. -/
theorem HasRestrictedEigenvalue.mul_norm_sq_le {X : Matrix (Fin n) ι ℝ} {S : Finset ι}
    {L κ : ℝ} (h : X.HasRestrictedEigenvalue S L κ) {δ : EuclideanSpace ℝ ι}
    (hδ : δ.restrictedL1Norm Sᶜ ≤ L * δ.restrictedL1Norm S) :
    κ * ‖δ‖ ^ 2 ≤ ‖toEuclideanLin X δ‖ ^ 2 / n :=
  h δ hδ

/-- The restricted eigenvalue condition passes to smaller cones and smaller constants: it holds
for `L' ≤ L` and `κ' ≤ κ` if it holds for `L` and `κ`. -/
theorem HasRestrictedEigenvalue.mono {X : Matrix (Fin n) ι ℝ} {S : Finset ι} {L L' κ κ' : ℝ}
    (h : X.HasRestrictedEigenvalue S L κ) (hL : L' ≤ L) (hκ : κ' ≤ κ) :
    X.HasRestrictedEigenvalue S L' κ' := fun δ hδ ↦
  (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans
    (h δ (hδ.trans (mul_le_mul_of_nonneg_right hL (restrictedL1Norm_nonneg _ _))))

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
