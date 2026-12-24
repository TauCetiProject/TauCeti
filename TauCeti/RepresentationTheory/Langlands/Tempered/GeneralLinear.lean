/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.BoundedParameter
public import TauCeti.RepresentationTheory.Langlands.Tempered.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Analysis.Normed.Field.ZPowers

/-!
# Tempered crossed cocycles of general linear groups

For the split group `GL_n` the dual group is `GL_n(ℂ)` with trivial action, so crossed cocycles are
homomorphisms `r : Γ → GL_n(ℂ)`. This file compares the general notions with the classical ones.

* A homomorphism to `GL_n(ℂ)` is tempered exactly when it is bounded in the sense of
  `TauCeti.ClassFieldTheory.IsBoundedParameter`.
* A homomorphism to `ℂˣ` is tempered exactly when it is unitary. It is always essentially tempered,
  by `TauCeti.CrossedCocycle.isEssentiallyTempered_of_isMulCommutative`.
* If a sum of characters `χ₁ ⊕ ⋯ ⊕ χ_n` is essentially tempered, then `‖χ_i‖ = ‖χ_j‖` for all `i`
  and `j`. So `χ‖·‖^s ⊕ χ‖·‖^{-s}` is not essentially tempered for real `s ≠ 0`, and in particular
  it is not tempered.

## Main results

* `TauCeti.CrossedCocycle.isTempered_iff_isBoundedParameter`
* `TauCeti.CrossedCocycle.isTempered_iff_norm_eq_one`
* `TauCeti.CrossedCocycle.IsEssentiallyTempered.norm_eq_norm_of_diagonal`

## References

* A. Borel, *Automorphic L-functions*, §10.
-/

public section

open Matrix Set

namespace TauCeti.CrossedCocycle

variable {Γ : Type*} [Monoid Γ]

/-- A homomorphism to `GL_n(ℂ)` is tempered exactly when it is bounded. -/
theorem isTempered_iff_isBoundedParameter {Γ : Type*} [Group Γ] {n : ℕ}
    {c : CrossedCocycle (1 : Γ →* MulAut (GL (Fin n) ℂ))} :
    c.IsTempered ↔ ClassFieldTheory.IsBoundedParameter (equivMonoidHom c) := by
  rw [isTempered_iff, ClassFieldTheory.isBoundedParameter_iff, funext (equivMonoidHom_apply c)]

/-- A homomorphism to `ℂˣ` is tempered exactly when it is unitary. -/
theorem isTempered_iff_norm_eq_one {c : CrossedCocycle (1 : Γ →* MulAut ℂˣ)} :
    c.IsTempered ↔ ∀ γ, ‖(c γ : ℂ)‖ = 1 := by
  simpa only [isTempered_iff, funext (equivMonoidHom_apply c), equivMonoidHom_apply] using
    isCompact_closure_range_iff_norm_eq_one (equivMonoidHom c)

/-- The function `g ↦ g i i * g⁻¹ j j` of an invertible matrix does not change when `g` is
multiplied by a central matrix. -/
private theorem apply_mul_inv_apply_eq_of_leftRel {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) {g h : GL n ℂ} (hgh : QuotientGroup.leftRel (Subgroup.center (GL n ℂ)) g h) :
    g i i * g⁻¹ j j = h i i * h⁻¹ j j := by
  rw [QuotientGroup.leftRel_apply, GeneralLinearGroup.center_eq_range_scalar] at hgh
  obtain ⟨r, hr⟩ := hgh
  obtain rfl : h = g * GeneralLinearGroup.scalar n r := by rw [hr, mul_inv_cancel_left]
  rw [_root_.mul_inv_rev, ← map_inv]
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal,
    diagonal_mul]
  rw [mul_assoc, Units.mul_inv_cancel_left]

/-- The characters in an essentially tempered sum of characters have the same absolute value. -/
theorem IsEssentiallyTempered.norm_eq_norm_of_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {χ : Γ →* (n → ℂˣ)}
    (h : (equivMonoidHom.symm (GeneralLinearGroup.diagonal.comp χ)).IsEssentiallyTempered)
    (i j : n) (γ : Γ) : ‖(χ γ i : ℂ)‖ = ‖(χ γ j : ℂ)‖ := by
  -- It suffices to bound the ratios `χ_i / χ_j`.
  suffices hle : ∀ i j γ, ‖(χ γ i : ℂ)‖ ≤ ‖(χ γ j : ℂ)‖ from (hle i j γ).antisymm (hle j i γ)
  intro i j γ
  let F : GL n ℂ ⧸ Subgroup.center (GL n ℂ) → ℂ :=
    Quotient.lift (fun g ↦ g i i * g⁻¹ j j) fun _ _ ↦ apply_mul_inv_apply_eq_of_leftRel i j
  have hF : Continuous F := by
    refine Continuous.quotient_lift ?_ _
    exact (Units.continuous_val.matrix_elem i i).mul
      ((Units.continuous_val.comp continuous_inv).matrix_elem j j)
  obtain ⟨B, hB⟩ := ((isEssentiallyTempered_iff.1 h).image hF).isBounded.exists_norm_le
  have hratio (m : ℕ) : (‖(χ γ i : ℂ)‖ / ‖(χ γ j : ℂ)‖) ^ m ≤ B := by
    have hm := hB _ (mem_image_of_mem F (subset_closure ⟨γ ^ m, rfl⟩))
    have hval : F ((equivMonoidHom.symm (GeneralLinearGroup.diagonal.comp χ) (γ ^ m) : GL n ℂ)) =
        ((χ γ i : ℂ) / χ γ j) ^ m := by
      simp only [F, equivMonoidHom_symm_apply, MonoidHom.comp_apply, Quotient.lift_mk, ← map_inv,
        GeneralLinearGroup.coe_diagonal_apply_apply, ite_true]
      simp [div_eq_mul_inv, mul_pow]
    rwa [hval, norm_pow, norm_div] at hm
  by_contra! hlt
  have h1 : 1 < ‖(χ γ i : ℂ)‖ / ‖(χ γ j : ℂ)‖ :=
    (one_lt_div (norm_pos_iff.2 (Units.ne_zero _))).2 hlt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B h1
  exact (hratio m).not_gt hm

end TauCeti.CrossedCocycle
