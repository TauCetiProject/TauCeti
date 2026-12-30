/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.BoundedParameter
public import TauCeti.RepresentationTheory.Langlands.Tempered.Basic
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.Topology.Maps.Proper.CompactClosure
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.Basic

/-!
# Tempered crossed cocycles of general linear groups

For the split group `GL_n` the dual group is `GL_n(ℂ)` with trivial action, so crossed cocycles are
homomorphisms `r : Γ → GL_n(ℂ)`. This file compares the general notions with the classical ones.

* A homomorphism to `GL_n(ℂ)` is tempered exactly when it is bounded in the sense of
  `TauCeti.ClassFieldTheory.IsBoundedParameter`.
* A homomorphism to `ℂˣ` is tempered exactly when it is unitary. It is always essentially tempered,
  by `TauCeti.CrossedCocycle.isEssentiallyTempered_of_isMulCommutative`.
  A continuous twist makes it tempered precisely when its absolute value is continuous.
* A sum of characters is tempered exactly when each character is unitary.
* It is essentially tempered exactly when `‖χ_i‖ = ‖χ_j‖` for all `i`
  and `j`. So `χ‖·‖^s ⊕ χ‖·‖^{-s}` is not essentially tempered for real `s ≠ 0`, and in particular
  it is not tempered.

## Main results

* `TauCeti.CrossedCocycle.isTempered_iff_isBoundedParameter`
* `TauCeti.CrossedCocycle.isTempered_iff_norm_eq_one`
* `TauCeti.CrossedCocycle.isTempered_diagonal_iff`
* `TauCeti.CrossedCocycle.isEssentiallyTempered_diagonal_iff`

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

/-- A complex character admits a continuous twist making it tempered exactly when its
absolute value is continuous. The character itself need not be continuous. -/
theorem exists_continuous_mul_isTempered_iff [TopologicalSpace Γ]
    (c : CrossedCocycle (1 : Γ →* MulAut ℂˣ)) :
    (∃ a : CrossedCocycle (1 : Γ →* MulAut ℂˣ), Continuous a ∧ (a * c).IsTempered) ↔
      Continuous fun γ ↦ ‖(c γ : ℂ)‖ := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine (Units.continuous_val.comp ha.inv).norm.congr fun γ ↦ ?_
    have hγ := isTempered_iff_norm_eq_one.mp h γ
    rw [mul_apply, Units.val_mul, norm_mul] at hγ
    simp only [Function.comp_apply, Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (a γ).ne_zero)
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (a γ).ne_zero), hγ]
  · intro hc
    let b := equivMonoidHom.symm
      ((Units.map (Complex.ofRealHom.toMonoidHom.comp normHom.toMonoidHom)).comp
        (equivMonoidHom c))
    have hbγ (γ : Γ) : (b γ : ℂ) = ‖(c γ : ℂ)‖ := by
      rw [show b γ = _ from equivMonoidHom_symm_apply _ γ, MonoidHom.comp_apply,
        equivMonoidHom_apply]
      rfl
    have hb : Continuous b := by
      rw [Units.isEmbedding_val₀.continuous_iff, show Units.val ∘ b = _ from funext hbγ]
      exact Complex.continuous_ofReal.comp hc
    refine ⟨b⁻¹, ?_, isTempered_iff_norm_eq_one.mpr fun γ ↦ ?_⟩
    · rw [funext (inv_apply _)]
      exact hb.inv
    · rw [mul_apply, inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv]
      rw [hbγ, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (c γ).ne_zero)]

/-- The characters in an essentially tempered sum of characters have the same absolute value. -/
theorem IsEssentiallyTempered.norm_eq_norm_of_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {χ : Γ →* (n → ℂˣ)}
    (h : (equivMonoidHom.symm (GeneralLinearGroup.diagonal.comp χ)).IsEssentiallyTempered)
    (i j : n) (γ : Γ) : ‖(χ γ i : ℂ)‖ = ‖(χ γ j : ℂ)‖ := by
  -- It suffices to bound the ratios `χ_i / χ_j`.
  suffices hle : ∀ i j γ, ‖(χ γ i : ℂ)‖ ≤ ‖(χ γ j : ℂ)‖ from (hle i j γ).antisymm (hle j i γ)
  intro i j γ
  let F : GL n ℂ ⧸ Subgroup.center (GL n ℂ) → ℂ :=
    Quotient.lift (fun g ↦ g i i * g⁻¹ j j) fun g h hgh ↦ by
      rw [← GeneralLinearGroup.mul_apply_mul_inv_apply_of_mem_center g
        (QuotientGroup.leftRel_apply.1 hgh), mul_inv_cancel_left]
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

variable {n : Type*} [Fintype n] [DecidableEq n] {χ : Γ →* (n → ℂˣ)}

/-- A diagonal parameter is tempered exactly when each character is unitary. -/
theorem isTempered_diagonal_iff :
    (equivMonoidHom.symm (GeneralLinearGroup.diagonal.comp χ)).IsTempered ↔
      ∀ i γ, ‖(χ γ i : ℂ)‖ = 1 := by
  let χ' (i : n) := (Pi.evalMonoidHom (fun _ : n ↦ ℂˣ) i).comp χ
  rw [isTempered_iff, funext (equivMonoidHom_symm_apply (GeneralLinearGroup.diagonal.comp χ))]
  rw [MonoidHom.coe_comp, range_comp,
    (isClosedEmbedding_diagGL (ι := n) (k := ℂ)).isProperMap.isCompact_closure_image_iff,
    Pi.isCompact_closure_iff]
  exact forall_congr' fun i ↦ by
    rw [← range_comp]
    exact isCompact_closure_range_iff_norm_eq_one (χ' i)

/-- A diagonal parameter is essentially tempered exactly when all its characters have the
same absolute value. -/
theorem isEssentiallyTempered_diagonal_iff :
    (equivMonoidHom.symm (GeneralLinearGroup.diagonal.comp χ)).IsEssentiallyTempered ↔
      ∀ i j γ, ‖(χ γ i : ℂ)‖ = ‖(χ γ j : ℂ)‖ := by
  refine ⟨fun h ↦ h.norm_eq_norm_of_diagonal, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty n with h₀ | ⟨⟨j⟩⟩
  · exact (isTempered_diagonal_iff.mpr fun i ↦ isEmptyElim i).isEssentiallyTempered
  let ρ := (Pi.evalMonoidHom (fun _ : n ↦ ℂˣ) j).comp χ
  let ψ := χ / MonoidHom.pi fun _ : n ↦ ρ
  have hψ (γ : Γ) (i : n) : ψ γ i = χ γ i / χ γ j := rfl
  let s := (GeneralLinearGroup.scalar n).codRestrict (Subgroup.center (GL n ℂ)) scalar_mem_center
  let a : CrossedCocycle (1 : Γ →* MulAut (GL n ℂ)).centerAction :=
    ofMonoidHom (s.comp ρ⁻¹) (fun _ _ ↦ by
      apply Subtype.ext
      simp [MonoidHom.coe_centerAction_apply])
  have ha (γ : Γ) : (a γ : GL n ℂ) = GeneralLinearGroup.scalar n (χ γ j)⁻¹ := by
    simp [a, s, ρ]
  have he : (equivMonoidHom.symm (GeneralLinearGroup.diagonal.comp χ)).centralTwist a =
      equivMonoidHom.symm (GeneralLinearGroup.diagonal.comp ψ) := by
    apply CrossedCocycle.ext
    intro γ
    rw [centralTwist_apply, ha, equivMonoidHom_symm_apply, equivMonoidHom_symm_apply,
      MonoidHom.comp_apply, MonoidHom.comp_apply, ← diagGL_const_mul]
    apply congrArg GeneralLinearGroup.diagonal
    funext i
    rw [hψ, div_eq_mul_inv, mul_comm]
  apply IsTempered.isEssentiallyTempered_of_centralTwist (a := a)
  rw [he, isTempered_diagonal_iff]
  intro i γ
  rw [hψ, Units.val_div_eq_div_val, norm_div, h i j γ, div_self (χ γ j).norm_pos.ne']

end TauCeti.CrossedCocycle
