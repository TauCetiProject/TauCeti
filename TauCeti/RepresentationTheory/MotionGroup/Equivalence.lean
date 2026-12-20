/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.MotionGroup.Realization
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Translation
import TauCeti.RepresentationTheory.MotionGroup.Translation

/-!
# Equivalence classes of the circle models

For complex `R` and `R'`, the circle models `T_R` and `T_{R'}` of the plane motion group on `L²` of
the circle are intertwined by a bounded operator with bounded inverse exactly when `R'² = R²`. If
`R'² ≠ R²`, there is no nonzero bounded intertwiner at all. The cases `R = 0` and `R' = 0` are
included.

## Main definitions

* `TauCeti.MotionGroup.halfTurn`: translation of the argument by `π`, as a unitary operator.

## Main results

* `TauCeti.MotionGroup.IsCircleRealization.sq_eq_sq_of_intertwines`: a nonzero bounded operator
  intertwining `T_R` with `T_{R'}` forces `R'² = R²`.
* `TauCeti.MotionGroup.IsCircleRealization.halfTurn_intertwines`: the half-turn operator
  intertwines `T_R` with `T_{-R}`.
* `TauCeti.MotionGroup.IsCircleRealization.nonempty_intertwiner_iff`: `T_R` and `T_{R'}` are
  intertwined by a continuous linear equivalence exactly when `R'² = R²`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.1.2, pp. 166–167.
* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §3-8, pp. 73–75.
-/

public noncomputable section

open AddCircle Complex MeasureTheory Matrix.SpecialOrthogonalGroup
open scoped Real

namespace TauCeti.MotionGroup

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * π)
local notation "σ" => haarAddCircle (T := 2 * π)
local notation "H" => Lp ℂ 2 σ

/-- Translation of the argument by the half-turn `π`, as a unitary operator on `L²` of the circle:
`(halfTurn f)(ψ) = f(ψ + π)`. -/
def halfTurn : H ≃ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right σ (π : 𝕋))
    (measurePreserving_add_right σ (-(π : 𝕋))) (.of_eq (funext fun ψ ↦ neg_add_cancel_right ψ _))

/-- The half-turn operator translates representatives by `π`. -/
theorem coeFn_halfTurn (f : H) : (halfTurn f : 𝕋 → ℂ) =ᵐ[σ] fun ψ ↦ f (ψ + (π : 𝕋)) := by
  rw [halfTurn, Lp.compMeasurePreservingₗᵢEquiv_apply]
  exact Lp.coeFn_compMeasurePreserving f _

/-- The half-turn operator is the translation by `π`. -/
theorem halfTurn_eq_translateLp (f : H) : halfTurn f = Measure.translateLp σ 2 (π : 𝕋) f :=
  Lp.ext ((coeFn_halfTurn f).trans (Measure.coeFn_translateLp _ f).symm)

namespace IsCircleRealization

variable {R R' : ℂ} {U U' : ContRepresentation ℂ (MotionGroup 2) H}

/-- A bounded intertwiner of circle models maps each Fourier mode to a multiple of itself. -/
private theorem apply_fourierLp_eq_smul (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization R' U') {A : H →L[ℂ] H} (hA : ∀ g v, A (U g v) = U' g (A v))
    (n : ℤ) :
    A (AddCircle.fourierLp 2 n) =
      AddCircle.fourierCoeff (A (AddCircle.fourierLp 2 n)) n • AddCircle.fourierLp 2 n := by
  rw [← fourierModeLp_eq_smul_fourierLp]
  refine eq_fourierModeLp_of_forall_translateLp_eq fun θ ↦ ?_
  induction θ using QuotientAddGroup.induction_on with | «H» θ =>
  -- Rotations act on both sides through translations, and on the mode with weight `-n`.
  have h := hA ⟨1, planeRotation (-θ)⟩ (AddCircle.fourierLp 2 n)
  rw [hU.apply_rotation_fourierLp, hU'.apply_rotation, map_smul, AddCircle.coe_neg, neg_neg] at h
  rw [← h, fourier_coe_two_pi]
  simp only [ofReal_neg, mul_neg, neg_mul, neg_neg]

/-- The ladder relation for the diagonal entries `a n` of a bounded intertwiner of `T_R` with
`T_{R'}`: `R a_{n+1} = R' a_n` and `R a_{n-1} = R' a_n`. -/
private theorem mul_succ_eq_and_mul_pred_eq (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization R' U') {A : H →L[ℂ] H} (hA : ∀ g v, A (U g v) = U' g (A v))
    {a : ℤ → ℂ} (ha : ∀ n, A (AddCircle.fourierLp 2 n) = a n • AddCircle.fourierLp 2 n) (n : ℤ) :
    R * a (n + 1) = R' * a n ∧ R * a (n - 1) = R' * a n := by
  -- Differentiate the intertwining relation along the translations in the direction `0`.
  have h₁ := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hU.hasDerivAt_translation_fourierLp 0 n)
  have h₂ := (hU'.hasDerivAt_translation_fourierLp 0 n).const_smul (a n)
  have h := h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', hA, ha, map_smul,
      Pi.smul_apply]))
  simp only [ofReal_zero, zero_mul, neg_zero, exp_zero, one_smul,
    ContinuousLinearMap.coe_restrictScalars', map_smul, map_add, ha] at h
  -- Compare the coefficients of the modes `n + 1` and `n - 1`.
  have hcoeff (m : ℤ) := congrArg (fourierCoeffCLM 2 m) h
  simp only [map_smul, map_add, fourierCoeffCLM_apply, fourierCoeff_fourierLp, smul_eq_mul]
    at hcoeff
  have hne : n + 1 ≠ n - 1 := by omega
  have hp := hcoeff (n + 1)
  have hm := hcoeff (n - 1)
  simp only [hne, hne.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hp hm
  have hI : I / 2 ≠ 0 := div_ne_zero I_ne_zero two_ne_zero
  exact ⟨mul_left_cancel₀ hI (by linear_combination hp),
    mul_left_cancel₀ hI (by linear_combination hm)⟩

/-- **Inequivalence of circle models.** If a nonzero bounded operator intertwines a realization of
`T_R` with a realization of `T_{R'}`, then `R'² = R²`. -/
theorem sq_eq_sq_of_intertwines (hU : IsCircleRealization R U) (hU' : IsCircleRealization R' U')
    {A : H →L[ℂ] H} (hA₀ : A ≠ 0) (hA : ∀ g v, A (U g v) = U' g (A v)) : R' ^ 2 = R ^ 2 := by
  have ha := hU.apply_fourierLp_eq_smul hU' hA
  obtain ⟨n, hn⟩ : ∃ n, A (AddCircle.fourierLp 2 n) ≠ 0 := by
    by_contra! h
    refine hA₀ (ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2
        (AddCircle.span_fourierLp_closure_eq_top (p := 2) ENNReal.ofNat_ne_top)) ?_)
    rintro _ ⟨n, rfl⟩
    simpa only [zero_apply] using h n
  have hcoeff : AddCircle.fourierCoeff (A (AddCircle.fourierLp 2 n)) n ≠ 0 := fun h ↦
    hn (by rw [ha n, h, zero_smul])
  have hup := (hU.mul_succ_eq_and_mul_pred_eq hU' hA ha n).1
  have hdown := (hU.mul_succ_eq_and_mul_pred_eq hU' hA ha (n + 1)).2
  rw [add_sub_cancel_right] at hdown
  exact mul_right_cancel₀ hcoeff (by linear_combination -R' * hup - R * hdown)

/-- The half-turn intertwines every realization of `T_R` with every realization of `T_{-R}`. -/
theorem halfTurn_intertwines (hU : IsCircleRealization R U) (hU' : IsCircleRealization (-R) U')
    (g : MotionGroup 2) (f : H) : halfTurn (U g f) = U' g (halfTurn f) := by
  refine Lp.ext ?_
  have hπ := (measurePreserving_add_right σ (π : 𝕋)).quasiMeasurePreserving
  filter_upwards [coeFn_halfTurn (U g f), hπ.ae_eq_comp (hU.ae_eq g f),
    hU'.ae_eq g (halfTurn f),
    multiplierAction_congr_ae (circleMultiplier (-R)) (tendsto_smul_ae σ g⁻¹) (coeFn_halfTurn f)]
    with ψ h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃, circleAction_eq_multiplierAction (-R), h₄, ← circleAction_eq_multiplierAction,
    circleAction_neg]

/-- **Equivalence classes of the circle models.** Realizations of `T_R` and `T_{R'}` are
intertwined by a bounded operator with bounded inverse exactly when `R'² = R²`. -/
theorem nonempty_intertwiner_iff (hU : IsCircleRealization R U) (hU' : IsCircleRealization R' U') :
    (∃ A : H ≃L[ℂ] H, ∀ g v, A (U g v) = U' g (A v)) ↔ R' ^ 2 = R ^ 2 := by
  constructor
  · rintro ⟨A, hA⟩
    refine hU.sq_eq_sq_of_intertwines hU' (A := (A : H →L[ℂ] H)) (fun h ↦ ?_)
      (by simpa only [ContinuousLinearEquiv.coe_coe] using hA)
    have h₀ : A (AddCircle.fourierLp 2 0) = 0 := by
      simpa only [ContinuousLinearEquiv.coe_coe, zero_apply] using
        DFunLike.congr_fun h (AddCircle.fourierLp 2 0)
    have hnorm := norm_fourierLp (T := 2 * π) (p := 2) 0
    rw [A.map_eq_zero_iff.1 h₀, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
    · exact ⟨.refl ℂ H, fun g v ↦ by simp only [hU.unique hU', ContinuousLinearEquiv.refl_apply]⟩
    · exact ⟨halfTurn.toContinuousLinearEquiv, fun g v ↦ by
        simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          hU.halfTurn_intertwines hU']⟩

end IsCircleRealization

end TauCeti.MotionGroup
