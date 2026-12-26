/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.MotionGroup.Translation
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Translation
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Intertwiners between the circle models

Let `U` and `U'` realize the circle models `T_R` and `T_{R'}` of the plane motion group on
`L²` of the circle, for complex frequencies `R` and `R'`. This file determines when they are
equivalent: a bounded operator with bounded inverse intertwining them exists exactly when
`R'² = R²`.

Every bounded intertwiner `A` commutes with the rotations, whose weights `-n` on the Fourier
modes `e_n` have multiplicity one, so `A e_n = a_n e_n`. Differentiating the intertwining
relation along a translation and comparing the coefficients of `e_{n ± 1}` in the ladder
identity gives `R a_{n+1} = R' a_n` and `R a_{n-1} = R' a_n`, hence `(R'² - R²) a_n = 0`.
Conversely, the half-turn `f ↦ f(· + π)` intertwines `T_R` and `T_{-R}`.

## Main results

* `TauCeti.MotionGroup.IsCircleRealization.apply_fourierLp_eq_smul_of_intertwines`: a bounded
  intertwiner is diagonal in the Fourier basis.
* `TauCeti.MotionGroup.IsCircleRealization.mul_fourierCoeff_add_one_of_intertwines` and
  `TauCeti.MotionGroup.IsCircleRealization.mul_fourierCoeff_sub_one_of_intertwines`: the
  recurrences for its diagonal entries.
* `TauCeti.MotionGroup.IsCircleRealization.sq_eq_sq_of_intertwines`: a nonzero bounded intertwiner
  from `T_R` to `T_{R'}` forces `R'² = R²`.
* `TauCeti.MotionGroup.IsCircleRealization.translateLp_pi_intertwines`: the half-turn intertwines
  `T_R` and `T_{-R}`.
* `TauCeti.MotionGroup.IsCircleRealization.exists_continuousLinearEquiv_intertwines_iff`:
  realizations of `T_R` and `T_{R'}` are equivalent by a bounded operator with bounded inverse
  exactly when `R'² = R²`.

None of the statements assumes `R` or `R'` nonzero, or the realizations unitary.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  vol. 1, §4.1.2, pp. 166–167.
* W. Miller, Jr., *Lie Theory and Special Functions*, §3-8, Lemma 3.2, pp. 74–75.
-/

public noncomputable section

open Complex MeasureTheory Matrix.SpecialOrthogonalGroup
open scoped Real

namespace TauCeti.MotionGroup.IsCircleRealization

local instance intertwinerTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * π)
local notation "σ" => AddCircle.haarAddCircle (T := 2 * π)
local notation "H" => Lp ℂ 2 σ
local notation "𝔢" => AddCircle.fourierLp (T := 2 * π) 2

variable {R R' : ℂ} {U U' : ContRepresentation ℂ (MotionGroup 2) H} {A : H →L[ℂ] H}

/-- **Intertwiners are diagonal.** A bounded intertwiner between realizations of two circle
models sends each Fourier mode `e_n` to a multiple of itself. -/
theorem apply_fourierLp_eq_smul_of_intertwines (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization R' U') (hA : ∀ g v, A (U g v) = U' g (A v)) (n : ℤ) :
    A (𝔢 n) = AddCircle.fourierCoeff (A (𝔢 n)) n • 𝔢 n := by
  refine eq_fourierCoeff_smul_fourierLp_of_translateLp_eq (by simp) fun θ ↦ ?_
  induction θ using QuotientAddGroup.induction_on with | «H» θ =>
  have h := hA ⟨1, planeRotation (-θ)⟩ (𝔢 n)
  rw [hU.apply_rotation_fourierLp, hU'.apply_rotation, map_smul, AddCircle.coe_neg,
    neg_neg] at h
  rw [← h, AddCircle.fourier_coe_two_pi]
  push_cast
  ring_nf

/-- The ladder identity transported through an intertwiner with diagonal entries `a_n`:
`(iR/2)(a_{n+1} e_{n+1} + a_{n-1} e_{n-1}) = a_n (iR'/2)(e_{n+1} + e_{n-1})`. -/
private theorem ladder_of_intertwines (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization R' U') (hA : ∀ g v, A (U g v) = U' g (A v)) (n : ℤ) :
    (I * R / 2) • (AddCircle.fourierCoeff (A (𝔢 (n + 1))) (n + 1) • 𝔢 (n + 1) +
        AddCircle.fourierCoeff (A (𝔢 (n - 1))) (n - 1) • 𝔢 (n - 1) : H) =
      AddCircle.fourierCoeff (A (𝔢 n)) n •
        (I * R' / 2) • (𝔢 (n + 1) + 𝔢 (n - 1) : H) := by
  have hd := hU.hasDerivAt_translation_fourierLp 0 n
  have hd' := hU'.hasDerivAt_translation_fourierLp 0 n
  simp only [ofReal_zero, zero_mul, neg_zero, exp_zero, one_smul] at hd hd'
  have hA' := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have horbit : (A.restrictScalars ℝ) ∘ (fun t : ℝ ↦ U (planePolar t 0 0) (𝔢 n)) =
      fun t ↦ AddCircle.fourierCoeff (A (𝔢 n)) n • U' (planePolar t 0 0) (𝔢 n) := by
    funext t
    rw [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', hA]
    conv_lhs => rw [hU.apply_fourierLp_eq_smul_of_intertwines hU' hA n, map_smul]
  rw [horbit] at hA'
  have h := hA'.unique (hd'.const_smul (AddCircle.fourierCoeff (A (𝔢 n)) n))
  rwa [ContinuousLinearMap.coe_restrictScalars', map_smul, map_add,
    hU.apply_fourierLp_eq_smul_of_intertwines hU' hA (n + 1),
    hU.apply_fourierLp_eq_smul_of_intertwines hU' hA (n - 1)] at h

/-- Read off the coefficient of one Fourier mode in the transported ladder identity. -/
private theorem mul_fourierCoeff_of_intertwines (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization R' U') (hA : ∀ g v, A (U g v) = U' g (A v)) (n k : ℤ)
    (hk : k = n + 1 ∨ k = n - 1) :
    R * AddCircle.fourierCoeff (A (𝔢 k)) k = R' * AddCircle.fourierCoeff (A (𝔢 n)) n := by
  have h := congrArg (fourierCoeffCLM (T := 2 * π) (E := ℂ) 2 k)
    (ladder_of_intertwines hU hU' hA n)
  have hne : n + 1 ≠ n - 1 := by omega
  have hI : I / 2 ≠ 0 := div_ne_zero I_ne_zero two_ne_zero
  apply mul_left_cancel₀ hI
  rcases hk with rfl | rfl <;>
  · simp only [map_smul, map_add, fourierCoeffCLM_apply, fourierCoeff_fourierLp, smul_eq_mul,
      hne, hne.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h
    linear_combination h

/-- **Raising recurrence.** For a bounded intertwiner from `T_R` to `T_{R'}` with diagonal entries
`a_n`, `R a_{n+1} = R' a_n`. -/
theorem mul_fourierCoeff_add_one_of_intertwines (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization R' U') (hA : ∀ g v, A (U g v) = U' g (A v)) (n : ℤ) :
    R * AddCircle.fourierCoeff (A (𝔢 (n + 1))) (n + 1) =
      R' * AddCircle.fourierCoeff (A (𝔢 n)) n :=
  mul_fourierCoeff_of_intertwines hU hU' hA n _ (.inl rfl)

/-- **Lowering recurrence.** For a bounded intertwiner from `T_R` to `T_{R'}` with diagonal entries
`a_n`, `R a_{n-1} = R' a_n`. -/
theorem mul_fourierCoeff_sub_one_of_intertwines (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization R' U') (hA : ∀ g v, A (U g v) = U' g (A v)) (n : ℤ) :
    R * AddCircle.fourierCoeff (A (𝔢 (n - 1))) (n - 1) =
      R' * AddCircle.fourierCoeff (A (𝔢 n)) n :=
  mul_fourierCoeff_of_intertwines hU hU' hA n _ (.inr rfl)

/-- **Inequivalence of the circle models.** A nonzero bounded intertwiner from a realization
of `T_R` to one of `T_{R'}` exists only when `R'² = R²`. -/
theorem sq_eq_sq_of_intertwines (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization R' U') (hA : ∀ g v, A (U g v) = U' g (A v)) (hA₀ : A ≠ 0) :
    R' ^ 2 = R ^ 2 := by
  by_contra hne
  refine hA₀ (ContinuousLinearMap.ext_on (s := Set.range 𝔢)
    ((Submodule.dense_iff_topologicalClosure_eq_top).mpr
      (AddCircle.span_fourierLp_closure_eq_top (by simp))) ?_)
  rintro - ⟨n, rfl⟩
  have h₁ := hU.mul_fourierCoeff_add_one_of_intertwines hU' hA n
  have h₂ := hU.mul_fourierCoeff_sub_one_of_intertwines hU' hA (n + 1)
  rw [add_sub_cancel_right] at h₂
  have h : (R' ^ 2 - R ^ 2) * AddCircle.fourierCoeff (A (𝔢 n)) n = 0 := by
    linear_combination (-R') * h₁ - R * h₂
  rw [hU.apply_fourierLp_eq_smul_of_intertwines hU' hA n,
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne), zero_smul]
  simp

/-- **The half-turn intertwines `T_R` and `T_{-R}`.** For realizations of `T_R` and `T_{-R}`,
translation by `π` carries the action of `T_R` to that of `T_{-R}`. -/
theorem translateLp_pi_intertwines (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization (-R) U') (g : MotionGroup 2) (v : H) :
    Measure.translateLp σ 2 (π : 𝕋) (U g v) =
      U' g (Measure.translateLp σ 2 (π : 𝕋) v) := by
  refine Lp.ext ?_
  have hshift := (measurePreserving_sub_right σ (rotAngleHom g.right).toAdd)
    |>.quasiMeasurePreserving.ae_eq_comp (Measure.coeFn_translateLp (π : 𝕋) v)
  filter_upwards [Measure.coeFn_translateLp (π : 𝕋) (U g v),
    (measurePreserving_add_right σ (π : 𝕋)).quasiMeasurePreserving.ae_eq_comp
      (hU.ae_eq g v),
    hU'.ae_eq g (Measure.translateLp σ 2 (π : 𝕋) v), hshift] with ψ h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₂ h₄
  rw [h₁, h₂, h₃, ← congrFun (circleAction_neg R g v) ψ, circleAction_apply, circleAction_apply,
    h₄]

/-- **Equivalence classes of the circle models.** Realizations of `T_R` and `T_{R'}` are
intertwined by a bounded operator with bounded inverse exactly when `R'² = R²`. -/
theorem exists_continuousLinearEquiv_intertwines_iff (hU : IsCircleRealization R U)
    (hU' : IsCircleRealization R' U') :
    (∃ A : H ≃L[ℂ] H, ∀ g v, A (U g v) = U' g (A v)) ↔ R' ^ 2 = R ^ 2 := by
  constructor
  · rintro ⟨A, hA⟩
    refine hU.sq_eq_sq_of_intertwines hU' (A := A) hA fun h ↦ ?_
    have h₀ : A (𝔢 0) = 0 := by
      simp [← ContinuousLinearEquiv.coe_coe, h]
    rw [A.map_eq_zero_iff] at h₀
    simpa [h₀] using norm_fourierLp (T := 2 * π) 2 0
  · intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
    · exact ⟨.refl ℂ H, fun g v ↦ by
        simp only [ContinuousLinearEquiv.refl_apply, hU'.unique hU]⟩
    -- The half-turn, as a complex-linear isometric equivalence of `L²`.
    let T : H ≃L[ℂ] H := (Lp.compMeasurePreservingₗᵢEquiv ℂ
      (measurePreserving_add_right σ (π : 𝕋)) (measurePreserving_add_right σ (-(π : 𝕋)))
      (.of_eq (funext fun ψ ↦ by simp))).toContinuousLinearEquiv
    have hT (v : H) : T v = Measure.translateLp σ 2 (π : 𝕋) v :=
      Lp.ext ((Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ v).trans
        (Measure.coeFn_translateLp (π : 𝕋) v).symm)
    exact ⟨T, fun g v ↦ by rw [hT, hT, hU.translateLp_pi_intertwines hU' g v]⟩

end TauCeti.MotionGroup.IsCircleRealization
