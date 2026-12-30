/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent
public import TauCeti.RepresentationTheory.HyperbolicMotionGroup.Realization
import TauCeti.Analysis.Fourier.ComplexMeasure.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Irreducibility of the hyperbola model of `ISO(1,1)`

For purely imaginary `R` let `U_R` be the realization on `L²(ℝ)` of the hyperbola model
`(T_R(g) Φ)(θ) = e^{-R (a₁ cosh θ - a₂ sinh θ)} Φ(θ - s)`, `g = (a, s)`, of the pseudo-Euclidean
motion group. For `R ≠ 0` it is topologically irreducible, and a nonzero bounded operator
intertwines `U_R` with `U_R'` only when `R = R'`; in particular `U_R` and `U_{-R}` are inequivalent.
For `R = 0` the translations act trivially and the boosts act by the translations of `L²(ℝ)`, so
the model is the regular representation of `ℝ`, which is reducible.

Both results for `R ≠ 0` use that the points `R (cosh θ, sinh θ)`, for `R ≠ 0` imaginary, determine
`R` and `θ`, together with the uniqueness of Fourier integrals of integrable densities.

## Main results

* `TauCeti.ISO11.IsHyperbolaRealization.isTopologicallyIrreducible_iff`: the realization of the
  hyperbola model with parameter `R` is topologically irreducible exactly when `R ≠ 0`.
* `TauCeti.ISO11.IsHyperbolaRealization.apply_eq_translateLp`: for `R = 0` the motion `(a, s)` acts
  as the translation by `s`.
* `TauCeti.ISO11.IsHyperbolaRealization.eq_of_contIntertwiningMap_ne_zero`: a nonzero bounded
  intertwining operator between two realizations forces equal parameters.
* `TauCeti.ISO11.IsHyperbolaRealization.unitarilyEquivalent_iff`: two realizations are unitarily
  equivalent exactly when their parameters are equal.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.2.3, pp. 173–175.
-/

public section

noncomputable section

open Complex MeasureTheory Measure Set
open scoped ContRepresentation FourierTransform InnerProductSpace

namespace TauCeti.ISO11

local notation "H" => Lp ℂ 2 (volume : Measure ℝ)

variable {R R' : ℂ} {U V : ContRepresentation ℂ ISO11 H}

/-- The frequency of the multiplier with parameter `iρ` at `θ`: the multiplier of the translation
by `a` is the character of `a` at this point of the plane. -/
private def frequency (ρ θ : ℝ) : ℂ := ⟨ρ * Real.cosh θ, -(ρ * Real.sinh θ)⟩

private theorem continuous_frequency (ρ : ℝ) : Continuous (frequency ρ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
    Continuous fun θ : ℝ ↦ (ρ * Real.cosh θ, -(ρ * Real.sinh θ)))

/-- For `ρ ≠ 0` the frequency determines both the parameter and the point. -/
private theorem eq_and_eq_of_frequency_eq {ρ ρ' θ θ' : ℝ} (hρ : ρ ≠ 0)
    (h : frequency ρ θ = frequency ρ' θ') : ρ = ρ' ∧ θ = θ' := by
  have hc : ρ * Real.cosh θ = ρ' * Real.cosh θ' := congrArg re h
  have hs : ρ * Real.sinh θ = ρ' * Real.sinh θ' := neg_injective (congrArg im h)
  -- the hyperbolas are level sets of the invariant form, and the first coordinate has the sign of
  -- the parameter
  have hsq : ρ ^ 2 = ρ' ^ 2 := by
    linear_combination (ρ * Real.cosh θ + ρ' * Real.cosh θ') * hc -
      (ρ * Real.sinh θ + ρ' * Real.sinh θ') * hs - ρ ^ 2 * Real.cosh_sq θ +
      ρ' ^ 2 * Real.cosh_sq θ'
  obtain rfl : ρ = ρ' := (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_right fun hneg ↦ by
    have : ρ' * (Real.cosh θ + Real.cosh θ') = 0 := by
      rw [hneg] at hc
      linear_combination -hc
    refine hρ ?_
    rw [hneg, (mul_eq_zero.1 this).resolve_right
      (add_pos (Real.cosh_pos θ) (Real.cosh_pos θ')).ne', neg_zero]
  exact ⟨rfl, Real.sinh_injective (mul_left_cancel₀ hρ hs)⟩

/-- For `R = iρ` the multiplier of a translation is a character of the plane, evaluated at the
frequency. -/
private theorem hyperbolaMultiplier_eq_fourierChar (hR : R.re = 0) (ξ : ℂ) (θ : ℝ) :
    hyperbolaMultiplier R ⟨(2 * Real.pi * ξ.re, 2 * Real.pi * ξ.im), 0⟩ θ =
      𝐞 (-⟪frequency R.im θ, ξ⟫_ℝ) := by
  have hR' : R = R.im * I := by simpa [hR] using (re_add_im R).symm
  rw [hyperbolaMultiplier_def, Real.fourierChar_apply, Complex.inner]
  congr 1
  nth_rw 1 [hR']
  simp only [frequency, mul_re, conj_re, conj_im]
  push_cast
  ring

/-- If the integrals of two integrable functions against the multipliers of all translations agree,
for two different imaginary parameters of which the first is nonzero, then the first function
vanishes almost everywhere. -/
private theorem ae_eq_zero_of_forall_integral_hyperbolaMultiplier_eq (hR : R.re = 0)
    (hR' : R'.re = 0) (hR0 : R ≠ 0) (hne : R ≠ R') {F G : ℝ → ℂ} (hF : Integrable F)
    (hG : Integrable G) (h : ∀ a : ℝ × ℝ, ∫ θ, hyperbolaMultiplier R ⟨a, 0⟩ θ * F θ =
      ∫ θ, hyperbolaMultiplier R' ⟨a, 0⟩ θ * G θ) : F =ᵐ[volume] 0 := by
  have hρ : R.im ≠ 0 := fun h0 ↦ hR0 (Complex.ext hR h0)
  have hinj : Function.Injective (frequency R.im) := fun _ _ hθ ↦
    (eq_and_eq_of_frequency_eq hρ hθ).2
  refine hF.ae_eq_zero_of_forall_setIntegral_eq_zero fun t ht _ ↦ ?_
  have ht' := (continuous_frequency R.im).measurableEmbedding hinj |>.measurableSet_image.2 ht
  have hkey := setIntegral_preimage_eq_of_forall_integral_fourierChar hF hG
    (continuous_frequency R.im).aemeasurable (continuous_frequency R'.im).aemeasurable
    (fun ξ ↦ by
      simpa only [hyperbolaMultiplier_eq_fourierChar hR, hyperbolaMultiplier_eq_fourierChar hR']
        using h (2 * Real.pi * ξ.re, 2 * Real.pi * ξ.im)) ht'
  -- the two frequency curves are disjoint
  have hempty : frequency R'.im ⁻¹' (frequency R.im '' t) = ∅ := by
    refine eq_empty_of_forall_notMem fun θ' ⟨θ, _, hθ⟩ ↦ hne ?_
    exact Complex.ext (hR.trans hR'.symm) (eq_and_eq_of_frequency_eq hρ hθ).1
  rwa [hinj.preimage_image, hempty, setIntegral_empty] at hkey

/-- The matrix coefficients of a realization at the motion `(a, s)`: the translation by `a` enters
only through the multiplier. -/
private theorem IsHyperbolaRealization.inner_apply (hU : IsHyperbolaRealization R U) (f h : H)
    (a : ℝ × ℝ) (s : ℝ) :
    ⟪h, U ⟨a, s⟩ f⟫_ℂ = ∫ θ, hyperbolaMultiplier R ⟨a, 0⟩ θ * ⟪h θ, U ⟨0, s⟩ f θ⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hU.ae_eq ⟨a, s⟩ f, hU.ae_eq ⟨0, s⟩ f] with θ h₁ h₂
  rw [h₁, h₂, hyperbolaAction_boost, hyperbolaAction_apply, ← smul_eq_mul, inner_smul_right,
    hyperbolaMultiplier_def, hyperbolaMultiplier_def]

/-- For `R ≠ 0`, a vector orthogonal to the orbit of a nonzero vector is zero. -/
private theorem IsHyperbolaRealization.eq_zero_of_forall_inner_apply_eq_zero
    (hU : IsHyperbolaRealization R U) (hR : R ≠ 0) {f h : H} (hf : f ≠ 0)
    (hfh : ∀ g, ⟪h, U g f⟫_ℂ = 0) : h = 0 := by
  -- every translate of `f` vanishes almost everywhere on the support of `h`
  have hs (s : ℝ) : ∀ᵐ θ : ℝ, f (θ - s) = 0 ∨ h θ = 0 := by
    filter_upwards [hU.ae_eq ⟨0, s⟩ f, ae_eq_zero_of_forall_integral_hyperbolaMultiplier_eq
      (R' := 0) hU.re_eq_zero zero_re hR hR (L2.integrable_inner (𝕜 := ℂ) h (U ⟨0, s⟩ f))
      (integrable_zero ℝ ℂ volume) fun a ↦
        (hU.inner_apply f h a s).symm.trans ((hfh _).trans (by simp))]
      with θ h₁ h₂
    simpa [h₁] using h₂
  have hsupp (k : H) : NullMeasurableSet {θ | k θ ≠ 0} :=
    (Lp.aestronglyMeasurable k).nullMeasurableSet_support
  have : NeZero (volume.restrict {θ : ℝ | f θ ≠ 0}) := ⟨fun h0 ↦ hf <|
    (Lp.eq_zero_iff_ae_eq_zero).2 (ae_iff.2 (Measure.restrict_eq_zero.1 h0))⟩
  refine (Lp.eq_zero_iff_ae_eq_zero).2 (ae_iff.2 ?_)
  refine measure_eq_zero_of_ae_ae_add_notMem (ν := volume.restrict {θ : ℝ | f θ ≠ 0}) (hsupp h)
    (.of_forall fun s ↦ (ae_restrict_iff'₀ (hsupp f)).2 ?_)
  filter_upwards [(measurePreserving_add_left volume s).quasiMeasurePreserving.ae (hs s)]
    with θ hθ hfθ hhθ
  rw [add_sub_cancel_left] at hθ
  exact hθ.elim hfθ hhθ

/-- The indicator function of the unit interval, a nonzero vector of `L²(ℝ)`. -/
private def unitIndicator : H :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (by simp) 1

private theorem coeFn_unitIndicator :
    (unitIndicator : ℝ → ℂ) =ᵐ[volume] (Ioc 0 1).indicator fun _ ↦ 1 :=
  indicatorConstLp_coeFn

private theorem unitIndicator_ne_zero : unitIndicator ≠ 0 :=
  fun h ↦ by simpa using indicatorConstLp_eq_zero_iff.1 h

/-- For `R = 0` the motion `(a, s)` acts in the realization of the hyperbola model as the
translation by `s`: the model is the regular representation of `ℝ`, inflated to `ISO(1,1)`. -/
theorem IsHyperbolaRealization.apply_eq_translateLp (hU : IsHyperbolaRealization 0 U) (g : ISO11)
    (f : H) : U g f = translateLp volume 2 (-g.s) f := by
  refine Lp.ext ?_
  filter_upwards [hU.ae_eq g f, coeFn_translateLp (-g.s) f] with θ h h'
  rw [h, h', hyperbolaAction_apply, hyperbolaMultiplier_zero, one_mul, Function.comp_apply,
    sub_eq_add_neg]

/-- **Irreducibility of the hyperbola model.** The realization on `L²(ℝ)` of the hyperbola model
with parameter `R`, which exists only for purely imaginary `R`, is topologically irreducible
exactly when `R ≠ 0`. -/
theorem IsHyperbolaRealization.isTopologicallyIrreducible_iff (hU : IsHyperbolaRealization R U) :
    U.IsTopologicallyIrreducible ↔ R ≠ 0 := by
  refine ⟨?_, fun hR ↦ ?_⟩
  · -- for `R = 0` the operators commute, so an irreducible realization would act by scalars
    rintro hirr rfl
    obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hU.isUnitary (T := U ⟨0, 1⟩) fun g ↦ by
      ext1 f
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hU.apply_eq_translateLp]
      rw [← LinearIsometryEquiv.trans_apply, ← translateLp_add, add_comm, translateLp_add,
        LinearIsometryEquiv.trans_apply]
    -- but the unit translate of the indicator function of `(0, 1]` vanishes on `(0, 1]`
    have hshift : translateLp volume 2 (-1) unitIndicator = c • unitIndicator := by
      simpa [hU.apply_eq_translateLp] using congr($hc unitIndicator)
    have hc0 : c = 0 := by
      have hae : ∀ᵐ θ : ℝ, θ ∈ Ioc (0 : ℝ) 1 → c = 0 := by
        filter_upwards [coeFn_translateLp (-1) unitIndicator, coeFn_unitIndicator,
          (measurePreserving_add_right volume (-1 : ℝ)).quasiMeasurePreserving.ae_eq_comp
            coeFn_unitIndicator, Lp.coeFn_smul c unitIndicator] with θ h₁ h₂ h₃ h₄ hθ
        have hθ' : θ + -1 ∉ Ioc (0 : ℝ) 1 := fun h ↦ by linarith [h.1, hθ.2]
        rw [hshift, h₄, Pi.smul_apply, h₂, h₃, Function.comp_apply, indicator_of_mem hθ,
          indicator_of_notMem hθ', smul_eq_mul, mul_one] at h₁
        exact h₁
      by_contra hc0
      have hnull : volume (Ioc (0 : ℝ) 1) = 0 :=
        measure_mono_null (fun θ hθ ↦ mt (· hθ) hc0) (ae_iff.1 hae)
      simp at hnull
    rw [hc0, zero_smul] at hshift
    exact unitIndicator_ne_zero ((LinearIsometryEquiv.map_eq_zero_iff _).1 hshift)
  · have : Nontrivial H := ⟨_, 0, unitIndicator_ne_zero⟩
    refine U.isTopologicallyIrreducible_iff_forall_closed_invariant.2 ⟨this, fun W hW hinv ↦ ?_⟩
    have : CompleteSpace W := hW.completeSpace_coe
    refine or_iff_not_imp_left.2 fun hbot ↦ Submodule.orthogonal_eq_bot_iff.1 ?_
    obtain ⟨f, hfW, hf⟩ := W.ne_bot_iff.1 hbot
    refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
    exact hU.eq_zero_of_forall_inner_apply_eq_zero hR hf fun g ↦
      Submodule.inner_left_of_mem_orthogonal (hinv g f hfW) hh

/-- A nonzero bounded operator that intertwines two realizations of the hyperbola model exists only
when their parameters are equal. In particular, for `R ≠ 0` the parameters `R` and `-R` give
inequivalent representations. -/
theorem IsHyperbolaRealization.eq_of_contIntertwiningMap_ne_zero (hU : IsHyperbolaRealization R U)
    (hV : IsHyperbolaRealization R' V) {T : U →ⁱL V} (hT : T ≠ 0) : R = R' := by
  by_contra hne
  obtain ⟨f, hf⟩ : ∃ f, T f ≠ 0 := DFunLike.exists_ne hT
  let h := T.adjoint hU.isUnitary hV.isUnitary (T f)
  have hadj (v : H) : ⟪h, v⟫_ℂ = ⟪T f, T v⟫_ℂ := by
    simp only [h]
    rw [T.adjoint_apply, ContinuousLinearMap.adjoint_inner_left]
    simp
  -- the coefficients of `f`, `T† T f` in `U` are those of `T f`, `T f` in `V`
  have hcoeff (a : ℝ × ℝ) :
      ∫ θ, hyperbolaMultiplier R ⟨a, 0⟩ θ * ⟪h θ, U ⟨0, 0⟩ f θ⟫_ℂ =
        ∫ θ, hyperbolaMultiplier R' ⟨a, 0⟩ θ * ⟪T f θ, V ⟨0, 0⟩ (T f) θ⟫_ℂ := by
    rw [← hU.inner_apply, ← hV.inner_apply, hadj, T.isIntertwining]
  have hF := L2.integrable_inner (𝕜 := ℂ) h (U ⟨0, 0⟩ f)
  have hG := L2.integrable_inner (𝕜 := ℂ) (T f) (V ⟨0, 0⟩ (T f))
  -- so one of the two integrands vanishes, and `‖T f‖ ^ 2` is the integral of either
  have hone : (⟨0, 0⟩ : ISO11) = 1 := by ext <;> simp
  have hzero : ⟪T f, T f⟫_ℂ = 0 := by
    by_cases hR : R = 0
    · have hG0 := ae_eq_zero_of_forall_integral_hyperbolaMultiplier_eq hV.re_eq_zero hU.re_eq_zero
        (fun h0 ↦ hne (hR.trans h0.symm)) (Ne.symm hne) hG hF fun a ↦ (hcoeff a).symm
      rw [L2.inner_def]
      simpa [hone] using integral_eq_zero_of_ae hG0
    · have hF0 := ae_eq_zero_of_forall_integral_hyperbolaMultiplier_eq hU.re_eq_zero hV.re_eq_zero
        hR hne hF hG hcoeff
      rw [← hadj, L2.inner_def]
      simpa [hone] using integral_eq_zero_of_ae hF0
  exact hf (inner_self_eq_zero.1 hzero)

/-- Two realizations of the hyperbola model are unitarily equivalent exactly when their parameters
are equal. -/
theorem IsHyperbolaRealization.unitarilyEquivalent_iff (hU : IsHyperbolaRealization R U)
    (hV : IsHyperbolaRealization R' V) : U.UnitarilyEquivalent V ↔ R = R' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨e⟩ := h.nonempty_equiv
    refine hU.eq_of_contIntertwiningMap_ne_zero hV (T := e.toContIntertwiningMap) fun he ↦ ?_
    exact unitIndicator_ne_zero (e.map_eq_zero_iff.1 congr($he _))
  · rintro rfl
    rw [hU.unique hV]

end TauCeti.ISO11
