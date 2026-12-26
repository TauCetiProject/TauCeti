/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Universal
public import TauCeti.Statistics.Spatial.Kriging.Variogram

/-!
# Variogram kriging agrees with ordinary kriging

Ordinary kriging predicts a field with an unknown constant mean: the regressor is `f ≡ 1`
(`p = 1`), and an affine predictor `c + ∑ wᵢ Z(xᵢ)` is unbiased exactly when `c = 0` and the
weights sum to `1`. For a second-order stationary field `Z` under a finite nonzero measure, the
mean squared error of such a predictor of `Z(x₀)` is `variogramMSE` of the semivariogram of `Z`.
Hence the weights summing to `1` that minimize `variogramMSE` are exactly the ordinary kriging
weights (best linear unbiased predictors) of the centred field `t ↦ Z(t) - E Z(t)`.

## Main results

* `TauCeti.isUnbiasedPredictor_one_iff`: for a field with integrable coordinates and a constant
  mean, under a finite nonzero measure, `c + ∑ wᵢ Z(xᵢ)` is an unbiased predictor for the
  regressor `f ≡ 1` exactly when `c = 0` and `∑ wᵢ = 1`.
* `TauCeti.isMinOn_variogramMSE_iff_isBLUP`: for a second-order stationary field under a finite
  nonzero measure, the weights summing to `1` that minimize `variogramMSE` of its semivariogram
  are exactly the best linear unbiased predictor weights of the centred field with `f ≡ 1`.

## References

* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd edition,
  Wiley, 2012, p. 164.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, p. 45.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- **Unbiasedness in ordinary kriging**: for a field `ε` with integrable coordinates and a
constant mean, under a finite nonzero measure, `c + ∑ wᵢ Z_β(xᵢ)` with the regressor `f ≡ 1` is
an unbiased predictor of `Z_β(x₀)` if and only if `c = 0` and `∑ wᵢ = 1`. The field need not be
centred. -/
theorem isUnbiasedPredictor_one_iff [IsFiniteMeasure P] [NeZero P] {ε : T → Ω → ℝ}
    (hε : ∀ t, Integrable (ε t) P) (hm : ∀ s t, P[ε s] = P[ε t]) (x : ι → T) (x₀ : T) (c : ℝ)
    (w : ι → ℝ) :
    IsUnbiasedPredictor P ε (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ c w ↔
      c = 0 ∧ ∑ i, w i = 1 := by
  have ha : P.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  -- the mean of the error, with `b` the value of the trend `f ⬝ β`
  have hint (b : ℝ) (β : Fin 1 → ℝ) (hb : (fun _ ↦ (1 : ℝ)) ⬝ᵥ β = b) :
      ∫ ω, ((fun _ ↦ (1 : ℝ)) ⬝ᵥ β + ε x₀ ω - c -
          ∑ i, w i * ((fun _ ↦ (1 : ℝ)) ⬝ᵥ β + ε (x i) ω)) ∂P =
        P.real Set.univ * ((1 - ∑ i, w i) * b - c) + (1 - ∑ i, w i) * P[ε x₀] := by
    have hS : Integrable (fun ω ↦ ∑ i, w i * ε (x i) ω) P :=
      integrable_finsetSum _ fun i _ ↦ (hε (x i)).const_mul (w i)
    have hE : Integrable (fun ω ↦ ε x₀ ω - ∑ i, w i * ε (x i) ω) P := (hε x₀).sub hS
    have herr (ω : Ω) : b + ε x₀ ω - c - ∑ i, w i * (b + ε (x i) ω) =
        ((1 - ∑ i, w i) * b - c) + (ε x₀ ω - ∑ i, w i * ε (x i) ω) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      ring
    simp only [hb, herr]
    rw [integral_add (integrable_const _) hE, integral_const,
      integral_sub (hε x₀) hS, integral_finsetSum _ fun i _ ↦ (hε (x i)).const_mul (w i),
      smul_eq_mul]
    simp only [integral_const_mul, hm _ x₀, ← sum_mul]
    ring
  rw [isUnbiasedPredictor_iff_forall_integral_eq_zero]
  constructor
  · intro h
    have h0 := hint 0 0 (by simp [dotProduct])
    have h1 := hint 1 1 (by simp [dotProduct])
    rw [h 0] at h0
    rw [h 1] at h1
    have hw : ∑ i, w i = 1 := by
      have : P.real Set.univ * (1 - ∑ i, w i) = 0 := by linear_combination h0 - h1
      linarith [(mul_eq_zero.1 this).resolve_left ha]
    refine ⟨?_, hw⟩
    rw [hw, sub_self, zero_mul, zero_sub, zero_mul, add_zero, mul_neg, zero_eq_neg] at h0
    exact (mul_eq_zero.1 h0).resolve_left ha
  · rintro ⟨rfl, hw⟩ β
    rw [hint _ β rfl, hw]
    ring

variable {G : Type*} [AddCommGroup G] {Z : G → Ω → ℝ}

/-- **Variogram kriging is ordinary kriging**: for a second-order stationary field `Z` under a
finite nonzero measure, weights `λ` summing to `1` minimize `variogramMSE` of the semivariogram of
`Z` over the weights summing to `1` if and only if `∑ λᵢ Z(xᵢ)` is a best linear unbiased
predictor of `Z(x₀)` for the centred field `t ↦ Z(t) - E Z(t)` with the regressor `f ≡ 1`. -/
theorem isMinOn_variogramMSE_iff_isBLUP [IsFiniteMeasure P] [NeZero P]
    (hZ : IsSecondOrderStationary Z P) (x : ι → G) (x₀ : G) (lam : ι → ℝ) :
    (IsMinOn (variogramMSE (semivariogram Z P) x x₀) {l | ∑ i, l i = 1} lam ∧
        ∑ i, lam i = 1) ↔
      IsBLUP P (fun t ω ↦ Z t ω - P[Z t]) (fun (_ : G) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ lam := by
  set ε : G → Ω → ℝ := fun t ω ↦ Z t ω - P[Z t]
  have hZi (t : G) : Integrable (Z t) P :=
    (hZ.isSecondOrderField.memLp t).integrable one_le_two
  have hε (t : G) : Integrable (ε t) P := (hZi t).sub (integrable_const _)
  have hm (s t : G) : P[ε s] = P[ε t] := by
    simp only [ε]
    rw [integral_sub (hZi s) (integrable_const _), integral_sub (hZi t) (integrable_const _),
      hZ.integral_eq s t]
  -- for weights summing to `1`, the mean squared error is `variogramMSE`, at every `β`
  have hmse (w : ι → ℝ) (hw : ∑ i, w i = 1) (β : Fin 1 → ℝ) :
      ukMSE P ε (fun (_ : G) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ β 0 w =
        variogramMSE (semivariogram Z P) x x₀ w := by
    have hF : (designMatrix (fun (_ : G) (_ : Fin 1) ↦ (1 : ℝ)) x)ᵀ *ᵥ w = fun _ ↦ 1 := by
      rw [transpose_designMatrix_mulVec]
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, hw]
    have hmean : ∑ i, w i * P[Z (x i)] = P[Z x₀] := by
      simp only [hZ.integral_eq _ x₀, ← sum_mul, hw, one_mul]
    rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε hF β, affineMSE_def,
      ← integral_sq_sub_eq_variogramMSE hZ.isIntrinsicallyStationary.1 x x₀ hw]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [ε, mul_sub, sum_sub_distrib, hmean]
    ring
  rw [isBLUP_iff_isUnbiasedPredictor_and_forall_le, isUnbiasedPredictor_one_iff hε hm,
    isMinOn_iff]
  constructor
  · rintro ⟨hmin, hlam⟩
    refine ⟨⟨rfl, hlam⟩, fun c' w' hu β ↦ ?_⟩
    obtain ⟨rfl, hw'⟩ := (isUnbiasedPredictor_one_iff hε hm x x₀ c' w').1 hu
    rw [hmse lam hlam β, hmse w' hw' β]
    exact hmin w' hw'
  · rintro ⟨⟨-, hlam⟩, hmin⟩
    refine ⟨fun v hv ↦ ?_, hlam⟩
    have h := hmin 0 v ((isUnbiasedPredictor_one_iff hε hm x x₀ 0 v).2 ⟨rfl, hv⟩) 0
    rwa [hmse lam hlam 0, hmse v hv 0] at h

end TauCeti
