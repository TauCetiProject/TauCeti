/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Universal

/-!
# Invariances of kriging and exact interpolation

This file shows that the best linear unbiased predictors of universal kriging do not change
when the residual field is scaled or when all sites are translated, and that kriging
interpolates the data exactly. Write `𝐊 = obsCov P ε x`, `𝐤 = crossCov P ε x x₀` and
`𝐅 = designMatrix f x`, and write `eᵢ = Pi.single i 1` for the `i`-th unit vector.

## Main statements

* `TauCeti.obsCov_const_mul`, `TauCeti.crossCov_const_mul`: the field `cε` has covariances
  `c²𝐊` and `c²𝐤`.
* `TauCeti.obsCov_add_const`, `TauCeti.crossCov_add_const`, `TauCeti.designMatrix_add_const`:
  the covariances and the design matrix at the translated sites `xᵢ + h`.
* `TauCeti.isBLUP_const_mul_iff`: the field `cε` with `c ≠ 0` has the same best linear unbiased
  predictors as `ε`, and the mean squared error of each unbiased predictor is multiplied by `c²`
  (`TauCeti.ukMSE_const_mul`).
* `TauCeti.isBLUP_add_iff`: if the covariance of `ε` is invariant under the translation by `h`
  and `f(t + h) = M f(t)` with `M` invertible, the translation of all sites by `h` changes
  neither the best linear unbiased predictors nor their mean squared errors.
* `TauCeti.isBestAffinePredictor_single`: at a data site `x₀ = xᵢ` the observation `Z(xᵢ)` is
  a best affine predictor with mean squared error `0`, and for nonsingular `𝐊` it is the only
  one (`TauCeti.isBestAffinePredictor_single_one`, `TauCeti.affineMSE_single_one_eq_zero`,
  `TauCeti.isBestAffinePredictor_single_iff`).
* `TauCeti.isBLUP_single`: at a data site the weights `eᵢ` give a best linear unbiased
  predictor with mean squared error `0`, and for nonsingular `𝐊` they are the only ones
  (`TauCeti.isBLUP_single_one`, `TauCeti.ukMSE_single_one_eq_zero`,
  `TauCeti.isBLUP_single_iff`).

## References

* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley
  Series in Probability and Statistics, Wiley, 2012, p. 153.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer Series in Statistics,
  Springer, 2010, p. 45.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω] {p : ℕ}

section Covariances

/-- The field `cZ` has the observation covariance matrix `c²𝐊`. -/
theorem obsCov_const_mul (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) (c : ℝ) :
    obsCov P (fun t ω ↦ c * Z t ω) x = c ^ 2 • obsCov P Z x := by
  ext i j
  simp only [obsCov_apply, Matrix.smul_apply, smul_eq_mul, covariance_const_mul_left,
    covariance_const_mul_right]
  ring

/-- The field `cZ` has the cross-covariance vector `c²𝐤`. -/
theorem crossCov_const_mul (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) (x₀ : T) (c : ℝ) :
    crossCov P (fun t ω ↦ c * Z t ω) x x₀ = c ^ 2 • crossCov P Z x x₀ := by
  ext i
  simp only [crossCov_apply, Pi.smul_apply, smul_eq_mul, covariance_const_mul_left,
    covariance_const_mul_right]
  ring

/-- If the covariance of `Z` is invariant under the translation by `h`, the observation
covariance matrix at the sites `xᵢ + h` is the one at the sites `xᵢ`. -/
theorem obsCov_add_const {G : Type*} [Add G] {P : Measure Ω} {Z : G → Ω → ℝ} {h : G}
    (hcov : ∀ s t, cov[Z (s + h), Z (t + h); P] = cov[Z s, Z t; P]) (x : ι → G) :
    obsCov P Z (fun i ↦ x i + h) = obsCov P Z x := by
  ext i j
  simp only [obsCov_apply, hcov]

/-- If the covariance of `Z` is invariant under the translation by `h`, the cross-covariance
vector at the sites `xᵢ + h` and `x₀ + h` is the one at the sites `xᵢ` and `x₀`. -/
theorem crossCov_add_const {G : Type*} [Add G] {P : Measure Ω} {Z : G → Ω → ℝ} {h : G}
    (hcov : ∀ s t, cov[Z (s + h), Z (t + h); P] = cov[Z s, Z t; P]) (x : ι → G) (x₀ : G) :
    crossCov P Z (fun i ↦ x i + h) (x₀ + h) = crossCov P Z x x₀ := by
  ext i
  simp only [crossCov_apply, hcov]

/-- The field `cZ` is second order if `Z` is. -/
theorem IsSecondOrderField.const_mul {P : Measure Ω} {Z : T → Ω → ℝ}
    (hZ : IsSecondOrderField Z P) (c : ℝ) : IsSecondOrderField (fun t ω ↦ c * Z t ω) P :=
  isSecondOrderField_iff.2 fun t ↦ (hZ.memLp t).const_mul c

end Covariances

/-- If `f(t + h) = M f(t)`, the design matrix at the sites `xᵢ + h` is `𝐅Mᵀ`. -/
theorem designMatrix_add_const {G : Type*} [Add G] {f : G → Fin p → ℝ} {h : G}
    {M : Matrix (Fin p) (Fin p) ℝ} (hf : ∀ t, f (t + h) = M *ᵥ f t) (x : ι → G) :
    designMatrix f (fun i ↦ x i + h) = designMatrix f x * Mᵀ := by
  ext i j
  simp only [designMatrix_apply, hf, Matrix.mul_apply, transpose_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable [Fintype ι] {P : Measure Ω}

/-! ### Exact interpolation -/

/-- The weights `eᵢ` predict the observation `Yᵢ` itself with mean squared error `0`. -/
theorem affineMSE_single_one_eq_zero [DecidableEq ι] (P : Measure Ω) (Y : ι → Ω → ℝ) (i : ι) :
    affineMSE P Y (Y i) 0 (Pi.single i 1) = 0 := by
  simp [affineMSE_def, Pi.single_apply]

/-- The observation `Yᵢ` is a best affine predictor of itself. -/
theorem isBestAffinePredictor_single_one [DecidableEq ι] (P : Measure Ω) (Y : ι → Ω → ℝ)
    (i : ι) : IsBestAffinePredictor P Y (Y i) 0 (Pi.single i 1) :=
  isBestAffinePredictor_iff_forall_le.2 fun _ _ ↦ by
  rw [affineMSE_single_one_eq_zero, affineMSE_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For a nonsingular `𝐊`, the observation `Z(xᵢ)` is the only best affine predictor of
`Z(xᵢ)`: `c + wᵀ𝐙` is best if and only if `c = 0` and `w = eᵢ`. -/
theorem isBestAffinePredictor_single_iff [DecidableEq ι] [IsProbabilityMeasure P]
    {Z : T → Ω → ℝ} (y : ι → T) (hZ : IsSecondOrderField Z P) (i : ι)
    (hK : IsUnit (obsCov P Z y).det) (c : ℝ) (w : ι → ℝ) :
    IsBestAffinePredictor P (fun j ↦ Z (y j)) (Z (y i)) c w ↔ c = 0 ∧ w = Pi.single i 1 := by
  have hcol : obsCov P Z y *ᵥ Pi.single i 1 = crossCov P Z y (y i) := by
    ext j
    simp
  have hinj := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hK)
  rw [isBestAffinePredictor_iff y (y i) hZ c w]
  constructor
  · rintro ⟨hw, rfl⟩
    obtain rfl : w = Pi.single i 1 := hinj (hw.trans hcol.symm)
    simp
  · rintro ⟨rfl, rfl⟩
    exact ⟨hcol, by simp⟩

/-- **Exact interpolation, simple kriging**: at a data site the observation itself is a best
affine predictor, with mean squared error `0`; for nonsingular `𝐊` it is the only one. -/
theorem isBestAffinePredictor_single [DecidableEq ι] [IsProbabilityMeasure P] {Z : T → Ω → ℝ}
    (y : ι → T) (hZ : IsSecondOrderField Z P) (i : ι) :
    IsBestAffinePredictor P (fun j ↦ Z (y j)) (Z (y i)) 0 (Pi.single i 1) ∧
      affineMSE P (fun j ↦ Z (y j)) (Z (y i)) 0 (Pi.single i 1) = 0 ∧
      (IsUnit (obsCov P Z y).det → ∀ c w,
        IsBestAffinePredictor P (fun j ↦ Z (y j)) (Z (y i)) c w ↔
          c = 0 ∧ w = Pi.single i 1) :=
  ⟨isBestAffinePredictor_single_one P _ i, affineMSE_single_one_eq_zero P _ i,
    isBestAffinePredictor_single_iff y hZ i⟩

/-- At a data site `x₀ = xᵢ` the weights `eᵢ` have mean squared error `0` at every `β`. -/
theorem ukMSE_single_one_eq_zero [DecidableEq ι] (P : Measure Ω) (ε : T → Ω → ℝ)
    (f : T → Fin p → ℝ) (y : ι → T) (i : ι) (β : Fin p → ℝ) :
    ukMSE P ε f y (y i) β 0 (Pi.single i 1) = 0 := by
  rw [ukMSE_eq_affineMSE]
  exact affineMSE_single_one_eq_zero P (fun j ω ↦ f (y j) ⬝ᵥ β + ε (y j) ω) i

/-- At a data site `x₀ = xᵢ` the weights `eᵢ` give a best linear unbiased predictor. -/
theorem isBLUP_single_one [DecidableEq ι] (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ)
    (y : ι → T) (i : ι) : IsBLUP P ε f y (y i) (Pi.single i 1) := by
  refine isBLUP_iff_isUnbiasedPredictor_and_forall_le.2
    ⟨isUnbiasedPredictor_iff_forall_integral_eq_zero.2 fun β ↦ ?_, fun _ _ _ β ↦ ?_⟩
  · simp [Pi.single_apply]
  · rw [ukMSE_single_one_eq_zero, ukMSE_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For a centred second-order residual field with nonsingular `𝐊`, at a data site `x₀ = xᵢ`
the weights `eᵢ` are the only weights of a best linear unbiased predictor. -/
theorem isBLUP_single_iff [DecidableEq ι] [IsFiniteMeasure P] [NeZero P] {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} (y : ι → T) (hε : IsSecondOrderField ε P) (hc : ∀ t, P[ε t] = 0)
    (i : ι) (hK : IsUnit (obsCov P ε y).det) (w : ι → ℝ) :
    IsBLUP P ε f y (y i) w ↔ w = Pi.single i 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isBLUP_single_one P ε f y i⟩
  obtain ⟨μ, hKw, hw⟩ := (isBLUP_iff y (y i) hε hc w).1 h
  have hcol : obsCov P ε y *ᵥ Pi.single i 1 = crossCov P ε y (y i) := by
    ext j
    simp
  have hFe : (designMatrix f y)ᵀ *ᵥ Pi.single i 1 = f (y i) := by
    ext j
    simp
  -- `d = w − eᵢ` satisfies `𝐅ᵀd = 0` and `𝐊d = −𝐅μ`, so `dᵀ𝐊d = −(𝐅ᵀd)ᵀμ = 0`.
  have hFd : (designMatrix f y)ᵀ *ᵥ (w - Pi.single i 1) = 0 := by
    rw [mulVec_sub, hw, hFe, sub_self]
  have hKd : obsCov P ε y *ᵥ (w - Pi.single i 1) = -(designMatrix f y *ᵥ μ) := by
    rw [mulVec_sub, hcol, ← hKw]
    abel
  have hq : star (w - Pi.single i 1) ⬝ᵥ obsCov P ε y *ᵥ (w - Pi.single i 1) = 0 := by
    rw [star_trivial, hKd, dotProduct_neg, ← dotProduct_transpose_mulVec, hFd, dotProduct_zero,
      neg_zero]
  by_contra hne
  exact ((posDef_obsCov_of_isUnit_det hε y hK).dotProduct_mulVec_pos
    (sub_ne_zero.2 hne)).ne' hq

/-- **Exact interpolation, universal kriging**: at a data site the observation itself is a
best linear unbiased predictor, with mean squared error `0`; for nonsingular `𝐊` it is the only
one. -/
theorem isBLUP_single [DecidableEq ι] [IsFiniteMeasure P] [NeZero P] {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} (y : ι → T) (hε : IsSecondOrderField ε P) (hc : ∀ t, P[ε t] = 0)
    (i : ι) :
    IsBLUP P ε f y (y i) (Pi.single i 1) ∧
      (∀ β, ukMSE P ε f y (y i) β 0 (Pi.single i 1) = 0) ∧
      (IsUnit (obsCov P ε y).det → ∀ w, IsBLUP P ε f y (y i) w ↔ w = Pi.single i 1) :=
  ⟨isBLUP_single_one P ε f y i, ukMSE_single_one_eq_zero P ε f y i,
    isBLUP_single_iff y hε hc i⟩

/-! ### Scaling -/

/-- For weights with `𝐅ᵀw = f(x₀)`, the field `cε` multiplies the mean squared error by
`c²`. -/
theorem ukMSE_const_mul (ε : T → Ω → ℝ) {f : T → Fin p → ℝ} {y : ι → T} {y₀ : T} (c : ℝ)
    {w : ι → ℝ} (hw : (designMatrix f y)ᵀ *ᵥ w = f y₀) (β : Fin p → ℝ) :
    ukMSE P (fun t ω ↦ c * ε t ω) f y y₀ β 0 w = c ^ 2 * ukMSE P ε f y y₀ β 0 w := by
  rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P _ hw,
    ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P _ hw, affineMSE_def, affineMSE_def,
    ← integral_const_mul]
  congr 1
  funext ω
  have hs : ∑ i, w i * (c * ε (y i) ω) = c * ∑ i, w i * ε (y i) ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp only [hs]
  ring

/-- **Scaling**: multiplying the residual field by `c ≠ 0` (the covariance by `c² > 0`)
leaves the best linear unbiased predictors unchanged and multiplies the mean squared error of
every unbiased predictor by `c²`. -/
theorem isBLUP_const_mul_iff [IsFiniteMeasure P] [NeZero P] {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} (y : ι → T) (y₀ : T) (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) {c : ℝ} (hc0 : c ≠ 0) (w : ι → ℝ) :
    (IsBLUP P (fun t ω ↦ c * ε t ω) f y y₀ w ↔ IsBLUP P ε f y y₀ w) ∧
      ((designMatrix f y)ᵀ *ᵥ w = f y₀ → ∀ β,
        ukMSE P (fun t ω ↦ c * ε t ω) f y y₀ β 0 w = c ^ 2 * ukMSE P ε f y y₀ β 0 w) := by
  refine ⟨?_, fun hw β ↦ ukMSE_const_mul ε c hw β⟩
  have hc' : ∀ t, P[fun ω ↦ c * ε t ω] = 0 := fun t ↦ by rw [integral_const_mul, hc t, mul_zero]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  rw [isBLUP_iff y y₀ (hε.const_mul c) hc' w, isBLUP_iff y y₀ hε hc w, obsCov_const_mul,
    crossCov_const_mul]
  constructor
  · rintro ⟨μ, hμ, hw⟩
    refine ⟨(c ^ 2)⁻¹ • μ, ?_, hw⟩
    rw [← smul_right_inj hc2, ← hμ, smul_add, mulVec_smul, smul_smul, mul_inv_cancel₀ hc2,
      one_smul, smul_mulVec]
  · rintro ⟨μ, hμ, hw⟩
    exact ⟨c ^ 2 • μ, by rw [smul_mulVec, mulVec_smul, ← smul_add, hμ], hw⟩

/-! ### Translation -/

/-- **Translation invariance**: if the covariance of the residual field is invariant
under the translation by `h` and the span of the regressors is too (`f(t + h) = M f(t)` with
`M` invertible), translating all sites by `h` leaves the best linear unbiased predictors and
their mean squared errors unchanged. -/
theorem isBLUP_add_iff {G : Type*} [Add G] [IsFiniteMeasure P] [NeZero P] (x : ι → G) (x₀ : G)
    {ε : G → Ω → ℝ} {f : G → Fin p → ℝ} (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (h : G) (hcov : ∀ s t, cov[ε (s + h), ε (t + h); P] = cov[ε s, ε t; P])
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsUnit M.det) (hf : ∀ t, f (t + h) = M *ᵥ f t)
    (w : ι → ℝ) :
    (IsBLUP P ε f (fun i ↦ x i + h) (x₀ + h) w ↔ IsBLUP P ε f x x₀ w) ∧
      (IsBLUP P ε f x x₀ w →
        ∀ β, ukMSE P ε f (fun i ↦ x i + h) (x₀ + h) β 0 w = ukMSE P ε f x x₀ β 0 w) := by
  have hMu : IsUnit M := (isUnit_iff_isUnit_det M).2 hM
  have hFw : (designMatrix f (fun i ↦ x i + h))ᵀ *ᵥ w = f (x₀ + h) ↔
      (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
    rw [designMatrix_add_const hf, transpose_mul, transpose_transpose, ← mulVec_mulVec, hf]
    exact (mulVec_injective_iff_isUnit.2 hMu).eq_iff
  refine ⟨?_, fun hB β ↦ ?_⟩
  · rw [isBLUP_iff _ _ hε hc, isBLUP_iff x x₀ hε hc, obsCov_add_const hcov,
      crossCov_add_const hcov, hFw, designMatrix_add_const hf]
    constructor
    · rintro ⟨μ, hμ, hw⟩
      exact ⟨Mᵀ *ᵥ μ, by rwa [mulVec_mulVec], hw⟩
    · rintro ⟨μ, hμ, hw⟩
      obtain ⟨ν, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_transpose _).2 hMu) μ
      exact ⟨ν, by rwa [← mulVec_mulVec], hw⟩
  · have hw := ((isUnbiasedPredictor_iff x x₀ hε hc 0 w).1 hB.isUnbiasedPredictor).2
    have hvar : Var[ε (x₀ + h); P] = Var[ε x₀; P] := by
      rw [← covariance_self (hε.memLp (x₀ + h)).aemeasurable,
        ← covariance_self (hε.memLp x₀).aemeasurable, hcov]
    rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε (hFw.2 hw),
      ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε hw,
      affineMSE_zero_eq_of_integral_eq_zero (fun i ↦ x i + h) (x₀ + h) hε hc,
      affineMSE_zero_eq_of_integral_eq_zero x x₀ hε hc, obsCov_add_const hcov,
      crossCov_add_const hcov, hvar]

end TauCeti
