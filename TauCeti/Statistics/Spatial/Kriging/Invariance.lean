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

* `TauCeti.obsCov_add_const`, `TauCeti.crossCov_add_const`, `TauCeti.designMatrix_add_const`:
  the covariances and the design matrix at the translated sites `xᵢ + h`.
* `TauCeti.isBLUP_const_mul_iff`: the field `cε` with `c ≠ 0` has the same best linear unbiased
  predictors as `ε`, and for weights with `𝐅ᵀw = f(x₀)` the mean squared error is multiplied by
  `c²` (`TauCeti.ukMSE_const_mul`). No integrability and no centring of `ε` is needed: the error for
  `cε` at the trend parameter `cβ` is `c` times the error for `ε` at `β`
  (`TauCeti.ukMSE_const_mul_smul`, `TauCeti.isUnbiasedPredictor_const_mul_iff`).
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

/-- For a second-order residual field with nonsingular `𝐊`, at a data site `x₀ = xᵢ` the
weights `eᵢ` are the only weights of a best linear unbiased predictor. -/
theorem isBLUP_single_iff [DecidableEq ι] [IsFiniteMeasure P] {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} (y : ι → T) (hε : IsSecondOrderField ε P) (i : ι)
    (hK : IsUnit (obsCov P ε y).det) (w : ι → ℝ) :
    IsBLUP P ε f y (y i) w ↔ w = Pi.single i 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isBLUP_single_one P ε f y i⟩
  -- At `β = 0` the error `ε(xᵢ) − ∑ wⱼ ε(xⱼ)` has mean square at most that of `eᵢ`, which is `0`.
  have hle := h.ukMSE_le (isBLUP_single_one P ε f y i).isUnbiasedPredictor 0
  rw [ukMSE_single_one_eq_zero, ukMSE_def] at hle
  simp only [dotProduct_zero, zero_add, sub_zero] at hle
  have hE : MemLp (fun ω ↦ ε (y i) ω - ∑ j, w j * ε (y j) ω) 2 P :=
    (hε.memLp (y i)).sub (memLp_finsetSum _ fun j _ ↦ (hε.memLp (y j)).const_mul (w j))
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hE.integrable_sq).1
    (le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _))
  -- Hence `∑ (w − eᵢ)ⱼ ε(xⱼ) = 0` almost surely, and `(w − eᵢ)ᵀ𝐊(w − eᵢ)` is its variance.
  have hX : (fun ω ↦ ∑ j, (w - Pi.single i 1 : ι → ℝ) j * ε (y j) ω) =ᵐ[P] 0 := by
    filter_upwards [h0] with ω hω
    have hω' : ε (y i) ω - ∑ j, w j * ε (y j) ω = 0 := (pow_eq_zero_iff two_ne_zero).1 hω
    have hs : ∑ j, (Pi.single i 1 : ι → ℝ) j * ε (y j) ω = ε (y i) ω := by
      simp [Pi.single_apply]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hs, Pi.zero_apply]
    linarith
  have hq : star (w - Pi.single i 1) ⬝ᵥ obsCov P ε y *ᵥ (w - Pi.single i 1) = 0 := by
    rw [star_trivial, dotProduct_obsCov_mulVec hε, variance_congr hX, variance_zero]
  by_contra hne
  exact ((posDef_obsCov_of_isUnit_det hε y hK).dotProduct_mulVec_pos
    (sub_ne_zero.2 hne)).ne' hq

/-- **Exact interpolation, universal kriging**: at a data site the observation itself is a
best linear unbiased predictor, with mean squared error `0`; for nonsingular `𝐊` it is the only
one. -/
theorem isBLUP_single [DecidableEq ι] [IsFiniteMeasure P] {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} (y : ι → T) (hε : IsSecondOrderField ε P) (i : ι) :
    IsBLUP P ε f y (y i) (Pi.single i 1) ∧
      (∀ β, ukMSE P ε f y (y i) β 0 (Pi.single i 1) = 0) ∧
      (IsUnit (obsCov P ε y).det → ∀ w, IsBLUP P ε f y (y i) w ↔ w = Pi.single i 1) :=
  ⟨isBLUP_single_one P ε f y i, ukMSE_single_one_eq_zero P ε f y i,
    isBLUP_single_iff y hε i⟩

/-- At the sites `0, 0.3, 0.7, 1.2` with `f(t) = (1, t)` and `x₀ = 0.7`, the third site, the
weights `e₃` give a best linear unbiased predictor with mean squared error `0`. -/
example {P : Measure Ω} [IsFiniteMeasure P] {ε : ℝ → Ω → ℝ} (hε : IsSecondOrderField ε P) :
    IsBLUP P ε (fun t ↦ ![1, t]) ![0, 0.3, 0.7, 1.2] 0.7 (Pi.single 2 1) ∧
      ∀ β, ukMSE P ε (fun t ↦ ![1, t]) ![0, 0.3, 0.7, 1.2] 0.7 β 0 (Pi.single 2 1) = 0 :=
  let h := isBLUP_single (f := fun t ↦ ![1, t]) ![(0 : ℝ), 0.3, 0.7, 1.2] hε (2 : Fin 4)
  ⟨h.1, h.2.1⟩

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

omit [MeasurableSpace Ω] in
/-- The error of `c'' + ∑ wⱼ Z_β(xⱼ)` for the residual field `cε`, at the trend parameter `cβ`
and the intercept `cc'`, is `c` times the error for `ε` at `β` and `c'`. -/
private theorem ukError_const_mul (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (y : ι → T)
    (y₀ : T) (c : ℝ) (β : Fin p → ℝ) (c' : ℝ) (w : ι → ℝ) (ω : Ω) :
    f y₀ ⬝ᵥ (c • β) + c * ε y₀ ω - c * c' - ∑ j, w j * (f (y j) ⬝ᵥ (c • β) + c * ε (y j) ω) =
      c * (f y₀ ⬝ᵥ β + ε y₀ ω - c' - ∑ j, w j * (f (y j) ⬝ᵥ β + ε (y j) ω)) := by
  have hs : ∑ j, w j * (f (y j) ⬝ᵥ (c • β) + c * ε (y j) ω) =
      c * ∑ j, w j * (f (y j) ⬝ᵥ β + ε (y j) ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    ring
  rw [hs, dotProduct_smul, smul_eq_mul]
  ring

/-- The residual field `cε` at the trend parameter `cβ` and the intercept `cc'` has `c²` times
the mean squared error of `ε` at `β` and `c'`. -/
theorem ukMSE_const_mul_smul (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (y : ι → T)
    (y₀ : T) (c : ℝ) (β : Fin p → ℝ) (c' : ℝ) (w : ι → ℝ) :
    ukMSE P (fun t ω ↦ c * ε t ω) f y y₀ (c • β) (c * c') w =
      c ^ 2 * ukMSE P ε f y y₀ β c' w := by
  rw [ukMSE_def, ukMSE_def, ← integral_const_mul]
  congr 1
  funext ω
  rw [ukError_const_mul]
  ring

/-- For `c ≠ 0`, `cc' + ∑ wⱼ Z_β(xⱼ)` is an unbiased predictor for the residual field `cε` if
and only if `c' + ∑ wⱼ Z_β(xⱼ)` is one for `ε`. -/
theorem isUnbiasedPredictor_const_mul_iff {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} {y : ι → T}
    {y₀ : T} {c : ℝ} (hc0 : c ≠ 0) (c' : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P (fun t ω ↦ c * ε t ω) f y y₀ (c * c') w ↔
      IsUnbiasedPredictor P ε f y y₀ c' w := by
  simp only [isUnbiasedPredictor_iff_forall_integral_eq_zero]
  constructor
  · intro h β
    simpa only [ukError_const_mul, integral_const_mul, mul_eq_zero, hc0, false_or] using
      h (c • β)
  · intro h β
    obtain ⟨γ, rfl⟩ : ∃ γ, β = c • γ :=
      ⟨c⁻¹ • β, by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
    simp only [ukError_const_mul, integral_const_mul, h γ, mul_zero]

/-- **Scaling**: multiplying the residual field by `c ≠ 0` (the covariance by `c² > 0`)
leaves the best linear unbiased predictors unchanged and multiplies the mean squared error of
the weights with `𝐅ᵀw = f(x₀)` by `c²`. -/
theorem isBLUP_const_mul_iff {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} (y : ι → T) (y₀ : T) {c : ℝ}
    (hc0 : c ≠ 0) (w : ι → ℝ) :
    (IsBLUP P (fun t ω ↦ c * ε t ω) f y y₀ w ↔ IsBLUP P ε f y y₀ w) ∧
      ((designMatrix f y)ᵀ *ᵥ w = f y₀ → ∀ β,
        ukMSE P (fun t ω ↦ c * ε t ω) f y y₀ β 0 w = c ^ 2 * ukMSE P ε f y y₀ β 0 w) := by
  refine ⟨?_, fun hw β ↦ ukMSE_const_mul ε c hw β⟩
  have hc2 : 0 < c ^ 2 := by positivity
  have hU (c' : ℝ) (w' : ι → ℝ) := isUnbiasedPredictor_const_mul_iff (P := P) (ε := ε) (f := f)
    (y := y) (y₀ := y₀) hc0 c' w'
  have h0 (β : Fin p → ℝ) :
      ukMSE P (fun t ω ↦ c * ε t ω) f y y₀ (c • β) 0 w = c ^ 2 * ukMSE P ε f y y₀ β 0 w := by
    rw [← ukMSE_const_mul_smul, mul_zero]
  have hsurj (β : Fin p → ℝ) : ∃ γ, β = c • γ :=
    ⟨c⁻¹ • β, by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
  simp only [isBLUP_iff_isUnbiasedPredictor_and_forall_le]
  refine and_congr (by simpa only [mul_zero] using hU 0 w)
    ⟨fun h c' w' hu β ↦ ?_, fun h c'' w' hu β ↦ ?_⟩
  · have := h (c * c') w' ((hU c' w').2 hu) (c • β)
    rwa [h0, ukMSE_const_mul_smul, mul_le_mul_iff_right₀ hc2] at this
  · obtain ⟨γ, rfl⟩ := hsurj β
    obtain ⟨c', rfl⟩ : ∃ c', c'' = c * c' := ⟨c⁻¹ * c'', by rw [mul_inv_cancel_left₀ hc0]⟩
    rw [h0, ukMSE_const_mul_smul, mul_le_mul_iff_right₀ hc2]
    exact h c' w' ((hU c' w').1 hu) γ

/-! ### Translation -/

/-- **Translation invariance**: if the covariance of the residual field is invariant
under the translation by `h` and the span of the regressors is too (`f(t + h) = M f(t)` with
`M` invertible), translating all sites by `h` leaves the best linear unbiased predictors and
their mean squared errors unchanged. -/
theorem isBLUP_add_iff {G : Type*} [Add G] [IsFiniteMeasure P] (x : ι → G) (x₀ : G)
    {ε : G → Ω → ℝ} {f : G → Fin p → ℝ} (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (h : G) (hcov : ∀ s t, cov[ε (s + h), ε (t + h); P] = cov[ε s, ε t; P])
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsUnit M.det) (hf : ∀ t, f (t + h) = M *ᵥ f t)
    (w : ι → ℝ) :
    (IsBLUP P ε f (fun i ↦ x i + h) (x₀ + h) w ↔ IsBLUP P ε f x x₀ w) ∧
      (IsBLUP P ε f x x₀ w →
        ∀ β, ukMSE P ε f (fun i ↦ x i + h) (x₀ + h) β 0 w = ukMSE P ε f x x₀ β 0 w) := by
  rcases eq_zero_or_neZero P with rfl | hP
  · -- under the zero measure every mean squared error is `0` and every weight vector is best
    have hz (x : ι → G) (x₀ : G) (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
        ukMSE (0 : Measure Ω) ε f x x₀ β c w = 0 := by
      rw [ukMSE_def, integral_zero_measure]
    have hB (x : ι → G) (x₀ : G) : IsBLUP (0 : Measure Ω) ε f x x₀ w :=
      isBLUP_iff_isUnbiasedPredictor_and_forall_le.2
        ⟨isUnbiasedPredictor_iff_forall_integral_eq_zero.2 fun _ ↦ integral_zero_measure _,
          fun _ _ _ _ ↦ by rw [hz, hz]⟩
    exact ⟨iff_of_true (hB _ _) (hB _ _), fun _ _ ↦ by rw [hz, hz]⟩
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
