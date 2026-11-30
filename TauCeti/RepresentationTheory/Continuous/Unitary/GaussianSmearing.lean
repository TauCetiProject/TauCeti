/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gaussian.Concentration
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous

/-!
# Complex-time Gaussian smearing for strongly continuous unitary representations

For a strongly continuous unitary representation `U` of `Multiplicative ℝ` on a complex inner
product space `H` and `R : H →L[ℂ] H`, `hU.gaussianSmear hcont R c z` is the bounded operator
`v ↦ ∫ t : ℝ, Complex.gaussianKernel c t z • U (.ofAdd t) (R (U (.ofAdd (-t)) v))`. It defines
a locally norm-bounded strongly entire family (`differentiable_gaussianSmear_apply`,
`locallyBounded_gaussianSmear`) satisfying `(gaussianSmear R c z)⋆ = gaussianSmear R⋆ c (conj z)`
(`star_gaussianSmear`), conjugating by `U` at real times (`gaussianSmear_ofReal`), and
converging strongly to `R` at `z = 0` as `c → ∞` (`tendsto_gaussianSmear_apply`).

## Main definitions

* `ContRepresentation.IsUnitary.gaussianSmear`: complex-time Gaussian smearing of an operator.

## Main statements

* `ContRepresentation.IsUnitary.differentiable_gaussianSmear_apply`, `locallyBounded_gaussianSmear`,
  `opNorm_gaussianSmear_le`, `opNorm_gaussianSmear_ofReal_le`, `gaussianSmear_zero`,
  `gaussianSmear_add`, `gaussianSmear_smul`, `star_gaussianSmear`, `gaussianSmear_ofReal`,
  `tendsto_gaussianSmear_apply`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Real Topology
open scoped ComplexConjugate InnerProductSpace

namespace ContRepresentation.IsUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : ContRepresentation ℂ (Multiplicative ℝ) H}

private theorem norm_gaussianKernel_smul_conj_le (hU : U.IsUnitary) (R : H →L[ℂ] H) (c : ℝ)
    (z : ℂ) (v : H) (t : ℝ) :
    ‖Complex.gaussianKernel c t z • U (.ofAdd t) (R (U (.ofAdd (-t)) v))‖ ≤
      ‖Complex.gaussianKernel c t z‖ * (‖R‖ * ‖v‖) := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [ofAdd_neg] using hU.norm_conj_apply_le R (.ofAdd t) v) (norm_nonneg _)

private theorem integrable_gaussianSmear (hU : U.IsUnitary)
    (hcont : ∀ v, Continuous fun g => U g v) (R : H →L[ℂ] H) (c : ℝ) (z : ℂ) (v : H) :
    Integrable fun t : ℝ =>
      Complex.gaussianKernel c t z • U (.ofAdd t) (R (U (.ofAdd (-t)) v)) :=
  ((Complex.integrable_norm_gaussianKernel c z).mul_const (‖R‖ * ‖v‖)).mono'
    ((Complex.continuous_gaussianKernel c z).smul (by
      simpa only [ofAdd_neg, Function.comp_def] using
        (hU.continuous_conj_apply hcont R v).comp continuous_ofAdd)).aestronglyMeasurable
    (ae_of_all _ (norm_gaussianKernel_smul_conj_le hU R c z v))

/-- Complex-time Gaussian smearing of an operator `R` under a strongly continuous unitary
representation `U` of `Multiplicative ℝ`. -/
def gaussianSmear (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v) (R : H →L[ℂ] H)
    (c : ℝ) (z : ℂ) : H →L[ℂ] H :=
  ({ toFun v := ∫ t : ℝ, Complex.gaussianKernel c t z • U (.ofAdd t) (R (U (.ofAdd (-t)) v))
     map_add' u v := by
       simp only [map_add, smul_add]
       exact integral_add (integrable_gaussianSmear hU hcont R c z u)
         (integrable_gaussianSmear hU hcont R c z v)
     map_smul' a v := by
       simp only [map_smul, smul_comm _ a, RingHom.id_apply]; exact integral_smul a _ } :
    H →ₗ[ℂ] H).mkContinuous ((∫ t : ℝ, ‖Complex.gaussianKernel c t z‖) * ‖R‖) fun v =>
      (norm_integral_le_of_norm_le
        ((Complex.integrable_norm_gaussianKernel c z).mul_const (‖R‖ * ‖v‖))
        (ae_of_all _ (norm_gaussianKernel_smul_conj_le hU R c z v))).trans_eq
        (by rw [integral_mul_const, mul_assoc])

/-- Pointwise evaluation of the complex-time Gaussian smearing operator. -/
@[simp]
theorem gaussianSmear_apply (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R : H →L[ℂ] H) (c : ℝ) (z : ℂ) (v : H) :
    hU.gaussianSmear hcont R c z v =
      ∫ t : ℝ, Complex.gaussianKernel c t z • U (.ofAdd t) (R (U (.ofAdd (-t)) v)) := by
  simp [gaussianSmear, LinearMap.mkContinuous_apply]

/-- Gaussian smearing of the zero operator is zero. -/
@[simp]
theorem gaussianSmear_zero (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (c : ℝ) (z : ℂ) :
    hU.gaussianSmear hcont 0 c z = 0 := by
  ext v; simp

/-- Gaussian smearing with parameter `0` is zero. -/
@[simp]
theorem gaussianSmear_zero_param (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R : H →L[ℂ] H) (z : ℂ) :
    hU.gaussianSmear hcont R 0 z = 0 := by
  ext v; simp

/-- Gaussian smearing is additive in the operator argument. -/
@[simp]
theorem gaussianSmear_add (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R₁ R₂ : H →L[ℂ] H) (c : ℝ) (z : ℂ) :
    hU.gaussianSmear hcont (R₁ + R₂) c z =
      hU.gaussianSmear hcont R₁ c z + hU.gaussianSmear hcont R₂ c z := by
  ext v
  simp only [add_apply, gaussianSmear_apply, map_add, smul_add]
  exact integral_add (integrable_gaussianSmear hU hcont R₁ c z v)
    (integrable_gaussianSmear hU hcont R₂ c z v)

/-- Gaussian smearing negates with the operator argument. -/
@[simp]
theorem gaussianSmear_neg (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R : H →L[ℂ] H) (c : ℝ) (z : ℂ) :
    hU.gaussianSmear hcont (-R) c z = -hU.gaussianSmear hcont R c z := by
  ext v
  simp only [neg_apply, gaussianSmear_apply, map_neg, smul_neg, integral_neg]

/-- Gaussian smearing is subtractive in the operator argument. -/
@[simp]
theorem gaussianSmear_sub (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R₁ R₂ : H →L[ℂ] H) (c : ℝ) (z : ℂ) :
    hU.gaussianSmear hcont (R₁ - R₂) c z =
      hU.gaussianSmear hcont R₁ c z - hU.gaussianSmear hcont R₂ c z := by
  rw [sub_eq_add_neg, gaussianSmear_add, gaussianSmear_neg, sub_eq_add_neg]

/-- Gaussian smearing commutes with complex scalar multiplication in the operator argument. -/
@[simp]
theorem gaussianSmear_smul (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (r : ℂ) (R : H →L[ℂ] H) (c : ℝ) (z : ℂ) :
    hU.gaussianSmear hcont (r • R) c z = r • hU.gaussianSmear hcont R c z := by
  ext v
  simp only [smul_apply, gaussianSmear_apply, map_smul, smul_comm _ r, integral_smul]

/-- Operator-norm bound on complex-time Gaussian smearing in terms of the L¹ norm of the
Gaussian kernel. -/
theorem opNorm_gaussianSmear_le (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R : H →L[ℂ] H) (c : ℝ) (z : ℂ) :
    ‖hU.gaussianSmear hcont R c z‖ ≤ (∫ t : ℝ, ‖Complex.gaussianKernel c t z‖) * ‖R‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg R)) _

/-- At real time `s` and nonnegative width parameter `c`, Gaussian smearing is contractive:
`‖hU.gaussianSmear hcont R c s‖ ≤ ‖R‖`. -/
theorem opNorm_gaussianSmear_ofReal_le (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    ‖hU.gaussianSmear hcont R c s‖ ≤ ‖R‖ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  refine (hU.opNorm_gaussianSmear_le hcont R c s).trans ?_
  have hint : ∫ t : ℝ, ‖Complex.gaussianKernel c t (s : ℂ)‖ = 1 := by
    have hnorm (t : ℝ) : ‖Complex.gaussianKernel c t (s : ℂ)‖ = Real.gaussianDensity c (t - s) := by
      rw [Complex.gaussianKernel_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.gaussianDensity_nonneg hc (t - s))]
    simp_rw [hnorm]
    rw [integral_sub_right_eq_self (Real.gaussianDensity c) s, Real.integral_gaussianDensity hc_pos]
  rw [hint, one_mul]

/-- Complex-time Gaussian smearing is strongly entire in `z`. -/
theorem differentiable_gaussianSmear_apply (hU : U.IsUnitary)
    (hcont : ∀ v, Continuous fun g => U g v) (R : H →L[ℂ] H) (c : ℝ) (v : H) :
    Differentiable ℂ fun z => hU.gaussianSmear hcont R c z v := by
  simpa only [gaussianSmear_apply, ofAdd_neg, Function.comp_def] using
    Complex.differentiable_integral_gaussianKernel_smul
      ((hU.continuous_conj_apply hcont R v).comp continuous_ofAdd)
      (fun t => hU.norm_conj_apply_le R (.ofAdd t) v) c

/-- Complex-time Gaussian smearing is locally norm-bounded in `z`. -/
theorem locallyBounded_gaussianSmear (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R : H →L[ℂ] H) (c : ℝ) (z₀ : ℂ) :
    ∃ r > 0, ∃ M, ∀ z ∈ Metric.ball z₀ r, ‖hU.gaussianSmear hcont R c z‖ ≤ M := by
  set D := ‖z₀‖ + 1
  refine ⟨1, one_pos, (∫ t : ℝ, ‖(c : ℂ) / √π‖ * rexp (c ^ 2 * D ^ 2) *
    rexp (-(c ^ 2 / 2) * t ^ 2)) * ‖R‖, fun z hz => ?_⟩
  refine (hU.opNorm_gaussianSmear_le hcont R c z).trans ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact mul_le_mul_of_nonneg_right (integral_mono (Complex.integrable_norm_gaussianKernel c z)
      ((integrable_exp_neg_mul_sq (by positivity : 0 < c ^ 2 / 2)).const_mul _)
      fun t => Complex.norm_gaussianKernel_le c t (norm_lt_of_mem_ball hz).le) (norm_nonneg R)

variable [CompleteSpace H]

/-- An operator commuting with every real-time unitary conjugate `U_t R U_{-t}` commutes with the
complex-time Gaussian smearing of `R`. -/
theorem commute_gaussianSmear_of_commute (hU : U.IsUnitary)
    (hcont : ∀ v, Continuous fun g => U g v) {R X : H →L[ℂ] H}
    (hcomm : ∀ t : ℝ, X * (U (.ofAdd t) * R * U (.ofAdd (-t))) =
      (U (.ofAdd t) * R * U (.ofAdd (-t))) * X) (c : ℝ) (z : ℂ) :
    X * hU.gaussianSmear hcont R c z = hU.gaussianSmear hcont R c z * X := by
  ext v; simp only [mul_apply_eq_comp, gaussianSmear_apply]
  rw [← X.integral_comp_comm (integrable_gaussianSmear hU hcont R c z v)]
  congr 1 with t; rw [map_smul]; congr 1
  simpa only [mul_apply_eq_comp] using congrArg (fun Y => Y v) (hcomm t)

/-- Taking the adjoint of a Gaussian-smeared operator takes the adjoint of the operator and
conjugates the complex parameter. -/
@[simp]
theorem star_gaussianSmear (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R : H →L[ℂ] H) (c : ℝ) (z : ℂ) :
    star (hU.gaussianSmear hcont R c z) = hU.gaussianSmear hcont (star R) c (conj z) := by
  ext v; refine ext_inner_left ℂ fun u => ?_
  rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm]; simp only [gaussianSmear_apply]
  rw [← innerSL_apply_apply (𝕜 := ℂ) v, ← innerSL_apply_apply (𝕜 := ℂ) u,
    ← (innerSL ℂ v).integral_comp_comm (integrable_gaussianSmear hU hcont R c z u),
    ← (innerSL ℂ u).integral_comp_comm (integrable_gaussianSmear hU hcont (star R) c (conj z) v),
    ← integral_conj]
  congr 1 with t
  have hstar_conj : star (U (.ofAdd t) * R * U (.ofAdd (-t))) =
      U (.ofAdd t) * star R * U (.ofAdd (-t)) := by
    simp only [star_mul, hU.star_eq_inv, ← ofAdd_neg, neg_neg, mul_assoc]
  simp only [innerSL_apply_apply, inner_smul_right, map_mul, Complex.gaussianKernel_conj]
  congr 1
  calc conj ⟪v, U (.ofAdd t) (R (U (.ofAdd (-t)) u))⟫_ℂ
      = ⟪(U (.ofAdd t) * R * U (.ofAdd (-t))) u, v⟫_ℂ := by
        rw [inner_conj_symm]; simp only [mul_apply_eq_comp]
    _ = ⟪u, (star (U (.ofAdd t) * R * U (.ofAdd (-t)))) v⟫_ℂ := by
        rw [star_eq_adjoint, adjoint_inner_right]
    _ = ⟪u, U (.ofAdd t) ((star R) (U (.ofAdd (-t)) v))⟫_ℂ := by
        simp only [hstar_conj, mul_apply_eq_comp]

/-- At real time `s`, Gaussian smearing conjugates the `z = 0` smearing by `U_s`. -/
theorem gaussianSmear_ofReal (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R : H →L[ℂ] H) (c s : ℝ) :
    hU.gaussianSmear hcont R c s =
      U (.ofAdd s) * hU.gaussianSmear hcont R c 0 * U (.ofAdd (-s)) := by
  ext v; simp only [mul_apply_eq_comp, gaussianSmear_apply]
  rw [← (U (.ofAdd s)).integral_comp_comm
      (integrable_gaussianSmear hU hcont R c 0 (U (.ofAdd (-s)) v)),
    ← integral_add_right_eq_self _ s]
  congr 1 with u; rw [map_smul]; congr 1
  · simp only [Complex.gaussianKernel_def, sub_zero]; push_cast; ring_nf
  · have hm1 : U (.ofAdd s) * U (.ofAdd u) = U (.ofAdd (u + s)) := by
      rw [← map_mul, ← ofAdd_add, add_comm]
    have hm2 : U (.ofAdd (-u)) * U (.ofAdd (-s)) = U (.ofAdd (-(u + s))) := by
      rw [← map_mul, ← ofAdd_add, neg_add]
    simp only [mul_apply_eq_comp, ← hm1, ← hm2]

/-- As `c → ∞`, the Gaussian smearing at `z = 0` converges strongly to `R`. -/
theorem tendsto_gaussianSmear_apply (hU : U.IsUnitary) (hcont : ∀ v, Continuous fun g => U g v)
    (R : H →L[ℂ] H) (v : H) :
    Tendsto (fun c : ℝ => hU.gaussianSmear hcont R c 0 v) atTop (𝓝 (R v)) := by
  simpa only [gaussianSmear_apply, ofAdd_neg, Function.comp_def, ofAdd_zero, inv_one, map_one,
    one_apply_eq_self] using Complex.tendsto_integral_gaussianKernel_smul
      ((hU.continuous_conj_apply hcont R v).comp continuous_ofAdd)
      (fun t => hU.norm_conj_apply_le R (.ofAdd t) v)

end ContRepresentation.IsUnitary
