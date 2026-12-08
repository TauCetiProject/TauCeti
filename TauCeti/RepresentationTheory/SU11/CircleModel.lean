/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.RepresentationTheory.Multiplier.Basic
public import TauCeti.RepresentationTheory.SU11.Basic
import Mathlib.Analysis.Complex.Poisson
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier

/-!
# The circle as an `SU(1,1)`-space and the principal-series multiplier

An element `g` of `SU(1,1)` with top row `(a, b)` acts on the unit circle by the fractional
linear map `z ↦ (a z + conj b) / (b z + conj a)`. Written on angles `θ ∈ ℝ / 2πℤ`, with the
point `AddCircle.fourier 1 θ = e^{iθ}`, this is a right action `SU11.circleAct`. The
pushforward of the Haar probability measure of the circle under `circleAct g` has the Poisson
density `|a - b e^{iθ}|⁻²`. The multiplier `|u|^{2τ} (u / |u|)^e`, `u = b e^{iθ} + conj a`,
turns the action into the principal series `T_{(τ, e/2)}` on functions on the circle, and is a
multiplier cocycle for the associated left action `g • θ = circleAct g⁻¹ θ`.

## Main definitions

* `TauCeti.SU11.circleDenominator`, `TauCeti.SU11.diskAct`: the denominator
  `b z + conj a` and the fractional linear map `z ↦ (a z + conj b) / (b z + conj a)` of `g` on
  complex numbers. The map preserves the unit circle, and its denominator does not vanish on
  the closed unit disc.
* `TauCeti.SU11.circleAct`: the right action on angles, and `TauCeti.SU11.circleMulAction` the
  scoped left action `g • θ = circleAct g⁻¹ θ`.
* `TauCeti.SU11.principalMultiplier`, `TauCeti.SU11.principalAction`: the principal-series
  multiplier and the principal-series operators on functions on the circle.

## Main results

* `TauCeti.SU11.circleAct_one`, `TauCeti.SU11.circleAct_mul`: `circleAct` is a right action.
* `TauCeti.SU11.continuous_uncurry_circleAct`,
  `TauCeti.SU11.continuous_uncurry_principalMultiplier`: the action and the multiplier are jointly
  continuous in `g` and `θ`, so the left action is a continuous action
  (`TauCeti.SU11.circleContinuousSMul`).
* `TauCeti.SU11.map_circleAct_haar`: the pushforward of Haar probability under `circleAct g` has
  density `|a - b e^{iθ}|⁻²`.
* `TauCeti.SU11.principalAction_one`, `TauCeti.SU11.principalAction_mul`: the principal-series
  operators form a representation of `SU(1,1)` on functions on the circle.
* `TauCeti.SU11.isMultiplierCocycle_principalMultiplier`: the principal-series multiplier is a
  multiplier cocycle for the left action.

The Poisson density comes from the mean-value property and the Poisson integral formula,
applied to the powers of the fractional linear map, which is holomorphic on the closed disc;
the nonnegative Fourier moments of the two measures agree, the negative ones by conjugation,
and a probability measure on the circle is determined by its Fourier moments.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.4.1 (1)–(5), pp. 298–299, and §2.1.6, Example 5, p. 80.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §2.2,
  Examples 2–3, pp. 109–111.

The definitions and proofs are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), files `SFVK/SU11/Basic/CircleModel.lean` and
`SFVK/SU11/CircleModel.lean`.
-/

public noncomputable section

open AddCircle Complex MeasureTheory
open scoped ComplexConjugate Real

namespace TauCeti.SU11

/-- The circle `ℝ / 2πℤ` carrying the angle `θ`. -/
local notation "𝕋" => AddCircle (2 * π)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The fractional linear map -/

/-- The denominator `b z + conj a` of the fractional linear map of `g`. -/
def circleDenominator (g : SU11) (z : ℂ) : ℂ := entryB g * z + conj (entryA g)

/-- The denominator of the fractional linear map of `g` in terms of the top row. -/
theorem circleDenominator_def (g : SU11) (z : ℂ) :
    circleDenominator g z = entryB g * z + conj (entryA g) :=
  (rfl)

/-- The denominator of the identity is `1`. -/
@[simp]
theorem circleDenominator_one (z : ℂ) : circleDenominator 1 z = 1 := by
  simp [circleDenominator_def]

/-- The denominator `b z + conj a` does not vanish on the closed unit disc. -/
theorem circleDenominator_ne_zero (g : SU11) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    circleDenominator g z ≠ 0 := by
  intro h
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left ((circleDenominator_def g z).symm.trans h))
  rw [norm_mul, norm_neg, Complex.norm_conj] at hn
  have hle := mul_le_mul_of_nonneg_left hz (norm_nonneg (entryB g))
  rw [mul_one, hn] at hle
  exact hle.not_gt g.norm_entryB_lt_norm_entryA

/-- The denominator does not vanish at the circle point `e^{iθ}`. -/
theorem circleDenominator_fourier_ne_zero (g : SU11) (θ : 𝕋) :
    circleDenominator g (AddCircle.fourier 1 θ) ≠ 0 :=
  circleDenominator_ne_zero g (norm_fourier_apply 1 θ).le

/-- The fractional linear map `z ↦ (a z + conj b) / (b z + conj a)` of `g`. -/
def diskAct (g : SU11) (z : ℂ) : ℂ :=
  (entryA g * z + conj (entryB g)) / circleDenominator g z

/-- The fractional linear map of `g` as a quotient. -/
theorem diskAct_def (g : SU11) (z : ℂ) :
    diskAct g z = (entryA g * z + conj (entryB g)) / circleDenominator g z :=
  (rfl)

/-- The fractional linear map of the identity is the identity. -/
@[simp]
theorem diskAct_one (z : ℂ) : diskAct 1 z = z := by
  simp [diskAct_def]

/-- The fractional linear map of `g` maps the unit circle to itself. -/
theorem norm_diskAct (g : SU11) {z : ℂ} (hz : ‖z‖ = 1) : ‖diskAct g z‖ = 1 := by
  have hzz : z * conj z = 1 := TauCeti.RCLike.mul_conj_eq_one_iff.2 hz
  -- On the unit circle the numerator is `z` times the conjugate of the denominator.
  have hnum : entryA g * z + conj (entryB g) = z * conj (circleDenominator g z) := by
    simp only [circleDenominator_def, map_add, map_mul, conj_conj]
    linear_combination (-conj (entryB g)) * hzz
  rw [diskAct_def, hnum, norm_div, norm_mul, hz, one_mul, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 (circleDenominator_ne_zero g hz.le))]

/-- The fractional linear image of the circle point `e^{iθ}` has norm one. -/
theorem norm_diskAct_fourier (g : SU11) (θ : 𝕋) :
    ‖diskAct g (AddCircle.fourier 1 θ)‖ = 1 :=
  norm_diskAct g (norm_fourier_apply 1 θ)

/-- The denominator of a product factors along the fractional linear map of the first factor,
at every point where the denominator of the first factor does not vanish. -/
theorem circleDenominator_mul (g h : SU11) {z : ℂ} (hz : circleDenominator g z ≠ 0) :
    circleDenominator (g * h) z =
      circleDenominator g z * circleDenominator h (diskAct g z) := by
  simp only [diskAct_def, circleDenominator_def, entryA_mul, entryB_mul, map_add, map_mul,
    starRingEnd_apply, star_star] at hz ⊢
  field_simp
  ring

/-- The fractional linear maps compose as a right action, at every point where the denominator
of the first factor does not vanish. -/
theorem diskAct_mul (g h : SU11) {z : ℂ} (hz : circleDenominator g z ≠ 0) :
    diskAct (g * h) z = diskAct h (diskAct g z) := by
  have hnum : entryA (g * h) * z + conj (entryB (g * h)) =
      circleDenominator g z * (entryA h * diskAct g z + conj (entryB h)) := by
    simp only [diskAct_def, circleDenominator_def, entryA_mul, entryB_mul, map_add,
      map_mul, starRingEnd_apply, star_star] at hz ⊢
    field_simp
    ring
  rw [diskAct_def, hnum, circleDenominator_mul g h hz, mul_div_mul_left _ _ hz,
    ← diskAct_def]

/-! ### The right action on the circle -/

/-- The right action `e^{iθ} ↦ (a e^{iθ} + conj b) / (b e^{iθ} + conj a)` of `SU(1,1)` on the
circle, written on angles. -/
def circleAct (g : SU11) (θ : 𝕋) : 𝕋 :=
  ((Complex.arg (diskAct g (AddCircle.fourier 1 θ)) : ℝ) : 𝕋)

/-- The angle `circleAct g θ` is the argument of the fractional linear image of `e^{iθ}`. -/
theorem circleAct_def (g : SU11) (θ : 𝕋) :
    circleAct g θ = ((Complex.arg (diskAct g (AddCircle.fourier 1 θ)) : ℝ) : 𝕋) :=
  (rfl)

/-- On the unit circle, `circleAct g` is the fractional linear map of `g`. -/
theorem fourier_circleAct (g : SU11) (θ : 𝕋) :
    AddCircle.fourier 1 (circleAct g θ) = diskAct g (AddCircle.fourier 1 θ) := by
  rw [circleAct_def, AddCircle.fourier_one]
  exact toCircle_arg_of_mem_sphere
    (mem_sphere_zero_iff_norm.2 (norm_diskAct_fourier g θ))

/-- On the unit circle, `circleAct g` is the fractional linear map of `g`, in the simp normal
form `AddCircle.toCircle` of the point `AddCircle.fourier 1 θ`. -/
@[simp]
theorem coe_toCircle_circleAct (g : SU11) (θ : 𝕋) :
    ((circleAct g θ).toCircle : ℂ) = diskAct g θ.toCircle := by
  rw [← AddCircle.fourier_one, ← AddCircle.fourier_one, fourier_circleAct]

/-- **The identity acts trivially on the circle.** -/
@[simp]
theorem circleAct_one (θ : 𝕋) : circleAct 1 θ = θ :=
  injective_toCircle Real.two_pi_pos.ne' <| Subtype.ext <| by
    rw [coe_toCircle_circleAct, diskAct_one]

/-- **The circle as an `SU(1,1)`-space**: `circleAct` is a right action, so the second factor
acts last. -/
theorem circleAct_mul (g h : SU11) (θ : 𝕋) :
    circleAct (g * h) θ = circleAct h (circleAct g θ) :=
  injective_toCircle Real.two_pi_pos.ne' <| Subtype.ext <| by
    rw [← AddCircle.fourier_one, ← AddCircle.fourier_one, fourier_circleAct, fourier_circleAct,
      fourier_circleAct,
      diskAct_mul g h (circleDenominator_fourier_ne_zero g θ)]

/-- The left action `g • θ = circleAct g⁻¹ θ` of `SU(1,1)` on the circle associated with the
right action `circleAct`. -/
scoped instance circleMulAction : MulAction SU11 𝕋 where
  smul g θ := circleAct g⁻¹ θ
  one_smul θ := by
    -- Unfold the scalar multiplication to the right action of the inverse.
    change circleAct (1 : SU11)⁻¹ θ = θ
    rw [inv_one, circleAct_one]
  mul_smul g h θ := by
    -- Inversion reverses the order of composition in the right action.
    change circleAct (g * h)⁻¹ θ = circleAct g⁻¹ (circleAct h⁻¹ θ)
    rw [_root_.mul_inv_rev, circleAct_mul]

/-- The left action sends an angle to its image under the inverse in the right action. -/
theorem circleMulAction_smul (g : SU11) (θ : 𝕋) : g • θ = circleAct g⁻¹ θ :=
  (rfl)

/-- The denominator `b e^{iθ} + conj a` is jointly continuous in `g` and `θ`. -/
theorem continuous_circleDenominator_fourier :
    Continuous fun p : SU11 × 𝕋 ↦ circleDenominator p.1 (AddCircle.fourier 1 p.2) := by
  simp only [circleDenominator_def]
  fun_prop

/-- The fractional linear image of `e^{iθ}` is jointly continuous in `g` and `θ`. -/
theorem continuous_diskAct_fourier :
    Continuous fun p : SU11 × 𝕋 ↦ diskAct p.1 (AddCircle.fourier 1 p.2) := by
  simp only [diskAct_def]
  exact Continuous.div (by fun_prop) continuous_circleDenominator_fourier
    fun p ↦ circleDenominator_fourier_ne_zero p.1 p.2

/-- The right action `circleAct` is jointly continuous in `g` and `θ`. -/
theorem continuous_uncurry_circleAct : Continuous (Function.uncurry circleAct) := by
  rw [Function.uncurry_def, funext fun p : SU11 × 𝕋 ↦ circleAct_def p.1 p.2,
    continuous_iff_continuousAt]
  intro p
  refine (continuousAt_arg_coe_angle ?_).comp continuous_diskAct_fourier.continuousAt
  exact norm_ne_zero_iff.1 (by rw [norm_diskAct_fourier p.1 p.2]; exact one_ne_zero)

/-- Each map `circleAct g` of the circle is continuous. -/
theorem continuous_circleAct (g : SU11) : Continuous (circleAct g) :=
  continuous_uncurry_circleAct.comp (Continuous.prodMk_right g)

/-- The left action `g • θ = circleAct g⁻¹ θ` of `SU(1,1)` on the circle is jointly
continuous. -/
scoped instance circleContinuousSMul : ContinuousSMul SU11 𝕋 :=
  ⟨continuous_uncurry_circleAct.comp (continuous_fst.inv.prodMk continuous_snd)⟩

/-! ### The Poisson density -/

/-- The Poisson kernel at the image of the centre is the density `|a - b z|⁻²` on the unit
circle. -/
private theorem poissonKernel_diskAct_zero (g : SU11) {z : ℂ} (hz : ‖z‖ = 1) :
    poissonKernel 0 (diskAct g 0) z = (‖entryA g - entryB g * z‖ ^ 2)⁻¹ := by
  set a := entryA g
  set b := entryB g
  have ha : a ≠ 0 := norm_ne_zero_iff.1 g.norm_entryA_pos.ne'
  have ha' : conj a ≠ 0 := (map_ne_zero _).2 ha
  have hunit : z * conj z = 1 := TauCeti.RCLike.mul_conj_eq_one_iff.2 hz
  have hnorm : ‖z * conj a - conj b‖ = ‖a - b * z‖ := by
    calc
      _ = ‖z * conj (a - b * z)‖ := by
        congr 1
        simp only [map_sub, map_mul]
        linear_combination (conj b) * hunit
      _ = _ := by rw [norm_mul, hz, one_mul, Complex.norm_conj]
  have hdet : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1 := g.norm_entryA_sq_sub_norm_entryB_sq
  have hcenter : diskAct g 0 = conj b / conj a := by
    simp [diskAct_def, circleDenominator_def, a, b]
  have hdiff : z - conj b / conj a = (z * conj a - conj b) / conj a := by
    field_simp
  have haNorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [poissonKernel_def, sub_zero, sub_zero, hcenter, hz, hdiff]
  simp only [norm_div, Complex.norm_conj, hnorm]
  field_simp
  linear_combination ‖a - b * z‖⁻¹ ^ 2 * hdet

/-- The nonnegative Fourier moments of the pushforward of Haar probability under `circleAct g`
are those of the Poisson density, by the mean-value property and the Poisson integral formula
for the powers of the fractional linear map. -/
private theorem integral_fourier_natCast_circleAct (g : SU11) (n : ℕ) :
    ∫ θ, AddCircle.fourier (n : ℤ) (circleAct g θ) ∂(haarAddCircle (T := 2 * π)) =
      ∫ θ, (‖entryA g - entryB g * AddCircle.fourier 1 θ‖ ^ 2)⁻¹ • AddCircle.fourier (n : ℤ) θ
        ∂(haarAddCircle (T := 2 * π)) := by
  have hdiff : DiffContOnCl ℂ (fun z ↦ diskAct g z) (Metric.ball 0 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [diskAct_def, circleDenominator_def]
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_
    exact circleDenominator_ne_zero g (by simpa using hz)
  have hpow : DiffContOnCl ℂ (fun z ↦ diskAct g z ^ n) (Metric.ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact ⟨hdiff.differentiableOn.pow n, hdiff.continuousOn.pow n⟩
  have hw : diskAct g 0 ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, diskAct_def, circleDenominator_def,
      mul_zero, zero_add, norm_div, Complex.norm_conj]
    exact (div_lt_one g.norm_entryA_pos).2 g.norm_entryB_lt_norm_entryA
  have hpoisson := (Differentiable.diffContOnCl (s := Metric.ball (0 : ℂ) 1)
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ z ^ n)).circleAverage_poissonKernel_smul hw
  have hcirc {f : ℂ → ℂ} :
      Real.circleAverage f 0 1 = ∫ θ : 𝕋, f (AddCircle.fourier 1 θ) ∂haarAddCircle := by
    simpa only [ofReal_one, one_mul, add_zero, AddCircle.fourier_one] using
      (integral_haarAddCircle_comp_toCircle (T := 2 * π) f 0 1).symm
  rw [hcirc] at hpoisson
  simp only [← fourier_one_pow_apply, fourier_circleAct]
  rw [← hcirc (f := fun z ↦ diskAct g z ^ n), hpow.circleAverage, ← hpoisson]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp only [Pi.smul_apply', poissonKernel_diskAct_zero g (norm_fourier_apply 1 θ)]

/-- **Poisson density.** The image of the Haar probability measure of the circle under
`circleAct g` has density `|a - b e^{iθ}|⁻²`, where `(a, b)` is the top row of `g`. -/
theorem map_circleAct_haar (g : SU11) :
    Measure.map (circleAct g) (haarAddCircle (T := 2 * π)) =
      (haarAddCircle (T := 2 * π)).withDensity
        (fun θ ↦ ENNReal.ofReal (‖entryA g - entryB g * AddCircle.fourier 1 θ‖ ^ 2)⁻¹) := by
  set ρ : 𝕋 → ℝ := fun θ ↦ (‖entryA g - entryB g * AddCircle.fourier 1 θ‖ ^ 2)⁻¹
  set ν := (haarAddCircle (T := 2 * π)).withDensity (fun θ ↦ ENNReal.ofReal (ρ θ))
  have hρ0 (θ : 𝕋) : 0 ≤ ρ θ := by positivity
  have hρ : Continuous ρ := by
    refine Continuous.inv₀ (by fun_prop) fun θ ↦ pow_ne_zero _ (norm_ne_zero_iff.2 ?_)
    intro h
    have he := congrArg norm (sub_eq_zero.1 h)
    rw [norm_mul, norm_fourier_apply, mul_one] at he
    exact g.norm_entryB_lt_norm_entryA.ne he.symm
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hρ.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall hρ0)]
    exact ENNReal.ofReal_ne_top)
  have hmeas := (continuous_circleAct g).measurable
  have hnat (n : ℕ) : ∫ θ, AddCircle.fourier (n : ℤ) θ ∂(Measure.map (circleAct g) haarAddCircle) =
      ∫ θ, AddCircle.fourier (n : ℤ) θ ∂ν := by
    simp only [ν]
    rw [integral_map hmeas.aemeasurable (AddCircle.fourier (n : ℤ)).continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hρ0 _)]
    exact integral_fourier_natCast_circleAct g n
  have hint (n : ℤ) : ∫ θ, AddCircle.fourier n θ ∂(Measure.map (circleAct g) haarAddCircle) =
      ∫ θ, AddCircle.fourier n θ ∂ν := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hnat m
    · simp only [AddCircle.fourier_neg, integral_conj, hnat]
  have : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff_real]
    simpa using (hint 0).symm
  exact congrArg Subtype.val (ProbabilityMeasure.ext_of_forall_integral_fourier_eq
    (μ := ⟨_, inferInstance⟩) (ν := ⟨ν, inferInstance⟩) hint)

/-! ### The principal-series multiplier -/

/-- The principal-series multiplier `|u|^{2τ} (u / |u|)^{e}`, `u = b e^{iθ} + conj a`, with
`e = 2ε ∈ {0, 1}`. The complex power is taken only of the positive real modulus `|u|`. -/
def principalMultiplier (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) : ℂ :=
  let u := circleDenominator g (AddCircle.fourier 1 θ)
  ((‖u‖ : ℂ) ^ (2 * τ)) * (u / (‖u‖ : ℂ)) ^ (e : ℕ)

/-- The principal-series multiplier in terms of the denominator `u = b e^{iθ} + conj a`. -/
theorem principalMultiplier_def (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) :
    principalMultiplier τ e g θ =
      let u := circleDenominator g (AddCircle.fourier 1 θ)
      ((‖u‖ : ℂ) ^ (2 * τ)) * (u / (‖u‖ : ℂ)) ^ (e : ℕ) :=
  (rfl)

/-- The principal-series multiplier is jointly continuous in `g` and `θ`. -/
theorem continuous_uncurry_principalMultiplier (τ : ℂ) (e : Fin 2) :
    Continuous (Function.uncurry (principalMultiplier τ e)) := by
  have hu := continuous_circleDenominator_fourier
  have hn : Continuous fun p : SU11 × 𝕋 ↦
      (‖circleDenominator p.1 (AddCircle.fourier 1 p.2)‖ : ℂ) :=
    Complex.continuous_ofReal.comp hu.norm
  have hpos (p : SU11 × 𝕋) : 0 < ‖circleDenominator p.1 (AddCircle.fourier 1 p.2)‖ :=
    norm_pos_iff.2 (circleDenominator_fourier_ne_zero p.1 p.2)
  rw [Function.uncurry_def, funext fun p : SU11 × 𝕋 ↦ principalMultiplier_def τ e p.1 p.2]
  exact (hn.cpow continuous_const fun p ↦ Complex.ofReal_mem_slitPlane.2 (hpos p)).mul
    ((hu.div hn fun p ↦ Complex.ofReal_ne_zero.2 (hpos p).ne').pow _)

/-- For each `g`, the principal-series multiplier is continuous on the circle. -/
theorem continuous_principalMultiplier (τ : ℂ) (e : Fin 2) (g : SU11) :
    Continuous (principalMultiplier τ e g) :=
  (continuous_uncurry_principalMultiplier τ e).comp (Continuous.prodMk_right g)

/-- The principal-series multiplier of the identity is `1`. -/
@[simp]
theorem principalMultiplier_one (τ : ℂ) (e : Fin 2) (θ : 𝕋) : principalMultiplier τ e 1 θ = 1 := by
  simp [principalMultiplier_def, circleDenominator_def]

/-- The principal-series multiplier of a product factors along the right action:
`α(gh, θ) = α(g, θ) α(h, circleAct g θ)`. -/
theorem principalMultiplier_mul (τ : ℂ) (e : Fin 2) (g h : SU11) (θ : 𝕋) :
    principalMultiplier τ e (g * h) θ =
      principalMultiplier τ e g θ * principalMultiplier τ e h (circleAct g θ) := by
  have hu := circleDenominator_fourier_ne_zero g θ
  simp only [principalMultiplier_def, fourier_circleAct, circleDenominator_mul g h hu]
  set u := circleDenominator g (AddCircle.fourier 1 θ)
  set v := circleDenominator h (diskAct g (AddCircle.fourier 1 θ))
  have hv : v ≠ 0 :=
    circleDenominator_ne_zero h (norm_diskAct_fourier g θ).le
  have hnu : (‖u‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  have hnv : (‖v‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
  have hphase : u * v / ((‖u‖ : ℂ) * ‖v‖) = (u / ‖u‖) * (v / ‖v‖) := by
    field_simp
  rw [norm_mul, ofReal_mul, ofReal_mul_cpow (norm_nonneg u), hphase,
    mul_pow]
  ring

/-- **The principal-series multiplier is a multiplier cocycle** for the left action
`g • θ = circleAct g⁻¹ θ`. -/
theorem isMultiplierCocycle_principalMultiplier (τ : ℂ) (e : Fin 2) :
    IsMultiplierCocycle (principalMultiplier τ e) :=
  .mk' (principalMultiplier_one τ e) fun g h θ ↦ by
    rw [principalMultiplier_mul, circleMulAction_smul, inv_inv]

/-- The principal-series action `f ↦ (θ ↦ α(g, θ) f(circleAct g θ))` on functions on the
circle. -/
def principalAction (τ : ℂ) (e : Fin 2) (g : SU11) (f : 𝕋 → ℂ) (θ : 𝕋) : ℂ :=
  principalMultiplier τ e g θ * f (circleAct g θ)

/-- The principal-series action is the multiplier times the pullback along the right action. -/
theorem principalAction_def (τ : ℂ) (e : Fin 2) (g : SU11) (f : 𝕋 → ℂ) (θ : 𝕋) :
    principalAction τ e g f θ = principalMultiplier τ e g θ * f (circleAct g θ) :=
  (rfl)

/-- The principal-series action is the multiplier action of the principal-series multiplier for
the left action `g • θ = circleAct g⁻¹ θ`. -/
theorem principalAction_eq_multiplierAction (τ : ℂ) (e : Fin 2) (g : SU11) (f : 𝕋 → ℂ) :
    principalAction τ e g f = multiplierAction (principalMultiplier τ e) g f := by
  ext θ
  rw [principalAction_def, multiplierAction_apply, circleMulAction_smul, inv_inv]

/-- **Principal series: identity.** The identity of `SU(1,1)` acts trivially in the principal
series. -/
@[simp]
theorem principalAction_one (τ : ℂ) (e : Fin 2) (f : 𝕋 → ℂ) : principalAction τ e 1 f = f := by
  rw [principalAction_eq_multiplierAction,
    (isMultiplierCocycle_principalMultiplier τ e).multiplierAction_one]

/-- **Principal series: representation law.** `T(gh) = T(g) T(h)` on functions on the
circle. -/
theorem principalAction_mul (τ : ℂ) (e : Fin 2) (g h : SU11) (f : 𝕋 → ℂ) :
    principalAction τ e (g * h) f = principalAction τ e g (principalAction τ e h f) := by
  simp only [principalAction_eq_multiplierAction,
    (isMultiplierCocycle_principalMultiplier τ e).multiplierAction_mul]

end TauCeti.SU11
