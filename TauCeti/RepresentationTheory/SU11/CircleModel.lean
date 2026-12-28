/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.MeasureTheory.Group.QuasiInvariant
public import TauCeti.RepresentationTheory.Multiplier.Basic
public import TauCeti.RepresentationTheory.SU11.Euler
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Poisson
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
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

* `TauCeti.SU11.bijOn_diskAct_ball`, `TauCeti.SU11.one_sub_norm_diskAct_sq`,
  `TauCeti.SU11.hasDerivAt_diskAct`: the fractional linear map is a bijection of the open unit
  disc, with `1 - |g z|² = (1 - |z|²) / |b z + conj a|²` and derivative `(b z + conj a)⁻²`.
* `TauCeti.SU11.exists_diskAct_zero_eq`: `SU(1,1)` acts transitively on the open unit disc.
* `TauCeti.SU11.circleAct_one`, `TauCeti.SU11.circleAct_mul`: `circleAct` is a right action.
* `TauCeti.SU11.continuous_uncurry_circleAct`,
  `TauCeti.SU11.continuous_uncurry_principalMultiplier`: the action and the multiplier are jointly
  continuous in `g` and `θ`, so the left action is a continuous action
  (`TauCeti.SU11.circleContinuousSMul`).
* `TauCeti.SU11.map_circleAct_haar`: the pushforward of Haar probability under `circleAct g` has
  density `|a - b e^{iθ}|⁻²`.
* `TauCeti.SU11.isQuasiInvariantWith_haarAddCircle`: the Haar probability measure is
  quasi-invariant for the left action, with density `|b e^{iθ} + conj a|⁻²`.
* `TauCeti.SU11.norm_principalMultiplier`: the multiplier has modulus `|u|^{2 Re τ}`.
* `TauCeti.SU11.principalAction_one`, `TauCeti.SU11.principalAction_mul`: the principal-series
  operators form a representation of `SU(1,1)` on functions on the circle.
* `TauCeti.SU11.isMultiplierCocycle_principalMultiplier`: the principal-series multiplier is a
  multiplier cocycle for the left action.
* `TauCeti.SU11.circleAct_rotation`, `TauCeti.SU11.principalMultiplier_rotation`: rotations
  translate the angle and have a constant multiplier.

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
open scoped ComplexConjugate Real ENNReal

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

/-- On the unit circle the fractional linear map is `z` times the quotient of the conjugate
denominator by the denominator: `diskAct g z = z * (conj d / d)` with
`d = circleDenominator g z`. -/
theorem diskAct_eq_mul_conj_div (g : SU11) {z : ℂ} (hz : ‖z‖ = 1) :
    diskAct g z = z * (conj (circleDenominator g z) / circleDenominator g z) := by
  have hzz : z * conj z = 1 := TauCeti.RCLike.mul_conj_eq_one_iff.2 hz
  rw [diskAct_def, ← mul_div_assoc]
  congr 1
  simp only [circleDenominator_def, map_add, map_mul, conj_conj]
  linear_combination (-conj (entryB g)) * hzz

/-- The fractional linear map of `g` maps the unit circle to itself. -/
theorem norm_diskAct (g : SU11) {z : ℂ} (hz : ‖z‖ = 1) : ‖diskAct g z‖ = 1 := by
  rw [diskAct_eq_mul_conj_div g hz, norm_mul, hz, one_mul, norm_div, Complex.norm_conj,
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

/-! ### The fractional linear map on the unit disc -/

/-- The fractional linear map of `g` scales `1 - |z|²` by `|d|⁻²`:
`1 - |diskAct g z|² = (1 - |z|²) / |d|²` with `d = circleDenominator g z ≠ 0`. -/
theorem one_sub_norm_diskAct_sq (g : SU11) {z : ℂ} (hz : circleDenominator g z ≠ 0) :
    1 - ‖diskAct g z‖ ^ 2 = (1 - ‖z‖ ^ 2) / ‖circleDenominator g z‖ ^ 2 := by
  have hd : ‖circleDenominator g z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have key : ‖circleDenominator g z‖ ^ 2 - ‖entryA g * z + conj (entryB g)‖ ^ 2 =
      1 - ‖z‖ ^ 2 := by
    have hdet := g.norm_entryA_sq_sub_norm_entryB_sq
    simp only [circleDenominator_def, ← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re,
      mul_im, conj_re, conj_im] at hdet ⊢
    linear_combination (1 - (z.re * z.re + z.im * z.im)) * hdet
  rw [diskAct_def, norm_div, div_pow, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd, one_mul, key]

/-- The fractional linear map of `g` maps the open unit disc into itself. -/
theorem norm_diskAct_lt_one (g : SU11) {z : ℂ} (hz : ‖z‖ < 1) : ‖diskAct g z‖ < 1 := by
  have hd := circleDenominator_ne_zero g hz.le
  have h : 0 < 1 - ‖diskAct g z‖ ^ 2 := by
    rw [one_sub_norm_diskAct_sq g hd]
    have := one_sub_sq_norm_pos_of_norm_lt_one hz
    positivity
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (sub_pos.1 h)

/-- For `w = diskAct g 0`, we have `conj a * (1 - w * conj (diskAct g z)) = (conj (b z + conj a))⁻¹`
whenever `b z + conj a ≠ 0`. -/
theorem conj_entryA_mul_one_sub_diskAct_zero_mul_conj_diskAct (g : SU11) {z : ℂ}
    (hz : g.circleDenominator z ≠ 0) :
    conj (g.entryA) * (1 - g.diskAct 0 * conj (g.diskAct z)) =
      (conj (g.circleDenominator z))⁻¹ := by
  have ha : conj g.entryA ≠ 0 := (map_ne_zero _).2 (norm_ne_zero_iff.1 g.norm_entryA_pos.ne')
  have hz' : conj (g.circleDenominator z) ≠ 0 := (map_ne_zero _).2 hz
  refine eq_inv_of_mul_eq_one_left ?_
  rw [SU11.diskAct_def, SU11.diskAct_def, map_div₀]
  simp only [SU11.circleDenominator_def, mul_zero, zero_add, map_add, map_mul, conj_conj] at hz' ⊢
  field_simp
  linear_combination g.entryA_mul_conj_sub_entryB_mul_conj

/-- The derivative of the denominator `b z + conj a` is `b`. -/
theorem hasDerivAt_circleDenominator (g : SU11) (z : ℂ) :
    HasDerivAt (circleDenominator g) (entryB g) z := by
  simpa [funext (circleDenominator_def g)] using
    ((hasDerivAt_id z).const_mul (entryB g)).add_const (conj (entryA g))

/-- The denominator is entire. -/
@[fun_prop]
theorem differentiable_circleDenominator (g : SU11) : Differentiable ℂ (circleDenominator g) :=
  fun z ↦ (hasDerivAt_circleDenominator g z).differentiableAt

/-- The denominator `b z + conj a` is a continuous function of `z`. -/
@[fun_prop]
theorem continuous_circleDenominator (g : SU11) : Continuous (circleDenominator g) :=
  (differentiable_circleDenominator g).continuous

/-- The fractional linear map of `g` is measurable. -/
@[fun_prop]
theorem measurable_diskAct (g : SU11) : Measurable (diskAct g) := by
  simp only [funext (diskAct_def g)]
  fun_prop

/-- The derivative of the fractional linear map of `g` is `(b z + conj a)⁻²`. -/
theorem hasDerivAt_diskAct (g : SU11) {z : ℂ} (hz : circleDenominator g z ≠ 0) :
    HasDerivAt (diskAct g) ((circleDenominator g z ^ 2)⁻¹) z := by
  rw [funext (diskAct_def g), funext (circleDenominator_def g)]
  rw [circleDenominator_def] at hz
  simpa only [mul_comm (conj (entryB g)) (entryB g), entryA_mul_conj_sub_entryB_mul_conj,
    one_div] using hasDerivAt_mul_add_div_mul_add (k := entryA g) (l := conj (entryB g)) hz

/-- The fractional linear map is differentiable on the closed unit disc. -/
theorem differentiableOn_diskAct_closedBall (g : SU11) :
    DifferentiableOn ℂ (diskAct g) (Metric.closedBall 0 1) :=
  fun _ hz ↦ (hasDerivAt_diskAct g (circleDenominator_ne_zero g
    (mem_closedBall_zero_iff.1 hz))).differentiableAt.differentiableWithinAt

/-- The fractional linear map is holomorphic on the open unit disc. -/
@[fun_prop]
theorem differentiableOn_diskAct (g : SU11) :
    DifferentiableOn ℂ (diskAct g) (Metric.ball 0 1) :=
  (differentiableOn_diskAct_closedBall g).mono Metric.ball_subset_closedBall

/-- The fractional linear map of `g⁻¹` undoes that of `g`, at every point where the denominator
does not vanish. -/
@[simp]
theorem diskAct_inv_diskAct (g : SU11) {z : ℂ} (hz : circleDenominator g z ≠ 0) :
    diskAct g⁻¹ (diskAct g z) = z := by
  rw [← diskAct_mul g g⁻¹ hz, mul_inv_cancel, diskAct_one]

/-- The fractional linear map of `g` is a bijection of the open unit disc onto itself. -/
theorem bijOn_diskAct_ball (g : SU11) :
    Set.BijOn (diskAct g) (Metric.ball 0 1) (Metric.ball 0 1) := by
  have hmaps (h : SU11) : Set.MapsTo (diskAct h) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ mem_ball_zero_iff.2 (norm_diskAct_lt_one h (mem_ball_zero_iff.1 hz))
  have hinv (h : SU11) : Set.LeftInvOn (diskAct h⁻¹) (diskAct h) (Metric.ball 0 1) :=
    fun z hz ↦ diskAct_inv_diskAct h (circleDenominator_ne_zero h (mem_ball_zero_iff.1 hz).le)
  exact Set.InvOn.bijOn ⟨hinv g, by simpa using hinv g⁻¹⟩ (hmaps g) (hmaps g⁻¹)

/-- Every point of the open unit disc is the image of the centre under an element of `SU(1,1)`. -/
theorem exists_diskAct_zero_eq {w : ℂ} (hw : ‖w‖ < 1) : ∃ g : SU11, diskAct g 0 = w := by
  have hpos := one_sub_sq_norm_pos_of_norm_lt_one hw
  set s : ℝ := (√(1 - ‖w‖ ^ 2))⁻¹
  have hs : s ^ 2 * (1 - ‖w‖ ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hs0 : (s : ℂ) ≠ 0 := by
    rintro h
    simp [Complex.ofReal_eq_zero.1 h] at hs
  refine ⟨ofPair s (s * conj w) ?_, ?_⟩
  · rw [norm_mul, Complex.norm_conj, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linear_combination hs
  · rw [diskAct_def, circleDenominator_def, entryA_ofPair, entryB_ofPair]
    simp [hs0]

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

/-- The modulus `|b e^{iθ} + conj a|` is a continuous function of `θ`. -/
theorem continuous_norm_circleDenominator (g : SU11) :
    Continuous fun θ : 𝕋 ↦ ‖circleDenominator g (AddCircle.fourier 1 θ)‖ :=
  (continuous_circleDenominator_fourier.comp (Continuous.prodMk_right g)).norm

/-- The factor `|u|^s` is bounded on the circle by a continuous function of `g`. -/
theorem exists_continuous_norm_circleDenominator_rpow_le (s : ℝ) :
    ∃ C : SU11 → ℝ, Continuous C ∧
      ∀ g (θ : 𝕋), ‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ s ≤ C g := by
  let W : C(SU11 × 𝕋, ℝ) := ⟨fun p ↦ ‖circleDenominator p.1 (AddCircle.fourier 1 p.2)‖ ^ s,
    continuous_circleDenominator_fourier.norm.rpow_const fun p ↦
      .inl (norm_ne_zero_iff.2 (circleDenominator_fourier_ne_zero p.1 p.2))⟩
  exact ⟨fun g ↦ ‖W.curry g‖, W.curry.continuous.norm,
    fun g θ ↦ (le_abs_self _).trans ((W.curry g).norm_coe_le_norm θ)⟩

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
    exact differentiableOn_diskAct_closedBall g
  have hpow : DiffContOnCl ℂ (fun z ↦ diskAct g z ^ n) (Metric.ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact ⟨hdiff.differentiableOn.pow n, hdiff.continuousOn.pow n⟩
  have hw : diskAct g 0 ∈ Metric.ball (0 : ℂ) 1 :=
    (bijOn_diskAct_ball g).mapsTo (Metric.mem_ball_self one_pos)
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

/-- **Quasi-invariance.** Under the left action `g • θ = circleAct g⁻¹ θ` the Haar probability
measure of the circle is quasi-invariant, with density `|b e^{iθ} + conj a|⁻²`, where `(a, b)` is
the top row of `g`. -/
theorem isQuasiInvariantWith_haarAddCircle :
    (haarAddCircle (T := 2 * π)).IsQuasiInvariantWith fun (g : SU11) (θ : 𝕋) ↦
      ENNReal.ofReal (‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹ := by
  refine Measure.isQuasiInvariantWith_iff.2 fun g ↦ ?_
  have hden (z : ℂ) : entryA g⁻¹ - entryB g⁻¹ * z = circleDenominator g z := by
    rw [entryA_inv, entryB_inv, circleDenominator_def, neg_mul, sub_neg_eq_add, add_comm,
      starRingEnd_apply]
  rw [funext (circleMulAction_smul g), map_circleAct_haar]
  simp only [hden]

/-- The density of the Haar measure as a real power of the modulus of the denominator. -/
theorem inv_norm_circleDenominator_sq (g : SU11) (θ : 𝕋) :
    (‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹ =
      ‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ (-2 : ℝ) := by
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]

/-- The density of the Haar measure under the action is measurable. -/
theorem aemeasurable_ofReal_inv_norm_circleDenominator_sq (g : SU11) :
    AEMeasurable (fun θ : 𝕋 ↦ ENNReal.ofReal (‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹)
      (haarAddCircle (T := 2 * π)) :=
  ((continuous_norm_circleDenominator g).measurable.pow_const 2).inv.ennreal_ofReal.aemeasurable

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

/-- The modulus of the principal-series multiplier is `|u|^{2 Re τ}`,
`u = b e^{iθ} + conj a`. -/
theorem norm_principalMultiplier (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) :
    ‖principalMultiplier τ e g θ‖ = ‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ (2 * τ.re) := by
  have hn : 0 < ‖circleDenominator g (AddCircle.fourier 1 θ)‖ :=
    norm_pos_iff.2 (circleDenominator_fourier_ne_zero g θ)
  simp only [principalMultiplier_def, norm_mul, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hn.le, div_self hn.ne', one_pow, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hn, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]

/-- The squared modulus of the principal-series multiplier, as an extended nonnegative real. -/
theorem enorm_principalMultiplier_sq (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) :
    ‖principalMultiplier τ e g θ‖ₑ ^ 2 =
      ENNReal.ofReal (‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ (4 * τ.re)) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_principalMultiplier,
    ← Real.rpow_mul_natCast (norm_nonneg _)]
  congr 2
  push_cast
  ring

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

/-- Along the inverse map, the multiplier is the reciprocal of the multiplier of the inverse. -/
theorem principalMultiplier_circleAct_inv (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) :
    principalMultiplier τ e g (circleAct g⁻¹ θ) = (principalMultiplier τ e g⁻¹ θ)⁻¹ := by
  have h := principalMultiplier_mul τ e g⁻¹ g θ
  rw [inv_mul_cancel, principalMultiplier_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The density times the conjugate reciprocal multiplier is the multiplier with parameter
`-conj τ - 1`. -/
theorem principalMultiplier_adjoint (τ : ℂ) (e : Fin 2) (g : SU11) (θ : 𝕋) :
    (((‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        conj (principalMultiplier τ e g θ)⁻¹ = principalMultiplier (-conj τ - 1) e g θ := by
  set u := circleDenominator g (AddCircle.fourier 1 θ)
  have hn : 0 < ‖u‖ := norm_pos_iff.2 (circleDenominator_fourier_ne_zero g θ)
  have hr : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have harg : Complex.arg (‖u‖ : ℂ) ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hn.le]
    exact Real.pi_ne_zero.symm
  have hconj : conj ((‖u‖ : ℂ) ^ (2 * τ)) = (‖u‖ : ℂ) ^ (2 * conj τ) := by
    have h := (Complex.cpow_conj (‖u‖ : ℂ) (2 * τ) harg).symm
    rwa [Complex.conj_ofReal, map_mul, map_ofNat] at h
  have hphase : u / (‖u‖ : ℂ) * conj (u / (‖u‖ : ℂ)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hn.le, div_self hn.ne', one_pow, Complex.ofReal_one]
  have hexp : 2 * (-conj τ - 1) + 2 * conj τ = -((2 : ℕ) : ℂ) := by
    push_cast
    ring
  have hprod : principalMultiplier (-conj τ - 1) e g θ * conj (principalMultiplier τ e g θ) =
      (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    calc principalMultiplier (-conj τ - 1) e g θ * conj (principalMultiplier τ e g θ)
        = (‖u‖ : ℂ) ^ (2 * (-conj τ - 1)) * (u / (‖u‖ : ℂ)) ^ (e : ℕ) *
            ((‖u‖ : ℂ) ^ (2 * conj τ) * conj (u / (‖u‖ : ℂ)) ^ (e : ℕ)) := by
          rw [principalMultiplier_def, principalMultiplier_def, map_mul, map_pow, hconj]
      _ = (‖u‖ : ℂ) ^ (2 * (-conj τ - 1) + 2 * conj τ) *
            (u / (‖u‖ : ℂ) * conj (u / (‖u‖ : ℂ))) ^ (e : ℕ) := by
          rw [Complex.cpow_add _ _ hr, mul_pow]
          ring
      _ = (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
          rw [hexp, Complex.cpow_neg, Complex.cpow_natCast, hphase, one_pow, mul_one,
            Complex.ofReal_inv, Complex.ofReal_pow]
  have hm : principalMultiplier τ e g θ ≠ 0 := norm_ne_zero_iff.1 <| by
    rw [norm_principalMultiplier]
    exact (Real.rpow_pos_of_pos hn _).ne'
  rw [← hprod, mul_assoc, ← map_mul, mul_inv_cancel₀ hm, map_one, mul_one]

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

/-- For general `τ`, the modulus of the principal-series action is that of the action with
parameter `-1/2` times `|u|^{2 Re τ + 1}`. -/
theorem norm_principalAction (τ : ℂ) (e : Fin 2) (g : SU11) (f : 𝕋 → ℂ) (θ : 𝕋) :
    ‖principalAction τ e g f θ‖ = ‖circleDenominator g (AddCircle.fourier 1 θ)‖ ^ (2 * τ.re + 1) *
      ‖principalAction (-1 / 2) e g f θ‖ := by
  have hn : 0 < ‖circleDenominator g (AddCircle.fourier 1 θ)‖ :=
    norm_pos_iff.2 (circleDenominator_fourier_ne_zero g θ)
  have hre : (2 : ℝ) * (-1 / 2 : ℂ).re = -1 := by norm_num
  rw [principalAction_def, principalAction_def, norm_mul, norm_mul, norm_principalMultiplier,
    norm_principalMultiplier, hre, ← mul_assoc, ← Real.rpow_add hn, add_neg_cancel_right]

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

/-! ### Rotations -/

/-- The denominator of a rotation is constant on the complex plane. -/
@[simp] theorem circleDenominator_rotation (α : ℝ) (z : ℂ) :
    circleDenominator (rotation α) z = Complex.exp (-(α / 2 : ℝ) * Complex.I) := by
  simp only [circleDenominator_def, entryA_rotation, entryB_rotation, zero_mul, zero_add]
  rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.coe_exp, Complex.ofReal_neg]

/-- The disc action of a rotation multiplies by `e^{iα}`. -/
@[simp] theorem diskAct_rotation (α : ℝ) (z : ℂ) :
    diskAct (rotation α) z = Complex.exp (α * Complex.I) * z := by
  simp only [diskAct_def, circleDenominator_rotation, entryA_rotation, entryB_rotation,
    Circle.coe_exp, map_zero, add_zero]
  rw [mul_div_right_comm, ← Complex.exp_sub]
  congr 2
  push_cast
  ring

/-- The rotation `k_α` translates the angle by `α`. -/
theorem circleAct_rotation (α : ℝ) (θ : 𝕋) : circleAct (rotation α) θ = (α : 𝕋) + θ := by
  refine injective_toCircle Real.two_pi_pos.ne' (Subtype.ext ?_)
  rw [coe_toCircle_circleAct, diskAct_rotation, toCircle_add, Circle.coe_mul,
    toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]

/-- On a rotation `k_α` the principal-series multiplier is the constant `e^{-i e α / 2}`. -/
theorem principalMultiplier_rotation (τ : ℂ) (e : Fin 2) (α : ℝ) (θ : 𝕋) :
    principalMultiplier τ e (rotation α) θ = Complex.exp (-((e : ℂ) * α / 2) * Complex.I) := by
  have hnorm : ‖Complex.exp (-(α / 2 : ℝ) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [principalMultiplier_def]
  simp only [circleDenominator_rotation, hnorm, Complex.ofReal_one, Complex.one_cpow,
    one_mul, div_one, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

end TauCeti.SU11
