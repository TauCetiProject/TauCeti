/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.Euler.Basic
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Orthogonality
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# The Haar measure of `SU(2)` in Euler angles

The **Euler-angle measure** is `(16π²)⁻¹ sin β dα dβ dγ` on the box `eulerBox`
(`0 ≤ α < 2π`, `0 < β < π`, `-2π ≤ γ < 2π`). Its image under the Euler parametrization
`(α, β, γ) ↦ euler α β γ` is the normalized Haar measure of `SU(2)` (Vilenkin–Klimyk, Vol. 1,
§6.1.4, (1)). Consequently every Haar integral on `SU(2)` is
`(16π²)⁻¹ ∫_box f(euler α β γ) sin β`.

Both measures are finite, so they agree once they integrate a point-separating star subalgebra
of bounded continuous functions alike
(`MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish`).
The subalgebra is spanned by the monomials `g₀₀^a conj(g₀₀)^b g₀₁^c conj(g₀₁)^d` in the top row
of `g`. Multiplication by the torus on either side multiplies such a monomial by a phase, so on
both sides only the balanced monomials (`a = b`, `c = d`) have nonzero integral: on the Haar side by
invariance, in Euler angles because the angular integrals of nonconstant characters vanish. Using
`|g₀₀|² + |g₀₁|² = 1` the balanced monomials reduce to the moments of `|g₀₀|²`, which are
`(n + 1)⁻¹` on both sides: for Haar measure by Schur orthogonality of the highest-weight matrix
element `D^{n/2}_{n/2, n/2}(g) = g₀₀^n`, in Euler angles by an elementary integral in `β`.

## Main definitions

* `TauCeti.SU2.eulerMeasure`: the measure `(16π²)⁻¹ sin β dα dβ dγ` on `eulerBox`.

## Main results

* `TauCeti.SU2.integral_eulerMeasure`: an integral against `eulerMeasure` is
  `(16π²)⁻¹ ∫_box sin β • F(α, β, γ)`.
* `TauCeti.SU2.integral_eulerMeasure_mul_mul`: the integral of `F(α) G(β) H(γ)` against
  `eulerMeasure` splits into three one-dimensional integrals.
* `TauCeti.SU2.haarProb_eq_map_eulerMeasure`: the normalized Haar measure of `SU(2)` is the
  image of `eulerMeasure` under the Euler parametrization.
* `TauCeti.SU2.isProbabilityMeasure_eulerMeasure`: `eulerMeasure` is a probability measure.
* `TauCeti.SU2.integral_haarProb_eq_setIntegral_eulerBox`,
  `TauCeti.SU2.integral_haarProb_eq_smul_setIntegral_eulerBox`: the Haar integral of an a.e.
  strongly measurable function in Euler angles.
* `TauCeti.SU2.map_pauliRotation_haarProb`: the image of the normalized Haar measure of `SU(2)`
  under the Pauli rotation is the normalized Haar measure of `SO(3)`, viewed in the `3 × 3` real
  matrices.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.1.4, (1), p. 275.
* J. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (8.3.4), p. 291.
* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.6.1), p. 62 (the `SO(3)` form, with `γ ∈ [0, 2π]` and the factor `(8π²)⁻¹`).

The proof of `haarProb_eq_map_eulerMeasure` is adapted from B. Braams, `lean-SFVK`,
`SFVK/SU2/Coordinates.lean` (<https://github.com/bjbraams/lean-SFVK>).
-/

public section

open Complex MeasureTheory Set
open scoped BoundedContinuousFunction ComplexConjugate Real

namespace TauCeti.SU2

/-! ### The Euler-angle measure -/

/-- The Euler-angle measure `(16π²)⁻¹ sin β dα dβ dγ` on `eulerBox`. -/
noncomputable def eulerMeasure : Measure (ℝ × ℝ × ℝ) :=
  ENNReal.ofReal (16 * π ^ 2)⁻¹ •
    (volume.restrict eulerBox).withDensity fun p ↦ ENNReal.ofReal (Real.sin p.2.1)

/-- The Euler-angle measure as a weighted restriction of Lebesgue measure. -/
theorem eulerMeasure_def :
    eulerMeasure = ENNReal.ofReal (16 * π ^ 2)⁻¹ •
      (volume.restrict eulerBox).withDensity fun p ↦ ENNReal.ofReal (Real.sin p.2.1) :=
  (rfl)

/-- The Euler box is a measurable set. -/
theorem measurableSet_eulerBox : MeasurableSet eulerBox := by
  rw [eulerBox_def]
  exact measurableSet_Ico.prod (measurableSet_Ioo.prod measurableSet_Ico)

/-- The Euler-angle measure is finite: its density is at most one on a bounded box. -/
private theorem isFiniteMeasure_eulerMeasure : IsFiniteMeasure eulerMeasure := by
  constructor
  rw [eulerMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  calc
    _ ≤ ∫⁻ _ : ℝ × ℝ × ℝ, 1 ∂volume.restrict eulerBox :=
      lintegral_mono fun p ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.sin_le_one _)
    _ < ⊤ := by
      simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, eulerBox_def,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- An integral against the Euler-angle measure is a set integral over `eulerBox` with the weight
`(16π²)⁻¹ sin β`. -/
theorem integral_eulerMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℝ × ℝ → E) :
    ∫ p, F p ∂eulerMeasure =
      ((16 * π ^ 2)⁻¹ : ℝ) • ∫ p in eulerBox, Real.sin p.2.1 • F p := by
  rw [eulerMeasure_def, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (by positivity)]
  congr 1
  refine setIntegral_congr_fun measurableSet_eulerBox fun p hp ↦ ?_
  have hβ := (mem_eulerBox.mp hp).2.1
  rw [ENNReal.toReal_ofReal (Real.sin_nonneg_of_nonneg_of_le_pi hβ.1.le hβ.2.le)]

/-- **Fubini for the Euler-angle measure.** The integral against `eulerMeasure` of a product
`F(α) G(β) H(γ)` of functions of one angle each is `(16π²)⁻¹` times the product of the integrals
of `F` over `[0, 2π)`, of `G(β) sin β` over `(0, π)` and of `H` over `[-2π, 2π)`. -/
theorem integral_eulerMeasure_mul_mul (F G H : ℝ → ℂ) :
    ∫ p, F p.1 * G p.2.1 * H p.2.2 ∂eulerMeasure =
      ((16 * π ^ 2)⁻¹ : ℝ) * (∫ α in Ico 0 (2 * π), F α) *
        (∫ β in Ioo 0 π, G β * Real.sin β) * ∫ γ in Ico (-(2 * π)) (2 * π), H γ := by
  have h (p : ℝ × ℝ × ℝ) : Real.sin p.2.1 • (F p.1 * G p.2.1 * H p.2.2) =
      F p.1 * ((G p.2.1 * Real.sin p.2.1) * H p.2.2) := by
    rw [Complex.real_smul]
    ring
  simp_rw [integral_eulerMeasure, h]
  rw [Complex.real_smul, eulerBox_def, Measure.volume_eq_prod,
    setIntegral_prod_mul F (fun q : ℝ × ℝ ↦ (G q.1 * Real.sin q.1) * H q.2),
    Measure.volume_eq_prod, setIntegral_prod_mul (fun β ↦ G β * Real.sin β) H]
  ring

/-! ### Coordinate monomials -/

/-- The monomial `g₀₀^a conj(g₀₀)^b g₀₁^c conj(g₀₁)^d` in the top row of `g`. -/
private noncomputable def coordinateMonomial (a b c d : ℕ) (g : SU2) : ℂ :=
  (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ a * conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ^ b *
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ^ c * conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ^ d

/-- A coordinate monomial is continuous. -/
private theorem continuous_coordinateMonomial (a b c d : ℕ) :
    Continuous (coordinateMonomial a b c d) := by
  have h₀ : Continuous fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    continuous_subtypeVal.matrix_elem 0 0
  have h₁ : Continuous fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
    continuous_subtypeVal.matrix_elem 0 1
  unfold coordinateMonomial
  exact (((h₀.pow a).mul ((continuous_conj.comp h₀).pow b)).mul (h₁.pow c)).mul
    ((continuous_conj.comp h₁).pow d)

/-- The weight of a coordinate monomial for the left torus action. -/
private def leftWeight (a b c d : ℕ) : ℤ := (a : ℤ) - b + c - d

/-- The weight of a coordinate monomial for the right torus action. -/
private def rightWeight (a b c d : ℕ) : ℤ := (a : ℤ) - b - c + d

/-- Multiplying by torus elements on both sides multiplies a coordinate monomial by a phase. -/
private theorem coordinateMonomial_torusExp_mul_mul_torusExp (a b c d : ℕ) (θ φ : ℝ)
    (g : SU2) :
    coordinateMonomial a b c d (torusExp θ * g * torusExp φ) =
      exp (leftWeight a b c d * θ * I) * exp (rightWeight a b c d * φ * I) *
        coordinateMonomial a b c d g := by
  have h₀ : ((torusExp θ * g * torusExp φ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      exp (θ * I) * exp (φ * I) * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    simp only [Submonoid.coe_mul, coe_torusExp, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.cons_val_zero]
    ring
  have h₁ : ((torusExp θ * g * torusExp φ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      exp (θ * I) * exp (-(φ * I)) * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
    simp only [Submonoid.coe_mul, coe_torusExp, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hc (x : ℝ) : conj (exp (x * I)) = exp (-(x * I)) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have hc' (x : ℝ) : conj (exp (-(x * I))) = exp (x * I) := by
    rw [← exp_conj, map_neg, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg]
  calc
    _ = (exp (a * (θ * I)) * exp (b * -(θ * I)) * exp (c * (θ * I)) * exp (d * -(θ * I))) *
          (exp (a * (φ * I)) * exp (b * -(φ * I)) * exp (c * -(φ * I)) * exp (d * (φ * I))) *
          coordinateMonomial a b c d g := by
      simp only [coordinateMonomial, h₀, h₁, map_mul, hc, hc', mul_pow, ← exp_natCast_mul]
      ring
    _ = _ := by
      simp only [← exp_add, leftWeight, rightWeight]
      congr 2
      push_cast
      ring

/-! ### Coordinate monomials in Euler angles -/

/-- In Euler angles a coordinate monomial separates into a phase in `α`, a function of `β` and
a phase in `γ`. -/
private theorem coordinateMonomial_euler (a b c d : ℕ) (p : ℝ × ℝ × ℝ) :
    coordinateMonomial a b c d (euler p.1 p.2.1 p.2.2) =
      exp (leftWeight a b c d * (p.1 / 2 : ℝ) * I) *
        ((Real.cos (p.2.1 / 2) : ℂ) ^ (a + b) * (Real.sin (p.2.1 / 2) : ℂ) ^ (c + d)) *
          exp (rightWeight a b c d * (p.2.2 / 2 : ℝ) * I) := by
  rw [euler_def, coordinateMonomial_torusExp_mul_mul_torusExp]
  have h₀ : (eulerMiddle p.2.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Real.cos (p.2.1 / 2) := by
    simp [coe_eulerMiddle]
  have h₁ : (eulerMiddle p.2.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = Real.sin (p.2.1 / 2) := by
    simp [coe_eulerMiddle]
  simp only [coordinateMonomial, h₀, h₁, conj_ofReal, pow_add]
  ring

/-- The Euler-angle integral of an unbalanced coordinate monomial vanishes. -/
private theorem integral_coordinateMonomial_euler_eq_zero {a b c d : ℕ}
    (hne : a ≠ b ∨ c ≠ d) :
    ∫ p, coordinateMonomial a b c d (euler p.1 p.2.1 p.2.2) ∂eulerMeasure = 0 := by
  simp_rw [coordinateMonomial_euler]
  rw [integral_eulerMeasure_mul_mul (fun α ↦ exp (leftWeight a b c d * (α / 2 : ℝ) * I))
    (fun β ↦ (Real.cos (β / 2) : ℂ) ^ (a + b) * (Real.sin (β / 2) : ℂ) ^ (c + d))
    (fun γ ↦ exp (rightWeight a b c d * (γ / 2 : ℝ) * I))]
  by_cases hr : rightWeight a b c d = 0
  · -- the phase in `α` has the nonzero integral frequency `a - b`
    have hl : leftWeight a b c d = 2 * ((a : ℤ) - b) := by
      simp only [leftWeight, rightWeight] at hr ⊢
      omega
    have hk : (a : ℤ) - b ≠ 0 := by
      simp only [rightWeight] at hr
      omega
    have hα : ∫ α in Ico 0 (2 * π), exp (leftWeight a b c d * (α / 2 : ℝ) * I) = 0 := by
      have h (α : ℝ) :
          exp (leftWeight a b c d * (α / 2 : ℝ) * I) = exp (((a : ℤ) - b : ℤ) * α * I) := by
        rw [hl]
        push_cast
        ring_nf
      simp_rw [h]
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simpa only [zero_add, ite_eq_right hk] using
        integral_add_two_pi_cexp_intCast_mul_mul_I ((a : ℤ) - b) 0
    rw [hα, mul_zero, zero_mul, zero_mul]
  · -- the phase in `γ` has the nonzero half-integral frequency `rightWeight a b c d / 2`
    have hle : -(2 * π) ≤ 2 * π := by linarith [Real.pi_pos]
    have hγ : ∫ γ in Ico (-(2 * π)) (2 * π), exp (rightWeight a b c d * (γ / 2 : ℝ) * I) = 0 := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_comp_div (fun x : ℝ ↦ exp (rightWeight a b c d * x * I))
          two_ne_zero, show -(2 * π) / 2 = -π by ring, show 2 * π / 2 = π by ring,
        integral_cexp_intCast_mul_mul_I, ite_eq_right hr, smul_zero]
    rw [hγ, mul_zero]

/-- The Euler-angle moments of `|g₀₀|²` are `(n + 1)⁻¹`. -/
private theorem integral_coordinateMonomial_euler_radial (n : ℕ) :
    ∫ p, coordinateMonomial n n 0 0 (euler p.1 p.2.1 p.2.2) ∂eulerMeasure = ((n : ℂ) + 1)⁻¹ := by
  have hpoint (p : ℝ × ℝ × ℝ) : coordinateMonomial n n 0 0 (euler p.1 p.2.1 p.2.2) =
      (fun _ : ℝ ↦ (1 : ℂ)) p.1 * (fun β : ℝ ↦ (Real.cos (β / 2) : ℂ) ^ (n + n)) p.2.1 *
        (fun _ : ℝ ↦ (1 : ℂ)) p.2.2 := by
    simp [coordinateMonomial_euler, leftWeight, rightWeight]
  -- the antiderivative of `cos(β/2)^{2n} sin β` is `-2 cos(β/2)^{2n+2} / (n + 1)`
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ -(2 / ((n : ℝ) + 1)) * (Real.cos (y / 2) ^ 2) ^ (n + 1))
        ((Real.cos (x / 2) ^ 2) ^ n * Real.sin x) x := by
    have h : HasDerivAt (fun y : ℝ ↦ Real.cos (y / 2)) (-Real.sin (x / 2) * (1 / 2)) x :=
      ((hasDerivAt_id' x).div_const 2).cos
    convert ((h.pow 2).pow (n + 1)).const_mul (-(2 / ((n : ℝ) + 1))) using 1
    have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      rw [← Real.sin_two_mul, mul_div_cancel₀ x two_ne_zero]
    rw [hsin, Pi.pow_apply]
    push_cast
    field_simp
  have hmid : ∫ β in Ioo 0 π, (Real.cos (β / 2) : ℂ) ^ (n + n) * Real.sin β =
      (2 / ((n : ℝ) + 1) : ℝ) := by
    simp_rw [← two_mul, pow_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        ((by fun_prop : Continuous fun β : ℝ ↦ (Real.cos (β / 2) ^ 2) ^ n * Real.sin β)
          |>.intervalIntegrable _ _)]
    simp
  simp_rw [hpoint]
  rw [integral_eulerMeasure_mul_mul (fun _ ↦ 1) (fun β ↦ (Real.cos (β / 2) : ℂ) ^ (n + n))
    (fun _ ↦ 1), hmid]
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ico,
    Complex.real_smul, mul_one, sub_zero, sub_neg_eq_add,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π + 2 * π)]
  push_cast
  field_simp
  ring

/-! ### Coordinate monomials under Haar measure -/

/-- The Haar integral of an unbalanced coordinate monomial vanishes, by torus invariance. -/
private theorem integral_coordinateMonomial_haar_eq_zero {a b c d : ℕ}
    (hne : a ≠ b ∨ c ≠ d) :
    ∫ g, coordinateMonomial a b c d g ∂haarProb SU2 = 0 := by
  have hπ (k : ℤ) (hk : k ≠ 0) : exp (k * (π / k : ℂ) * I) = -1 := by
    rw [mul_div_cancel₀ _ (Int.cast_ne_zero.2 hk), exp_pi_mul_I]
  by_cases hl : leftWeight a b c d = 0
  · have hr : rightWeight a b c d ≠ 0 := by
      simp only [leftWeight, rightWeight] at hl ⊢
      omega
    refine integral_eq_zero_of_mul_right_eq_neg (g := torusExp (π / rightWeight a b c d)) ?_
    intro g
    have h := coordinateMonomial_torusExp_mul_mul_torusExp a b c d 0
      (π / rightWeight a b c d) g
    simpa only [torusExp_zero, one_mul, ofReal_zero, mul_zero, zero_mul, exp_zero,
      ofReal_div, ofReal_intCast, hπ _ hr, neg_one_mul] using h
  · refine integral_eq_zero_of_mul_left_eq_neg (g := torusExp (π / leftWeight a b c d)) ?_
    intro g
    have h := coordinateMonomial_torusExp_mul_mul_torusExp a b c d
      (π / leftWeight a b c d) 0 g
    simpa only [torusExp_zero, mul_one, ofReal_zero, mul_zero, zero_mul, exp_zero,
      ofReal_div, ofReal_intCast, hπ _ hl, neg_one_mul] using h

/-- A balanced coordinate monomial is a product of powers of `|g₀₀|²` and `|g₀₁|²`. -/
private theorem coordinateMonomial_balanced (a b : ℕ) (g : SU2) :
    coordinateMonomial a a b b g =
      (normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) : ℂ) ^ a *
        (normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) : ℂ) ^ b := by
  rw [coordinateMonomial, ← mul_pow, mul_conj, mul_assoc, ← mul_pow, mul_conj]

/-- Using `|g₀₁|² = 1 - |g₀₀|²`, a balanced monomial lowers its second exponent. -/
private theorem coordinateMonomial_balanced_succ (a b : ℕ) (g : SU2) :
    coordinateMonomial a a (b + 1) (b + 1) g =
      coordinateMonomial a a b b g - coordinateMonomial (a + 1) (a + 1) b b g := by
  have h : (normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) : ℂ) =
      1 - normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    rw [eq_sub_iff_add_eq', ← ofReal_add, normSq_apply_zero_zero_add_normSq_apply_zero_one,
      ofReal_one]
  simp only [coordinateMonomial_balanced, pow_succ, h]
  ring

/-! ### Haar measure in Euler angles -/

/-- The image of the Euler-angle measure on `SU(2)`. -/
private noncomputable def eulerPushforward : Measure SU2 :=
  eulerMeasure.map fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2

private instance : IsFiniteMeasure eulerPushforward :=
  have := isFiniteMeasure_eulerMeasure
  Measure.isFiniteMeasure_map _ _

/-- A continuous function integrates against `eulerPushforward` through Euler angles. -/
private theorem integral_eulerPushforward {f : SU2 → ℂ} (hf : Continuous f) :
    ∫ g, f g ∂eulerPushforward = ∫ p, f (euler p.1 p.2.1 p.2.2) ∂eulerMeasure :=
  integral_map continuous_euler.aemeasurable hf.aestronglyMeasurable

/-- The two measures integrate balanced coordinate monomials alike. -/
private theorem integral_coordinateMonomial_balanced (a b : ℕ) :
    ∫ g, coordinateMonomial a a b b g ∂haarProb SU2 =
      ∫ g, coordinateMonomial a a b b g ∂eulerPushforward := by
  induction b generalizing a with
  | zero =>
    rw [integral_eulerPushforward (continuous_coordinateMonomial _ _ _ _),
      integral_coordinateMonomial_euler_radial]
    simp_rw [coordinateMonomial_balanced, pow_zero, mul_one, ← ofReal_pow]
    rw [integral_complex_ofReal, integral_normSq_apply_zero_zero_pow]
    norm_num
  | succ b ih =>
    have hi (μ : Measure SU2) [IsFiniteMeasure μ] (a' b' : ℕ) :
        Integrable (coordinateMonomial a' a' b' b') μ :=
      (continuous_coordinateMonomial _ _ _ _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [coordinateMonomial_balanced_succ]
    rw [integral_sub (hi _ _ _) (hi _ _ _), integral_sub (hi _ _ _) (hi _ _ _), ih a, ih (a + 1)]

/-- The two measures integrate every coordinate monomial alike. -/
private theorem integral_coordinateMonomial_eq (a b c d : ℕ) :
    ∫ g, coordinateMonomial a b c d g ∂haarProb SU2 =
      ∫ g, coordinateMonomial a b c d g ∂eulerPushforward := by
  by_cases h : a = b ∧ c = d
  · obtain ⟨rfl, rfl⟩ := h
    exact integral_coordinateMonomial_balanced _ _
  · have hne : a ≠ b ∨ c ≠ d := not_and_or.mp h
    rw [integral_coordinateMonomial_haar_eq_zero hne,
      integral_eulerPushforward (continuous_coordinateMonomial _ _ _ _),
      integral_coordinateMonomial_euler_eq_zero hne]

/-- A coordinate monomial as a bounded continuous function. -/
private noncomputable def boundedCoordinateMonomial (m : ℕ × ℕ × ℕ × ℕ) : SU2 →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨coordinateMonomial m.1 m.2.1 m.2.2.1 m.2.2.2, continuous_coordinateMonomial _ _ _ _⟩

/-- The bundled coordinate monomial evaluates to the coordinate monomial. -/
private theorem boundedCoordinateMonomial_apply (m : ℕ × ℕ × ℕ × ℕ) (g : SU2) :
    boundedCoordinateMonomial m g = coordinateMonomial m.1 m.2.1 m.2.2.1 m.2.2.2 g :=
  (rfl)

/-- The coordinate monomials form a submonoid of the bounded continuous functions. -/
private noncomputable def coordinateMonomials : Submonoid (SU2 →ᵇ ℂ) where
  carrier := range boundedCoordinateMonomial
  one_mem' := ⟨(0, 0, 0, 0), by ext g; simp [boundedCoordinateMonomial_apply, coordinateMonomial]⟩
  mul_mem' := by
    rintro _ _ ⟨⟨a, b, c, d⟩, rfl⟩ ⟨⟨a', b', c', d'⟩, rfl⟩
    refine ⟨(a + a', b + b', c + c', d + d'), ?_⟩
    ext g
    simp only [boundedCoordinateMonomial_apply, FunLike.coe_mul, Pi.mul_apply,
      coordinateMonomial, pow_add]
    ring

open scoped Pointwise in
/-- Complex conjugation exchanges the paired exponents of a coordinate monomial. -/
private theorem star_coordinateMonomials_subset :
    star (coordinateMonomials : Set (SU2 →ᵇ ℂ)) ⊆ coordinateMonomials := by
  rintro f ⟨⟨a, b, c, d⟩, h⟩
  refine ⟨(b, a, d, c), ?_⟩
  rw [← star_star f, ← h]
  ext g
  simp only [boundedCoordinateMonomial_apply, BoundedContinuousFunction.star_apply,
    coordinateMonomial, Complex.star_def, map_mul, map_pow, conj_conj]
  ring

/-- **Haar measure in Euler angles.** The normalized Haar measure of `SU(2)` is the image of
`eulerMeasure` under the Euler parametrization. -/
theorem haarProb_eq_map_eulerMeasure :
    haarProb SU2 = eulerMeasure.map fun p ↦ euler p.1 p.2.1 p.2.2 := by
  -- `SU(2)` is Polish, as a closed subset of the `2 × 2` complex matrices
  have : PolishSpace SU2 := Matrix.isCompact_specialUnitaryGroup.isClosed.polishSpace
  let A := StarAlgebra.adjoin ℂ (coordinateMonomials : Set (SU2 →ᵇ ℂ))
  have hspan : A.toSubalgebra.toSubmodule =
      Submodule.span ℂ (coordinateMonomials : Set (SU2 →ᵇ ℂ)) := by
    rw [StarAlgebra.adjoin_eq_span, union_eq_left.2 star_coordinateMonomials_subset,
      Submonoid.closure_eq]
  have hmem (m : ℕ × ℕ × ℕ × ℕ) : boundedCoordinateMonomial m ∈ A :=
    StarAlgebra.subset_adjoin _ _ ⟨m, rfl⟩
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (P' := eulerPushforward)
    (A := A) ?_ fun f hfA ↦ ?_
  · intro g h hne
    by_cases ha : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    · have hb : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
        fun hb ↦ hne (eq_of_topRow_eq ha hb)
      refine ⟨_, ⟨_, StarSubalgebra.mem_map.mpr ⟨_, hmem (0, 0, 1, 0), rfl⟩, rfl⟩, ?_⟩
      simpa [boundedCoordinateMonomial_apply, coordinateMonomial] using hb
    · refine ⟨_, ⟨_, StarSubalgebra.mem_map.mpr ⟨_, hmem (1, 0, 0, 0), rfl⟩, rfl⟩, ?_⟩
      simpa [boundedCoordinateMonomial_apply, coordinateMonomial] using ha
  · have h : f ∈ A.toSubalgebra.toSubmodule := by
      rw [Subalgebra.mem_toSubmodule, StarSubalgebra.mem_toSubalgebra]
      exact hfA
    rw [hspan] at h
    clear hfA
    induction h using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨a, b, c, d⟩, rfl⟩ := hf
      exact integral_coordinateMonomial_eq a b c d
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [integral_add (f.integrable _) (g.integrable _),
        integral_add (f.integrable _) (g.integrable _), hf, hg]
    | smul c f _ hf =>
      simp only [FunLike.coe_smul, Pi.smul_apply, integral_smul, hf]

/-- The Euler-angle measure is a probability measure: `∫ sin β` over `eulerBox` is `16π²`. -/
instance isProbabilityMeasure_eulerMeasure : IsProbabilityMeasure eulerMeasure := by
  constructor
  have h := congrArg (fun μ : Measure SU2 ↦ μ univ) haarProb_eq_map_eulerMeasure
  simp only [Measure.map_apply continuous_euler.measurable MeasurableSet.univ, preimage_univ,
    measure_univ] at h
  exact h.symm

/-- **The Haar integral in Euler angles**, for functions with values in a real normed space: for
every a.e. strongly measurable `f`, `∫ f = (16π²)⁻¹ ∫_box sin β • f(euler α β γ)`. -/
theorem integral_haarProb_eq_smul_setIntegral_eulerBox {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : SU2 → E} (hf : AEStronglyMeasurable f (haarProb SU2)) :
    ∫ g, f g ∂haarProb SU2 =
      ((16 * π ^ 2)⁻¹ : ℝ) • ∫ p in eulerBox, Real.sin p.2.1 • f (euler p.1 p.2.1 p.2.2) := by
  rw [haarProb_eq_map_eulerMeasure] at hf ⊢
  rw [integral_map continuous_euler.aemeasurable hf, integral_eulerMeasure]

/-- **The Haar integral in Euler angles.** For every a.e. strongly measurable complex-valued `f`,
in particular for every Haar-integrable `f`, `∫ f = (16π²)⁻¹ ∫_box f(euler α β γ) sin β`. -/
theorem integral_haarProb_eq_setIntegral_eulerBox {f : SU2 → ℂ}
    (hf : AEStronglyMeasurable f (haarProb SU2)) :
    ∫ g, f g ∂haarProb SU2 =
      ((16 * π ^ 2)⁻¹ : ℝ) * ∫ p in eulerBox, f (euler p.1 p.2.1 p.2.2) * Real.sin p.2.1 := by
  rw [integral_haarProb_eq_smul_setIntegral_eulerBox hf, Complex.real_smul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun p ↦ (Complex.real_smul ..).trans (mul_comm _ _))

/-- Integration in Euler angles works even for nonmeasurable functions, since the Euler
parametrization is injective on the box supporting the measure. -/
theorem integral_haarProb_eq_integral_eulerMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : SU2 → E) :
    ∫ g, f g ∂haarProb SU2 = ∫ p, f (euler p.1 p.2.1 p.2.2) ∂eulerMeasure := by
  have : PolishSpace SU2 := Matrix.isCompact_specialUnitaryGroup.isClosed.polishSpace
  have := measurableSet_eulerBox.standardBorel
  have he : MeasurableEmbedding ((fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) ∘
      (Subtype.val : eulerBox → ℝ × ℝ × ℝ)) :=
    (continuous_euler.measurable.comp measurable_subtypeVal).measurableEmbedding
      bijOn_euler.injOn.injective
  have hr : eulerMeasure.restrict eulerBox = eulerMeasure := by
    rw [eulerMeasure_def, Measure.restrict_smul, restrict_withDensity measurableSet_eulerBox,
      Measure.restrict_restrict measurableSet_eulerBox, inter_self]
  rw [haarProb_eq_map_eulerMeasure, ← hr, ← map_comap_subtypeVal measurableSet_eulerBox,
    Measure.map_map continuous_euler.measurable measurable_subtypeVal, he.integral_map,
    (MeasurableEmbedding.subtypeVal measurableSet_eulerBox).integral_map]
  rfl

/-- The Haar integral of a function on `SU(2)` whose value in Euler angles is a product
`u(β) e(γ)` is the spherical average of this product. Independence of the first angle
forces the product to have period `2π` in the last angle. -/
theorem integral_haarProb_of_euler_eq_mul {f : SU2 → ℂ} {u e : ℝ → ℂ}
    (h : ∀ α β γ, f (euler α β γ) = u β * e γ) :
    ∫ g, f g ∂haarProb SU2 =
      (4 * π)⁻¹ * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, u θ * e φ * Real.sin θ := by
  rw [integral_haarProb_eq_integral_eulerMeasure]
  simp only [h]
  by_cases hu : ∀ β, u β = 0
  · simp [hu]
  obtain ⟨β, hβ⟩ := not_forall.mp hu
  have hp : Function.Periodic e (2 * π) := fun γ ↦ by
    apply mul_left_cancel₀ hβ
    rw [← h 0, ← h (2 * π)]
    congr 1
    apply Subtype.ext
    simp only [euler_def, add_div, mul_div_cancel_left₀ π two_ne_zero, zero_div,
      torusExp_zero, one_mul, torusExp_add, Submonoid.coe_mul, coe_torusExp_pi,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one]
  have hperiod : ∫ φ in Ico (-(2 * π)) (2 * π), e φ = 2 * ∫ φ in (0 : ℝ)..2 * π, e φ := by
    have h₂ := hp.intervalIntegral_add_zsmul_eq' 2 (-(2 * π))
    rw [hp.intervalIntegral_add_eq _ 0, zero_add] at h₂
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simpa only [zsmul_eq_mul, Int.cast_ofNat, show -(2 * π) + 2 * (2 * π) = 2 * π by ring] using h₂
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hint : (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, u θ * e φ * Real.sin θ) =
      (∫ θ in Set.Ioo 0 π, u θ * Real.sin θ) * ∫ φ in (0 : ℝ)..2 * π, e φ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring
  have hE := integral_eulerMeasure_mul_mul (fun _ ↦ 1) u e
  simp only [one_mul] at hE
  rw [hE, hperiod, hint, setIntegral_const,
    Real.volume_real_Ico_of_le (by positivity), Complex.real_smul]
  push_cast
  field_simp
  ring

/-! ### The Haar measure of `SO(3)` -/

/-- **Haar measure of `SO(3)`.** The image of the normalized Haar measure of `SU(2)` under the
Pauli rotation `g ↦ pauliRotation g`, with `g` viewed in the unitary group, is the image of the
normalized Haar measure of `SO(3)` in the `3 × 3` real matrices. -/
theorem map_pauliRotation_haarProb :
    (haarProb SU2).map (fun g : SU2 ↦
        pauliRotation (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g)) =
      (haarProb (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).map Subtype.val := by
  -- The double cover `toSO3` is a continuous surjective homomorphism of compact groups.
  have h := (MonoidHom.measurePreserving (μ := haarProb SU2)
    (ν := haarProb (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) continuous_toSO3 toSO3_surjective
    (by simp)).map_eq
  rw [← h, Measure.map_map continuous_subtypeVal.measurable continuous_toSO3.measurable]
  congr 1
  funext g
  exact (coe_toSO3 g).symm

end TauCeti.SU2
