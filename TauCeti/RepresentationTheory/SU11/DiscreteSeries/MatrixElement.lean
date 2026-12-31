/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.UnitDisc.Monomial
public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
public import TauCeti.RepresentationTheory.SU11.DiscreteSeries.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.SU11.GeneratingFunction

/-!
# Matrix elements of the holomorphic discrete series of `SU(1,1)`

For `k ≥ 2` let `C_j = (k - 1 + j).choose j`. The functions `φ_j(z) = √C_j z ^ j` are the monomial
basis `TauCeti.bergmanMonomialBasis` of the weighted Bergman space of the unit disc, and
`D_{j'j}(g) = ⟪φ_{j'}, T(g) φ_j⟫` are the matrix elements of the holomorphic discrete series
`T(g) = TauCeti.SU11.discreteAction k g` of weight `k`. In Euler angles they are phases times
the functions `𝔓^{-k/2}_{k/2+j', k/2+j}(cosh t)` of `TauCeti.SU11.boostMatrixElement`, up to the
factor `√(C_j / C_{j'})`, which comes from the normalization of the basis.

## Main definitions

* `TauCeti.SU11.discreteMatrixElement`: the matrix element `D_{j'j}(g)`.

## Main results

* `TauCeti.SU11.discreteMatrixElement_of_lt_two`: the matrix elements vanish for `k < 2`.
* `TauCeti.SU11.discreteMatrixElement_eq_inner`: `D_{j'j}(g)` as an inner product with a vector of
  the monomial basis.
* `TauCeti.SU11.discreteMatrixElement_eq_iteratedDeriv`: `D_{j'j}(g)` as a Taylor coefficient.
* `TauCeti.SU11.discreteMatrixElement_one`: `D_{j'j}(1) = δ_{j'j}`.
* `TauCeti.SU11.discreteMatrixElement_inv`, `TauCeti.SU11.hasSum_discreteMatrixElement_mul`:
  inversion gives the conjugate transpose and multiplication gives the matrix product.
* `TauCeti.SU11.discreteMatrixElement_rotation_mul`,
  `TauCeti.SU11.discreteMatrixElement_mul_rotation`: rotations on either side give phases.
* `TauCeti.SU11.discreteAction_boost_pow`, `TauCeti.SU11.discreteMatrixElement_boost_coeff`: the
  image of a monomial under a boost, and the generating function of the matrix
  elements of a boost.
* `TauCeti.SU11.discreteMatrixElement_boost`, `TauCeti.SU11.discreteMatrixElement_euler`: the
  matrix elements in terms of `TauCeti.SU11.boostMatrixElement`.
* `TauCeti.SU11.hasSum_norm_sq_discreteMatrixElement`: `Σ_{j'} |D_{j'j}(g)|² = 1`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.5.6 (5)–(10), pp. 321–322, and §6.7.1 (11)–(12′), p. 333.
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, §5-18,
  (5.171)–(5.176), pp. 234–236.
-/

public noncomputable section

open Complex MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace TauCeti.SU11

/-- The matrix element `D_{j'j}(g) = ⟪φ_{j'}, T(g) φ_j⟫` of the holomorphic discrete series of
weight `k`, where `φ_j(z) = √((k - 1 + j).choose j) z ^ j`. It is zero for `k < 2`, since the
weighted Bergman measure is then zero. -/
def discreteMatrixElement (k j' j : ℕ) (g : SU11) : ℂ :=
  (√(((k - 1 + j').choose j' : ℝ) * (k - 1 + j).choose j) : ℂ) *
    ∫ z, conj (z ^ j') * discreteAction k g (fun w ↦ w ^ j) z ∂bergmanMeasure k

/-- Unfolds `TauCeti.SU11.discreteMatrixElement` to its integral over the unit disc. -/
theorem discreteMatrixElement_def (k j' j : ℕ) (g : SU11) :
    discreteMatrixElement k j' j g =
      (√(((k - 1 + j').choose j' : ℝ) * (k - 1 + j).choose j) : ℂ) *
        ∫ z, conj (z ^ j') * discreteAction k g (fun w ↦ w ^ j) z ∂bergmanMeasure k :=
  (rfl)

/-- For `k < 2` the matrix elements vanish, since the weighted Bergman measure is zero. -/
@[simp]
theorem discreteMatrixElement_of_lt_two {k : ℕ} (hk : k < 2) (j' j : ℕ) (g : SU11) :
    discreteMatrixElement k j' j g = 0 := by
  rw [discreteMatrixElement_def, bergmanMeasure_eq_zero hk, integral_zero_measure, mul_zero]

/-- **Matrix elements as inner products.** If `u` is the class of `T(g) φ_j` in the weighted
Bergman space of the unit disc, then `D_{j'j}(g)` is the coefficient of `u` at the vector of index
`j'` of the monomial basis. -/
theorem discreteMatrixElement_eq_inner {k : ℕ} [Fact (2 ≤ k)] (j' j : ℕ) {g : SU11}
    {u : weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k)}
    (hu : (u : Lp ℂ 2 (bergmanMeasure k)) =ᵐ[bergmanMeasure k]
      discreteAction k g fun z ↦ (√((k - 1 + j).choose j) : ℂ) * z ^ j) :
    discreteMatrixElement k j' j g = ⟪bergmanMonomialBasis k j', u⟫_ℂ := by
  rw [discreteMatrixElement_def, Submodule.coe_inner, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bergmanMonomialBasis k j', hu] with z hz hz'
  have hs := discreteAction_smul k g (√((k - 1 + j).choose j) : ℂ) (fun w ↦ w ^ j)
  simp only [Pi.smul_def, smul_eq_mul] at hs
  rw [hz, hz', RCLike.inner_apply, Real.sqrt_mul (Nat.cast_nonneg _), ofReal_mul, map_mul,
    conj_ofReal, hs]
  ring

/-- **Matrix elements as Taylor coefficients.** For `k ≥ 2`, `D_{j'j}(g)` is the Taylor
coefficient of order `j'` at `0` of the image of `z ^ j` under the action of `g`, times
`√(C_j / C_{j'})` with `C_j = (k - 1 + j).choose j`. -/
theorem discreteMatrixElement_eq_iteratedDeriv (k j' j : ℕ) (hk : 2 ≤ k) (g : SU11) :
    discreteMatrixElement k j' j g =
      (√(((k - 1 + j).choose j : ℝ) / (k - 1 + j').choose j') : ℂ) *
        (iteratedDeriv j' (discreteAction k g fun w ↦ w ^ j) 0 / j'.factorial) := by
  have hC : (0 : ℝ) < (k - 1 + j').choose j' :=
    Nat.cast_pos.2 (Nat.choose_pos (Nat.le_add_left _ _))
  have hsqrt : √(((k - 1 + j').choose j' : ℝ) * (k - 1 + j).choose j) *
      ((k - 1 + j').choose j' : ℝ)⁻¹ = √(((k - 1 + j).choose j : ℝ) / (k - 1 + j').choose j') := by
    rw [Real.sqrt_mul hC.le, Real.sqrt_div' _ hC.le, mul_right_comm, ← div_eq_mul_inv,
      Real.sqrt_div_self, inv_mul_eq_div]
  have := isProbabilityMeasure_bergmanMeasure hk
  rw [discreteMatrixElement_def, integral_conj_pow_mul_bergmanMeasure hk
    (differentiableOn_discreteAction k g (by fun_prop))
    ((memLp_discreteAction_iff.2 (memLp_pow_bergmanMeasure k j 2)).integrable one_le_two),
    ← mul_assoc, ← hsqrt]
  push_cast
  ring

/-- At the identity the matrix elements are `δ_{j'j}`, for `k ≥ 2`. -/
@[simp]
theorem discreteMatrixElement_one (k j' j : ℕ) (hk : 2 ≤ k) :
    discreteMatrixElement k j' j 1 = if j' = j then 1 else 0 := by
  have := Fact.mk hk
  rw [discreteMatrixElement_eq_inner j' j (u := bergmanMonomialBasis k j)
    (by simpa using coeFn_bergmanMonomialBasis k j)]
  exact orthonormal_iff_ite.1 (bergmanMonomialBasis k).orthonormal j' j

private def translatedMonomial (k j : ℕ) (g : SU11) :
    weightedBergmanSpace ℂ (unitBallOpens ℂ) (bergmanMeasure k) :=
  WeightedBergmanSpace.of
    (discreteAction k g fun z ↦ (√((k - 1 + j).choose j) : ℂ) * z ^ j)
    (by
      simpa using differentiableOn_discreteAction k g
        (h := fun z ↦ (√((k - 1 + j).choose j) : ℂ) * z ^ j) (by fun_prop))
    (memLp_discreteAction_iff.2 ((memLp_pow_bergmanMeasure k j 2).const_mul _))

private theorem coeFn_translatedMonomial (k j : ℕ) (g : SU11) :
    (translatedMonomial k j g : Lp ℂ 2 (bergmanMeasure k)) =ᵐ[bergmanMeasure k]
      discreteAction k g fun z ↦ (√((k - 1 + j).choose j) : ℂ) * z ^ j :=
  WeightedBergmanSpace.coeFn_of _ _ _

private theorem inner_translatedMonomial (k : ℕ) (j' j : ℕ) (g h : SU11) :
    ⟪translatedMonomial k j' g, translatedMonomial k j h⟫_ℂ =
      discreteMatrixElement k j' j (g⁻¹ * h) := by
  rcases lt_or_ge k 2 with hk | hk
  · rw [discreteMatrixElement_of_lt_two hk, Submodule.coe_inner, L2.inner_def]
    exact integral_eq_zero_of_ae (by simp [Filter.EventuallyEq, bergmanMeasure_eq_zero hk])
  have := Fact.mk hk
  let φ (i : ℕ) (z : ℂ) := (√((k - 1 + i).choose i) : ℂ) * z ^ i
  let F (z : ℂ) := conj (φ j' z) * discreteAction k (g⁻¹ * h) (φ j) z
  have hmp := measurePreserving_diskAct k g
  have hF : AEStronglyMeasurable F (bergmanMeasure k) := by
    exact (show Continuous (fun z ↦ conj (φ j' z)) by unfold φ; fun_prop).aestronglyMeasurable.mul
      (aestronglyMeasurable_discreteAction_iff.2 (by unfold φ; fun_prop))
  have hd : Measurable fun z ↦ ‖(g.circleDenominator z)⁻¹‖ₑ ^ (2 * k) := by fun_prop
  have hfin : ∀ᵐ z ∂bergmanMeasure k, ‖(g.circleDenominator z)⁻¹‖ₑ ^ (2 * k) < ∞ :=
    ae_of_all _ fun z ↦ by finiteness
  trans ∫ z, F z ∂bergmanMeasure k
  · have hmap := integral_map hmp.measurable.aemeasurable (f := F) (by rw [hmp.map_eq]; exact hF)
    rw [hmp.map_eq, integral_withDensity_eq_integral_toReal_smul hd hfin] at hmap
    rw [hmap, Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_translatedMonomial k j' g, coeFn_translatedMonomial k j h,
      ae_mem_bergmanMeasure k] with z hz' hz hball
    have hm := discreteAction_mul k g (g⁻¹ * h) (φ j)
      (circleDenominator_ne_zero g (mem_ball_zero_iff.1 hball).le)
    rw [mul_inv_cancel_left] at hm
    rw [hz', hz, RCLike.inner_apply, mul_comm, hm]
    simp only [F, φ, discreteAction_def, map_mul, ENNReal.toReal_pow, toReal_eNorm,
      Complex.real_smul, zpow_neg, zpow_natCast, ← inv_pow, pow_mul', ofReal_pow]
    rw [mul_mul_mul_comm, Complex.conj_mul', norm_pow, ofReal_pow]
  · rw [discreteMatrixElement_eq_inner j' j (coeFn_translatedMonomial k j _),
      Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bergmanMonomialBasis k j',
      coeFn_translatedMonomial k j (g⁻¹ * h)] with z hz' hz
    rw [hz', hz, RCLike.inner_apply, mul_comm]

/-- Inversion gives the conjugate transpose of the discrete-series matrix. -/
@[simp]
theorem discreteMatrixElement_inv (k j' j : ℕ) (g : SU11) :
    discreteMatrixElement k j' j g⁻¹ = conj (discreteMatrixElement k j j' g) := by
  simpa only [inner_translatedMonomial, inv_one, one_mul, mul_one] using
    (inner_conj_symm (𝕜 := ℂ) (translatedMonomial k j' g) (translatedMonomial k j 1)).symm

/-- The matrix of a product is the convergent matrix product of the two discrete-series matrices. -/
theorem hasSum_discreteMatrixElement_mul (k j' j : ℕ) (g h : SU11) :
    HasSum (fun i ↦ discreteMatrixElement k j' i g * discreteMatrixElement k i j h)
      (discreteMatrixElement k j' j (g * h)) := by
  rcases lt_or_ge k 2 with hk | hk
  · simp [discreteMatrixElement_of_lt_two hk]
  have := Fact.mk hk
  have hs := (bergmanMonomialBasis k).hasSum_inner_mul_inner
    (translatedMonomial k j' g⁻¹) (translatedMonomial k j h)
  rw [inner_translatedMonomial, inv_inv] at hs
  refine hs.congr_fun fun i ↦ ?_
  rw [← inner_conj_symm, ← discreteMatrixElement_eq_inner i j' (coeFn_translatedMonomial k j' _),
    ← discreteMatrixElement_eq_inner i j (coeFn_translatedMonomial k j _),
    discreteMatrixElement_inv, conj_conj]

/-- A rotation on the right multiplies the matrix element by the phase of the weight `k/2 + j`. -/
theorem discreteMatrixElement_mul_rotation (k j' j : ℕ) (g : SU11) (γ : ℝ) :
    discreteMatrixElement k j' j (g * rotation γ) =
      Complex.exp (((k / 2 + j : ℝ) * γ : ℝ) * I) * discreteMatrixElement k j' j g := by
  rw [discreteMatrixElement_def, discreteMatrixElement_def, mul_left_comm (Complex.exp _),
    ← integral_const_mul (Complex.exp _)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_bergmanMeasure k] with z hz
  have hs := discreteAction_smul k g (Complex.exp (((k : ℂ) / 2 + j) * γ * I)) (fun w ↦ w ^ j)
  simp only [Pi.smul_def, smul_eq_mul] at hs
  rw [discreteAction_mul k g _ _ (circleDenominator_ne_zero g (mem_ball_zero_iff.1 hz).le),
    (discreteAction_rotation k j γ).1, hs]
  push_cast
  ring

/-- A rotation on the left multiplies the matrix element by the phase of the weight `k/2 + j'`. -/
theorem discreteMatrixElement_rotation_mul (k j' j : ℕ) (α : ℝ) (g : SU11) :
    discreteMatrixElement k j' j (rotation α * g) =
      Complex.exp (((k / 2 + j' : ℝ) * α : ℝ) * I) * discreteMatrixElement k j' j g := by
  rcases lt_or_ge k 2 with hk | hk
  · simp only [discreteMatrixElement_of_lt_two hk, mul_zero]
  have hact : discreteAction k (rotation α * g) (fun w ↦ w ^ j) =ᶠ[𝓝 0] fun z ↦
      Complex.exp ((k / 2 * α : ℝ) * I) *
        discreteAction k g (fun w ↦ w ^ j) (Complex.exp (α * I) * z) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [discreteAction_mul k _ g _ (circleDenominator_ne_zero _ (mem_ball_zero_iff.1 hz).le),
      discreteAction_rotation_apply]
  have hderiv := congrFun (iteratedDeriv_comp_mul_left j' (Complex.exp (α * I))
    (discreteAction k g fun w ↦ w ^ j)) 0
  simp only [mul_zero, smul_eq_mul] at hderiv
  rw [discreteMatrixElement_eq_iteratedDeriv k j' j hk,
    discreteMatrixElement_eq_iteratedDeriv k j' j hk,
    hact.iteratedDeriv_eq, iteratedDeriv_const_mul_field, hderiv, ← Complex.exp_natCast_mul,
    show (((k / 2 + j' : ℝ) * α : ℝ) : ℂ) * I = (k / 2 * α : ℝ) * I + j' * (α * I) by
      push_cast; ring, Complex.exp_add]
  ring

/-- **Generating function.** For `k ≥ 2`, with `C_j = (k - 1 + j).choose j`, the number
`√(C_{j'} / C_j) D_{j'j}(b_t)` is the Taylor coefficient of order `j'` at `0` of
`(cosh(t/2) z + sinh(t/2)) ^ j (sinh(t/2) z + cosh(t/2)) ^ (-(k + j))`. -/
theorem discreteMatrixElement_boost_coeff (k j' j : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    (√(((k - 1 + j').choose j' : ℝ) / (k - 1 + j).choose j) : ℂ) *
        discreteMatrixElement k j' j (boost t) =
      iteratedDeriv j' (fun z : ℂ ↦ ((Real.cosh (t / 2) : ℂ) * z + Real.sinh (t / 2)) ^ j *
          ((Real.sinh (t / 2) : ℂ) * z + Real.cosh (t / 2)) ^ (-((k + j : ℕ) : ℤ))) 0 /
        j'.factorial := by
  have hC (i : ℕ) : ((k - 1 + i).choose i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [discreteMatrixElement_eq_iteratedDeriv k j' j hk, funext (discreteAction_boost_pow k j t)]
  rw [← mul_assoc, ← ofReal_mul, ← Real.sqrt_mul (by positivity)]
  simp [div_mul_div_cancel₀ (hC j), hC]

/-- **Matrix elements of a boost.** For `k ≥ 2`, with `C_j = (k - 1 + j).choose j`,
`D_{j'j}(b_t) = √(C_j / C_{j'}) 𝔓^{-k/2}_{k/2+j', k/2+j}(cosh t)`. -/
theorem discreteMatrixElement_boost (k j' j : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    discreteMatrixElement k j' j (boost t) =
      (√(((k - 1 + j).choose j : ℝ) / (k - 1 + j').choose j') : ℂ) *
        boostMatrixElement (-(k : ℂ) / 2) (k / 2 + j') (k / 2 + j) t := by
  have h := boostMatrixElement_eq_iteratedDeriv k j' j t
  rw [Int.cast_natCast, Int.cast_natCast, ← Nat.cast_add] at h
  rw [discreteMatrixElement_eq_iteratedDeriv k j' j hk, h, funext (discreteAction_boost_pow k j t)]

/-- **Discrete-series matrix elements in Euler angles.** For `k ≥ 2`, with `m' = k/2 + j'`,
`m = k/2 + j` and `C_j = (k - 1 + j).choose j`,
`D_{j'j}(g(α, t, γ)) = e^{i(m'α + mγ)} √(C_j / C_{j'}) 𝔓^{-k/2}_{m'm}(cosh t)`. -/
theorem discreteMatrixElement_euler (k j' j : ℕ) (hk : 2 ≤ k) (α t γ : ℝ) :
    discreteMatrixElement k j' j (euler α t γ) =
      Complex.exp ((((k / 2 + j' : ℝ) * α + (k / 2 + j : ℝ) * γ : ℝ) : ℂ) * I) *
        (√(((k - 1 + j).choose j : ℝ) / (k - 1 + j').choose j') : ℂ) *
        boostMatrixElement (-(k : ℂ) / 2) (k / 2 + j') (k / 2 + j) t := by
  rw [euler_def, discreteMatrixElement_mul_rotation, discreteMatrixElement_rotation_mul,
    discreteMatrixElement_boost k j' j hk, ofReal_add, add_mul _ _ I, Complex.exp_add]
  ring

/-- **Unitarity.** For `k ≥ 2` every column of matrix elements has norm one:
`Σ_{j'} |D_{j'j}(g)|² = 1`. -/
theorem hasSum_norm_sq_discreteMatrixElement (k j : ℕ) (hk : 2 ≤ k) (g : SU11) :
    HasSum (fun j' : ℕ ↦ ‖discreteMatrixElement k j' j g‖ ^ 2) 1 := by
  have hs := hasSum_discreteMatrixElement_mul k j j g⁻¹ g
  rw [inv_mul_cancel, discreteMatrixElement_one k j j hk, ite_eq_left rfl] at hs
  rw [← Complex.hasSum_ofReal]
  simpa [Complex.conj_mul'] using hs

end TauCeti.SU11
