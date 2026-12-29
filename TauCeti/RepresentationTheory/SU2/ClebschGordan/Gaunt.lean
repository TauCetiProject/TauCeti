/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Series
public import TauCeti.RepresentationTheory.SU2.SphericalHarmonic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.RepresentationTheory.SU2.Euler.Haar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Products and triple integrals of spherical harmonics

The product of two spherical harmonics is a combination of conjugate spherical harmonics, and the
integral of three spherical harmonics over the sphere (**Gaunt's integral**) is a product of two
3-j symbols. Both are the case of a zero index in the corresponding formula for the matrix
elements of `SU(2)`: the product of two matrix elements, here written with 3-j symbols, and the
integral of three matrix elements, `TauCeti.SU2.integral_matrixElement_mul_mul`.

The spherical harmonic `Y_l^m` is `TauCeti.SU2.sphericalHarmonic l i` with `m = i - l`, and
`(l₁ l₂ l₃; m₁ m₂ m₃)` is `threeJ (2 * l₁) (2 * l₂) (2 * l₃) i₁ i₂ i₃` with the same shift of the
indices.

## Main results

* `TauCeti.SU2.matrixElement_mul_matrixElement_eq_sum_threeJ`: the Clebsch–Gordan series
  `D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} = Σ (2j+1) (j₁ j₂ j; m₁' m₂' m') (j₁ j₂ j; m₁ m₂ m)
  conj D^j_{m'm}` with 3-j symbols.
* `TauCeti.SU2.sphericalHarmonic_mul_sphericalHarmonic`: the product of two spherical harmonics on
  the unit sphere (DLMF 34.3.20).
* `TauCeti.SU2.integral_sphericalHarmonic_mul_mul`: Gaunt's integral in spherical coordinates
  (DLMF 34.3.22).

## Implementation notes

The 3-j form of the Clebsch–Gordan series follows from
`TauCeti.SU2.matrixElement_mul_matrixElement` by reversing the summation indices, which conjugates
the matrix element up to a sign. For Gaunt's integral, the Haar integral of the three matrix
elements `D^{l}_{0m}` in Euler angles `(α, θ, φ)` does not depend on `α` and has period `2π` in
`φ`, so that it is `(4π)⁻¹` times the integral over the sphere.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.3.2), p. 61, and (4.6.3) and (4.6.5), p. 63.
* NIST Digital Library of Mathematical Functions, §34.3, (34.3.20) and (34.3.22),
  <https://dlmf.nist.gov/34.3>.
-/

noncomputable section

public section

open Finset MeasureTheory
open scoped ComplexConjugate Real

namespace TauCeti.SU2

/-- **The Clebsch–Gordan series with 3-j symbols** [Edmonds, (4.3.2)]:
`D^{j₁}_{m₁'m₁} D^{j₂}_{m₂'m₂} = Σ_{j m' m} (2j + 1) (j₁ j₂ j; m₁' m₂' m') (j₁ j₂ j; m₁ m₂ m)
conj D^j_{m'm}`, summed over all `j ≤ j₁ + j₂`; the terms of the inadmissible `j` vanish. -/
theorem matrixElement_mul_matrixElement_eq_sum_threeJ (d₁ d₂ : ℕ) (a₁ b₁ : Fin (d₁ + 1))
    (a₂ b₂ : Fin (d₂ + 1)) (g : SU2) :
    matrixElement d₁ a₁ b₁ g * matrixElement d₂ a₂ b₂ g =
      ∑ d ∈ range (d₁ + d₂ + 1), ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
        ((d + 1) * threeJ d₁ d₂ d a₁ a₂ k * threeJ d₁ d₂ d b₁ b₂ l : ℝ) *
          conj (matrixElement d k l g) := by
  rw [matrixElement_mul_matrixElement]
  refine sum_congr rfl fun d _ ↦ ?_
  -- reverse both indices
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun k _ ↦ ?_)
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (sum_congr rfl fun l _ ↦ ?_)
  have hk : d - (k.rev : ℕ) = k := by rw [Fin.val_rev]; omega
  have hl : d - (l.rev : ℕ) = l := by rw [Fin.val_rev]; omega
  have hs : (-1 : ℝ) ^ ((d₁ + d₂ - d) / 2 + k.rev + d₂) * (-1) ^ ((d₁ + d₂ - d) / 2 + l.rev + d₂) =
      (-1) ^ (k + l : ℕ) := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (k + l : ℕ)),
      Fin.val_rev, Fin.val_rev]
    congr 1
    omega
  have hq : √((d : ℝ) + 1) * √((d : ℝ) + 1) = d + 1 := Real.mul_self_sqrt (by positivity)
  rw [Fin.revPerm_apply, Fin.revPerm_apply, conj_matrixElement, ← mul_assoc,
    clebschGordan_eq_threeJ _ _ _ _ _ k.rev.is_le, clebschGordan_eq_threeJ _ _ _ _ _ l.rev.is_le,
    hk, hl]
  have h (x y σ τ : ℝ) : σ * √((d : ℝ) + 1) * x * (τ * √((d : ℝ) + 1) * y) =
      (d + 1) * x * y * (σ * τ) := by linear_combination (x * y * σ * τ) * hq
  rw [h, hs]
  push_cast
  ring

/-- **The product of two spherical harmonics** on the unit sphere [Edmonds, (4.6.5)]
(DLMF 34.3.20): `Y_{l₁}^{m₁} Y_{l₂}^{m₂}` is the sum over `l ≤ l₁ + l₂` and `|m| ≤ l` of
`√((2l₁+1)(2l₂+1)(2l+1)/(4π)) (l₁ l₂ l; m₁ m₂ m) (l₁ l₂ l; 0 0 0) conj Y_l^m`. Only the terms with
`m = -(m₁ + m₂)` are not zero. -/
theorem sphericalHarmonic_mul_sphericalHarmonic (l₁ l₂ i₁ i₂ : ℕ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) :
    sphericalHarmonic l₁ i₁ x * sphericalHarmonic l₂ i₂ x =
      ∑ l ∈ range (l₁ + l₂ + 1), ∑ i ∈ range (2 * l + 1),
        (√((2 * l₁ + 1) * (2 * l₂ + 1) * (2 * l + 1) / (4 * π)) *
          threeJ (2 * l₁) (2 * l₂) (2 * l) i₁ i₂ i * threeJ (2 * l₁) (2 * l₂) (2 * l) l₁ l₂ l : ℝ) *
            conj (sphericalHarmonic l i x) := by
  by_cases hr : i₁ ≤ 2 * l₁ ∧ i₂ ≤ 2 * l₂
  swap
  · have h₀ (l i : ℕ) : threeJ (2 * l₁) (2 * l₂) (2 * l) i₁ i₂ i = 0 :=
      threeJ_eq_zero_of_notMem_support fun h ↦ hr ⟨h.2.1, h.2.2.1⟩
    rcases not_and_or.1 hr with h | h
    · simp [h₀, sphericalHarmonic_eq_zero_of_two_mul_lt (not_le.1 h)]
    · simp [h₀, sphericalHarmonic_eq_zero_of_two_mul_lt (not_le.1 h)]
  obtain ⟨g, rfl⟩ := exists_orbitPoint_eq hx
  have hY (l : ℕ) (i : Fin (2 * l + 1)) := sphericalHarmonic_orbitPoint l i g
  rw [hY l₁ ⟨i₁, by omega⟩, hY l₂ ⟨i₂, by omega⟩, mul_mul_mul_comm, ← map_mul,
    matrixElement_mul_matrixElement_eq_sum_threeJ, map_sum,
    sum_range_succ_eq_sum_two_mul fun m _ ↦ ?_, show (2 * l₁ + 2 * l₂) / 2 = l₁ + l₂ by omega,
    mul_sum]
  swap
  · -- the terms of half-integral spin vanish
    rw [sum_eq_zero fun k _ ↦ sum_eq_zero fun j _ ↦ ?_, map_zero]
    rw [threeJ_eq_zero_of_notMem_support (i₁ := l₁) fun h ↦ by have := h.2.2.2.2; omega]
    simp
  refine sum_congr rfl fun l _ ↦ ?_
  rw [map_sum, mul_sum, ← Fin.sum_univ_eq_sum_range fun i ↦ _]
  refine sum_congr rfl fun i _ ↦ ?_
  -- the second summation index is the central one
  rw [Fintype.sum_eq_single ⟨l, by omega⟩ fun j hj ↦ ?_, hY]
  swap
  · have hj' : (j : ℕ) ≠ l := fun h ↦ hj (Fin.ext h)
    rw [threeJ_eq_zero_of_notMem_support (i₁ := l₁) (i₂ := l₂) (i₃ := j) fun h ↦ by
      have := h.2.2.2.2; omega]
    simp
  have hq : √((2 * l₁ + 1) / (4 * π)) * √((2 * l₂ + 1) / (4 * π)) * (2 * l + 1) =
      √((2 * l₁ + 1) * (2 * l₂ + 1) * (2 * l + 1) / (4 * π)) * √((2 * l + 1) / (4 * π)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * l + 1), ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    congr 1
    ring
  have hq' := congrArg (fun r : ℝ ↦ (r : ℂ)) hq
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  push_cast at hq' ⊢
  linear_combination (threeJ (2 * l₁) (2 * l₂) (2 * l) i₁ i₂ i *
    threeJ (2 * l₁) (2 * l₂) (2 * l) l₁ l₂ l * matrixElement (2 * l) i ⟨l, by omega⟩ g) * hq'

/-- The integral over `[-2π, 2π)` of a function of period `2π` is twice its integral over one
period. -/
private theorem setIntegral_Ico_of_periodic {e : ℝ → ℂ} (he : Continuous e)
    (hp : Function.Periodic e (2 * π)) :
    ∫ φ in Set.Ico (-(2 * π)) (2 * π), e φ = 2 * ∫ φ in (0 : ℝ)..2 * π, e φ := by
  have h := hp.intervalIntegral_add_eq (-(2 * π)) 0
  rw [neg_add_cancel, zero_add] at h
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (he.intervalIntegrable _ _)
      (he.intervalIntegrable _ _), h]
  exact (two_mul _).symm

/-- The Haar integral of a function on `SU(2)` whose value in Euler angles is a product
`u(β) e(γ)`, with `e` of period `2π`: it is the average of `u(θ) e(φ)` over the sphere in spherical
coordinates. -/
private theorem integral_haarProb_of_euler_eq_mul {f : SU2 → ℂ} (hf : Continuous f) {u e : ℝ → ℂ}
    (he : Continuous e) (hp : Function.Periodic e (2 * π))
    (h : ∀ α β γ, f (euler α β γ) = u β * e γ) :
    ∫ g, f g ∂haarProb SU2 =
      (4 * π)⁻¹ * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, u θ * e φ * Real.sin θ := by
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
  rw [haarProb_eq_map_eulerMeasure, integral_map continuous_euler.aemeasurable
    hf.aestronglyMeasurable]
  simp only [h]
  rw [hE, setIntegral_Ico_of_periodic he hp, hint, setIntegral_const,
    Real.volume_real_Ico_of_le (by positivity), Complex.real_smul]
  push_cast
  field_simp
  ring

/-- In spherical coordinates, the product of three spherical harmonics is a function of `θ` times a
continuous function of `φ` of period `2π`. -/
private theorem exists_sphericalHarmonic_mul_mul_eq (l₁ l₂ l₃ i₁ i₂ i₃ : ℕ) :
    ∃ u e : ℝ → ℂ, Continuous e ∧ Function.Periodic e (2 * π) ∧ ∀ θ φ,
      sphericalHarmonic l₁ i₁ (spherePoint θ φ) * sphericalHarmonic l₂ i₂ (spherePoint θ φ) *
        sphericalHarmonic l₃ i₃ (spherePoint θ φ) = u θ * e φ := by
  let n : ℤ := (i₁ - l₁) + (i₂ - l₂) + (i₃ - l₃)
  let c (l i : ℕ) (θ : ℝ) : ℂ := (-1) ^ (i + l) * √((2 * l + 1) / (4 * π)) *
    wignerSmallD (2 * l) i l θ
  refine ⟨fun θ ↦ c l₁ i₁ θ * c l₂ i₂ θ * c l₃ i₃ θ, fun φ ↦ Complex.exp (Complex.I * (n * φ)),
    by fun_prop, fun φ ↦ Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩,
    fun θ φ ↦ ?_⟩
  have he : Complex.exp (Complex.I * (n * φ)) = Complex.exp (Complex.I * ((i₁ - l₁) * φ)) *
      Complex.exp (Complex.I * ((i₂ - l₂) * φ)) * Complex.exp (Complex.I * ((i₃ - l₃) * φ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    simp only [n]
    congr 1
    push_cast
    ring
  simp only [sphericalHarmonic_spherePoint, he, c]
  ring

/-- **Gaunt's integral** [Edmonds, (4.6.3)] (DLMF 34.3.22): the integral over the unit sphere, in
spherical coordinates, of `Y_{l₁}^{m₁} Y_{l₂}^{m₂} Y_{l₃}^{m₃}` is
`√((2l₁+1)(2l₂+1)(2l₃+1)/(4π)) (l₁ l₂ l₃; 0 0 0) (l₁ l₂ l₃; m₁ m₂ m₃)`. -/
theorem integral_sphericalHarmonic_mul_mul (l₁ l₂ l₃ i₁ i₂ i₃ : ℕ) :
    ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π,
        sphericalHarmonic l₁ i₁ (spherePoint θ φ) * sphericalHarmonic l₂ i₂ (spherePoint θ φ) *
          sphericalHarmonic l₃ i₃ (spherePoint θ φ) * Real.sin θ =
      (√((2 * l₁ + 1) * (2 * l₂ + 1) * (2 * l₃ + 1) / (4 * π)) *
        threeJ (2 * l₁) (2 * l₂) (2 * l₃) l₁ l₂ l₃ *
          threeJ (2 * l₁) (2 * l₂) (2 * l₃) i₁ i₂ i₃ : ℝ) := by
  by_cases hr : i₁ ≤ 2 * l₁ ∧ i₂ ≤ 2 * l₂ ∧ i₃ ≤ 2 * l₃
  swap
  · rw [threeJ_eq_zero_of_notMem_support (i₁ := i₁) fun h ↦ hr ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩]
    simp only [not_and_or, not_le] at hr
    rcases hr with h | h | h <;> simp [sphericalHarmonic_eq_zero_of_two_mul_lt h]
  obtain ⟨u, e, he, hp, hF⟩ := exists_sphericalHarmonic_mul_mul_eq l₁ l₂ l₃ i₁ i₂ i₃
  -- compare with the Haar integral of three matrix elements of the central row
  let K : ℝ := √(4 * π / (2 * l₁ + 1)) * √(4 * π / (2 * l₂ + 1)) * √(4 * π / (2 * l₃ + 1))
  have hK : √((2 * l₁ + 1) * (2 * l₂ + 1) * (2 * l₃ + 1) / (4 * π)) * ((4 * π)⁻¹ * K) = 1 := by
    simp only [K]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), mul_left_comm,
      ← Real.sqrt_mul (by positivity), inv_mul_eq_one₀ (by positivity), eq_comm,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
  let D (l i : ℕ) (hi : i ≤ 2 * l) := matrixElement (2 * l) ⟨l, by omega⟩ ⟨i, by omega⟩
  have hD (l i : ℕ) (hi : i ≤ 2 * l) : Continuous (D l i hi) := continuous_matrixElement _ _ _
  have h₁ := integral_haarProb_of_euler_eq_mul (u := fun θ ↦ K * u θ) (e := e)
    (f := fun g ↦ D l₁ i₁ hr.1 g * D l₂ i₂ hr.2.1 g * D l₃ i₃ hr.2.2 g)
    (((hD _ _ hr.1).mul (hD _ _ hr.2.1)).mul (hD _ _ hr.2.2)) he hp fun α β γ ↦ by
      simp only [D, K, matrixElement_euler_row]
      rw [mul_assoc _ (u β), ← hF]
      push_cast
      ring
  have h := h₁.symm.trans (integral_matrixElement_mul_mul (2 * l₁) (2 * l₂) (2 * l₃)
    ⟨l₁, by omega⟩ ⟨i₁, by omega⟩ ⟨l₂, by omega⟩ ⟨i₂, by omega⟩ ⟨l₃, by omega⟩ ⟨i₃, by omega⟩)
  simp only [mul_assoc (K : ℂ), intervalIntegral.integral_const_mul] at h
  simp_rw [hF]
  rw [mul_assoc, Complex.ofReal_mul, ← h]
  generalize (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, u θ * e φ * Real.sin θ) = J
  have hK' := congrArg (fun r : ℝ ↦ (r : ℂ)) hK
  push_cast at hK' ⊢
  linear_combination -J * hK'

end TauCeti.SU2
