/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Series
public import TauCeti.RepresentationTheory.SU2.SphericalHarmonic.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.RepresentationTheory.SU2.Euler.Haar


/-!
# Products and triple integrals of spherical harmonics

The product of two spherical harmonics is a combination of conjugate spherical harmonics, and the
integral of three spherical harmonics over the sphere (**Gaunt's integral**) is the product of a
degree-dependent normalization factor and two 3-j symbols. Both are the case of a zero index in
the corresponding formula for the matrix elements of `SU(2)`: the product of two matrix elements,
in terms of 3-j symbols, and the integral of three matrix elements,
`TauCeti.SU2.integral_matrixElement_mul_mul`.

The spherical harmonic `Y_l^m` is `TauCeti.SU2.sphericalHarmonic l i` with `m = i - l`, and
`(l₁ l₂ l₃; m₁ m₂ m₃)` is `threeJ (2 * l₁) (2 * l₂) (2 * l₃) i₁ i₂ i₃` with the same shift of the
indices.

## Main results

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

The theorem names `sphericalHarmonic_mul_sphericalHarmonic` and
`integral_sphericalHarmonic_mul_mul` come from B. Braams’s `lean-DLMF`
(`DLMF/WignerSymbols/ThreeJLegendre.lean`, commit `a598bd8b`). The proofs here are independent
and use matrix elements of `SU(2)`.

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
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp (disch := positivity) only [mul_pow, Real.sq_sqrt]
    ring
  have hq' := congrArg (fun r : ℝ ↦ (r : ℂ)) hq
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  push_cast at hq' ⊢
  linear_combination (threeJ (2 * l₁) (2 * l₂) (2 * l) i₁ i₂ i *
    threeJ (2 * l₁) (2 * l₂) (2 * l) l₁ l₂ l * matrixElement (2 * l) i ⟨l, by omega⟩ g) * hq'

/-- In spherical coordinates, the product of three spherical harmonics is a function of `θ` times a
function of `φ`. -/
private theorem exists_sphericalHarmonic_mul_mul_eq (l₁ l₂ l₃ i₁ i₂ i₃ : ℕ) :
    ∃ u e : ℝ → ℂ, ∀ θ φ,
      sphericalHarmonic l₁ i₁ (spherePoint θ φ) * sphericalHarmonic l₂ i₂ (spherePoint θ φ) *
        sphericalHarmonic l₃ i₃ (spherePoint θ φ) = u θ * e φ := by
  let n : ℤ := (i₁ - l₁) + (i₂ - l₂) + (i₃ - l₃)
  let c (l i : ℕ) (θ : ℝ) : ℂ := (-1) ^ (i + l) * √((2 * l + 1) / (4 * π)) *
    wignerSmallD (2 * l) i l θ
  refine ⟨fun θ ↦ c l₁ i₁ θ * c l₂ i₂ θ * c l₃ i₃ θ, fun φ ↦ Complex.exp (Complex.I * (n * φ)),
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
  obtain ⟨u, e, hF⟩ := exists_sphericalHarmonic_mul_mul_eq l₁ l₂ l₃ i₁ i₂ i₃
  -- compare with the Haar integral of three matrix elements of the central row
  let K : ℝ := √(4 * π / (2 * l₁ + 1)) * √(4 * π / (2 * l₂ + 1)) * √(4 * π / (2 * l₃ + 1))
  have hK : √((2 * l₁ + 1) * (2 * l₂ + 1) * (2 * l₃ + 1) / (4 * π)) * ((4 * π)⁻¹ * K) = 1 := by
    unfold K
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp (disch := positivity) only [mul_pow, Real.sq_sqrt, one_pow]
    field_simp
  let D (l i : ℕ) (hi : i ≤ 2 * l) := matrixElement (2 * l) ⟨l, by omega⟩ ⟨i, by omega⟩
  have h₁ := integral_haarProb_of_euler_eq_mul (u := fun θ ↦ K * u θ) (e := e)
    (f := fun g ↦ D l₁ i₁ hr.1 g * D l₂ i₂ hr.2.1 g * D l₃ i₃ hr.2.2 g)
    fun α β γ ↦ by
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
