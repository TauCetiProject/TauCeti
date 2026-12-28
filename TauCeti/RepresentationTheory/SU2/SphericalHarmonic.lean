/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.NorthPoleOrbit
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Jacobi

/-!
# Spherical harmonics as matrix elements of SU(2)

The rotation group acts transitively on the unit sphere `S² ⊂ ℝ³`, and the stabilizer of the
north pole `e₃` is the maximal torus, so `S²` is the orbit of `e₃` under SU(2) acting through the
double cover `TauCeti.SU2.toSO3`. Along this orbit the central column `D^l_{m0}` of the matrix
`D^l` of integral spin `l` is, up to conjugation and normalization, the family of spherical
harmonics of degree `l` (Edmonds (4.1.25)), and the group law of the `D^l` becomes the rotation
law of the spherical harmonics.

The spherical harmonic `Y_l^m` of DLMF 14.30.1, which equals Edmonds's `Y_{lm}` (2.5.29), is
written here as a polynomial function on `ℝ³` (`TauCeti.sphericalHarmonic`), indexed by
`i = l + m`:
`Y_l^m(x) = N_{l,|m|} w^{|m|} P_l^{(|m|)}(x₃)` with `N_{l,n} = √((2l+1)/(4π) (l-n)!/(l+n)!)`,
`w = -(x₁ + i x₂)` for `m ≥ 0` (the Condon–Shortley phase) and `w = x₁ - i x₂` for `m < 0`. At the
point `TauCeti.spherePoint θ ϕ` of polar angle `θ` and azimuth `ϕ` it is
`(-1)^m √((2l+1)/(4π)) e^{imϕ} d^l_{m0}(θ)`, for all real `θ` and `ϕ`. For `0 ≤ θ ≤ π` this is
DLMF's `Y_l^m(θ, ϕ)`: there `(-1)^n sin^n θ P_l^{(n)}(cos θ)` is the Ferrers function
`P_l^n(cos θ)` of DLMF 14.6.1, and DLMF 14.9.3 converts the negative orders.

The orbit point `TauCeti.SU2.orbitPoint g = R(g) e₃` and its description in Euler angles are in
`TauCeti.RepresentationTheory.SU2.NorthPoleOrbit`.

## Main definitions

* `TauCeti.sphericalHarmonic l i`: DLMF's `Y_l^m`, `m = i - l`, as a polynomial on `ℝ³`.

## Main results

* `TauCeti.sphericalHarmonic_spherePoint`: `Y_l^m` in polar coordinates through `d^l_{m0}`.
* `TauCeti.SU2.matrixElement_euler_column`, `TauCeti.SU2.matrixElement_euler_row`: Edmonds's
  (4.1.25), `D^l_{m0}(αβγ) = (-1)^m √(4π/(2l+1)) Y_l^m(β, α)` and
  `D^l_{0m}(αβγ) = √(4π/(2l+1)) Y_l^m(β, γ)`.
* `TauCeti.SU2.sphericalHarmonic_orbitPoint`: `Y_l^m(R(g) e₃) = √((2l+1)/(4π)) conj D^l_{m0}(g)`.
* `TauCeti.SU2.sphericalHarmonic_rotation`: the rotation law
  `Y_l^m(R(g)⁻¹ x) = Σ_{m'} D^l_{m'm}(g) Y_l^{m'}(x)` for unit vectors `x`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (2.5.29), p. 24, and (4.1.25), p. 59.
* NIST *Digital Library of Mathematical Functions*, 14.6.1, 14.9.3 and 14.30.1,
  <https://dlmf.nist.gov/14>.
-/

public section

open Complex Matrix Polynomial
open scoped Nat Real ComplexConjugate

namespace TauCeti

/-! ### Spherical harmonics -/

/-- **The spherical harmonic** `Y_l^m` of DLMF 14.30.1 (Edmonds's `Y_{lm}`, (2.5.29)), with
`m = i - l`, as a polynomial function of the coordinates `x₁, x₂, x₃` (`x 0`, `x 1`, `x 2`) of
`ℝ³`: for `m = n ≥ 0` it is
`√((2l+1)/(4π) (l-n)!/(l+n)!) (-(x₁ + i x₂))^n P_l^{(n)}(x₃)`, and for `m = -n < 0` it is
`√((2l+1)/(4π) (l-n)!/(l+n)!) (x₁ - i x₂)^n P_l^{(n)}(x₃)`, where `P_l = Polynomial.jacobi 0 0 l`
is the Legendre polynomial. The sign `(-1)^m` for `m ≥ 0` is the Condon–Shortley phase. It is `0`
for `i > 2l`. -/
noncomputable def sphericalHarmonic (l i : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  if l ≤ i then
    (Real.sqrt ((2 * l + 1) / (4 * π) * ((2 * l - i)! / i !)) : ℂ) * (-(x 0 + I * x 1)) ^ (i - l) *
      (((derivative^[i - l] (jacobi (0 : ℝ) 0 l)).eval (x 2) : ℝ) : ℂ)
  else
    (Real.sqrt ((2 * l + 1) / (4 * π) * (i ! / (2 * l - i)!)) : ℂ) * (x 0 - I * x 1) ^ (l - i) *
      (((derivative^[l - i] (jacobi (0 : ℝ) 0 l)).eval (x 2) : ℝ) : ℂ)

/-- For `m = i - l ≥ 0`, `Y_l^m(x) = N_{l,m} (-(x₁ + i x₂))^m P_l^{(m)}(x₃)`. -/
theorem sphericalHarmonic_of_le {l i : ℕ} (h : l ≤ i) (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalHarmonic l i x =
      (Real.sqrt ((2 * l + 1) / (4 * π) * ((2 * l - i)! / i !)) : ℂ) *
        (-(x 0 + I * x 1)) ^ (i - l) *
          (((derivative^[i - l] (jacobi (0 : ℝ) 0 l)).eval (x 2) : ℝ) : ℂ) :=
  ite_eq_left h

/-- For `m = i - l < 0`, `Y_l^m(x) = N_{l,-m} (x₁ - i x₂)^{-m} P_l^{(-m)}(x₃)`. -/
theorem sphericalHarmonic_of_lt {l i : ℕ} (h : i < l) (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalHarmonic l i x =
      (Real.sqrt ((2 * l + 1) / (4 * π) * (i ! / (2 * l - i)!)) : ℂ) * (x 0 - I * x 1) ^ (l - i) *
        (((derivative^[l - i] (jacobi (0 : ℝ) 0 l)).eval (x 2) : ℝ) : ℂ) :=
  ite_eq_right (Nat.not_le.mpr h)

/-- `sphericalHarmonic l i` vanishes for `i > 2l`, where `|m| = i - l` exceeds `l`. -/
theorem sphericalHarmonic_eq_zero_of_two_mul_lt {l i : ℕ} (h : 2 * l < i)
    (x : EuclideanSpace ℝ (Fin 3)) : sphericalHarmonic l i x = 0 := by
  rw [sphericalHarmonic_of_le (by omega),
    iterate_derivative_eq_zero ((natDegree_jacobi_le _ _ _).trans_lt (by omega)), eval_zero,
    ofReal_zero, mul_zero]

/-- **Spherical harmonics in polar coordinates**: at the point of polar angle `θ` and azimuth `ϕ`,
`Y_l^m = (-1)^m √((2l+1)/(4π)) e^{imϕ} d^l_{m0}(θ)` with `m = i - l`, for all real `θ`, `ϕ`
and every `i` (both sides vanish for `i > 2l`). -/
theorem sphericalHarmonic_spherePoint (l i : ℕ) (θ ϕ : ℝ) :
    sphericalHarmonic l i (spherePoint θ ϕ) =
      (-1) ^ (i + l) * Real.sqrt ((2 * l + 1) / (4 * π)) * exp (I * ((i - l) * ϕ)) *
        SU2.wignerSmallD (2 * l) i l θ := by
  have hc : 0 ≤ (2 * l + 1) / (4 * π) := by positivity
  rw [show (-1 : ℂ) ^ (i + l) * Real.sqrt ((2 * l + 1) / (4 * π)) * exp (I * ((i - l) * ϕ)) *
      SU2.wignerSmallD (2 * l) i l θ = Real.sqrt ((2 * l + 1) / (4 * π)) *
        exp (I * ((i - l) * ϕ)) * (((-1) ^ (i + l) * SU2.wignerSmallD (2 * l) i l θ : ℝ) : ℂ) by
    push_cast; ring]
  rcases le_or_gt l i with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have hd : (-1) ^ (l + n + l) * SU2.wignerSmallD (2 * l) (l + n) l θ =
        (-1) ^ n * (Real.sqrt ((l - n)! / (l + n)!) * Real.sin θ ^ n *
          (derivative^[n] (jacobi (0 : ℝ) 0 l)).eval (Real.cos θ)) := by
      rw [SU2.wignerSmallD_eq_ferrers, add_right_comm, ← two_mul, pow_add, pow_mul]
      norm_num
    have he : exp (I * (((l + n : ℕ) - l) * ϕ)) = exp (I * ϕ) ^ n := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [sphericalHarmonic_of_le h, show l + n - l = n by omega,
      show 2 * l - (l + n) = l - n by omega, spherePoint_zero_add_I_mul_one, hd, he,
      Real.sqrt_mul hc, spherePoint_apply_two]
    push_cast
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hd : (-1) ^ (i + (i + n + 1)) * SU2.wignerSmallD (2 * (i + n + 1)) i (i + n + 1) θ =
        Real.sqrt (i ! / (i + n + 1 + (n + 1))!) * Real.sin θ ^ (n + 1) *
          (derivative^[n + 1] (jacobi (0 : ℝ) 0 (i + n + 1))).eval (Real.cos θ) := by
      rw [SU2.wignerSmallD_reflect _ _ _ (by omega) (by omega), ← mul_assoc, ← mul_pow,
        show 2 * (i + n + 1) - i = i + n + 1 + (n + 1) by omega,
        show 2 * (i + n + 1) - (i + n + 1) = i + n + 1 by omega, SU2.wignerSmallD_eq_ferrers,
        show i + n + 1 - (n + 1) = i by omega]
      norm_num
    have he : exp (I * ((i - (i + n + 1 : ℕ)) * ϕ)) = exp (-(I * ϕ)) ^ (n + 1) := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [sphericalHarmonic_of_lt h, show i + n + 1 - i = n + 1 by omega,
      show 2 * (i + n + 1) - i = i + n + 1 + (n + 1) by omega, spherePoint_zero_sub_I_mul_one, hd,
      he, Real.sqrt_mul hc, spherePoint_apply_two]
    push_cast
    ring

namespace SU2

/-! ### Columns and rows of `D^l` -/

/-- The normalizations `√(4π/(2l+1))` and `√((2l+1)/(4π))` are inverse to each other. -/
private theorem sqrt_four_pi_div_mul_sqrt (l : ℕ) :
    (Real.sqrt (4 * π / (2 * l + 1)) : ℂ) * Real.sqrt ((2 * l + 1) / (4 * π)) = 1 := by
  rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm (4 * π),
    div_self (by positivity), Real.sqrt_one, ofReal_one]

/-- The polar form `TauCeti.sphericalHarmonic_spherePoint`, solved for `e^{imϕ} d^l_{m0}(θ)`. -/
private theorem neg_one_pow_mul_sqrt_mul_sphericalHarmonic_spherePoint (l i : ℕ) (θ ϕ : ℝ) :
    (-1) ^ (i + l) * Real.sqrt (4 * π / (2 * l + 1)) * sphericalHarmonic l i (spherePoint θ ϕ) =
      exp (I * ((i - l) * ϕ)) * wignerSmallD (2 * l) i l θ := by
  have hs : ((-1 : ℂ) ^ (i + l)) * (-1) ^ (i + l) = 1 := by rw [← mul_pow]; norm_num
  rw [sphericalHarmonic_spherePoint]
  linear_combination (exp (I * ((i - l) * ϕ)) * wignerSmallD (2 * l) i l θ) *
    ((-1) ^ (i + l) * (-1) ^ (i + l) * sqrt_four_pi_div_mul_sqrt l + hs)

/-- **A column of `D^l` is a spherical harmonic** (Edmonds (4.1.25)):
`D^l_{m0}(αβγ) = (-1)^m √(4π/(2l+1)) Y_l^m(β, α)`, with `m = i - l`. -/
theorem matrixElement_euler_column (l : ℕ) (i : Fin (2 * l + 1)) (α β γ : ℝ) :
    matrixElement (2 * l) i ⟨l, by omega⟩ (euler α β γ) =
      (-1) ^ (i + l : ℕ) * Real.sqrt (4 * π / (2 * l + 1)) *
        sphericalHarmonic l i (spherePoint β α) := by
  rw [neg_one_pow_mul_sqrt_mul_sphericalHarmonic_spherePoint, matrixElement_euler,
    magneticWeight_two_mul, magneticWeight_two_mul]
  simp

/-- **A row of `D^l` is a spherical harmonic** (Edmonds (4.1.25)):
`D^l_{0m}(αβγ) = √(4π/(2l+1)) Y_l^m(β, γ)`, with `m = i - l`. -/
theorem matrixElement_euler_row (l : ℕ) (i : Fin (2 * l + 1)) (α β γ : ℝ) :
    matrixElement (2 * l) ⟨l, by omega⟩ i (euler α β γ) =
      Real.sqrt (4 * π / (2 * l + 1)) * sphericalHarmonic l i (spherePoint β γ) := by
  have h := neg_one_pow_mul_sqrt_mul_sphericalHarmonic_spherePoint l i β γ
  have hs : ((-1 : ℂ) ^ (i + l : ℕ)) * (-1) ^ (i + l : ℕ) = 1 := by rw [← mul_pow]; norm_num
  rw [matrixElement_euler, magneticWeight_two_mul, magneticWeight_two_mul, wignerSmallD_swap,
    add_comm l (i : ℕ)]
  simp only [ofReal_sub, ofReal_natCast, sub_self, ofReal_zero, zero_mul, mul_zero, exp_zero,
    one_mul]
  push_cast
  linear_combination -(-1) ^ (i + l : ℕ) * h +
    Real.sqrt (4 * π / (2 * l + 1)) * sphericalHarmonic l i (spherePoint β γ) * hs

/-- `e^{imπ} = (-1)^m` for the magnetic quantum number `m = i - l`. -/
private theorem exp_I_mul_sub_mul_pi (l i : ℕ) : exp (I * ((i - l) * π)) = (-1) ^ (i + l) := by
  rw [show I * ((i - l) * π) = ((i + l : ℕ) : ℂ) * (π * I) - (l : ℕ) * (2 * π * I) by
      push_cast; ring,
    exp_sub, exp_natCast_mul, exp_pi_mul_I, exp_nat_mul_two_pi_mul_I, div_one]

/-- **Spherical harmonics on the orbit of the north pole**:
`Y_l^m(R(g) e₃) = √((2l+1)/(4π)) conj D^l_{m0}(g)`, with `m = i - l`. -/
theorem sphericalHarmonic_orbitPoint (l : ℕ) (i : Fin (2 * l + 1)) (g : SU2) :
    sphericalHarmonic l i (orbitPoint g) =
      Real.sqrt ((2 * l + 1) / (4 * π)) * conj (matrixElement (2 * l) i ⟨l, by omega⟩ g) := by
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  have hs : ((-1 : ℂ) ^ (i + l : ℕ)) * (-1) ^ (i + l : ℕ) = 1 := by rw [← mul_pow]; norm_num
  have hc : conj (exp (I * ((i - l) * α))) = exp (I * ((i - l) * (-α : ℝ))) := by
    rw [← exp_conj]
    simp
  have he : exp (I * ((i - l) * (π - α : ℝ))) =
      (-1) ^ (i + l : ℕ) * exp (I * ((i - l) * (-α : ℝ))) := by
    rw [← exp_I_mul_sub_mul_pi, ← exp_add]
    congr 1
    push_cast
    ring
  rw [orbitPoint_euler, sphericalHarmonic_spherePoint, he, matrixElement_euler,
    magneticWeight_two_mul, magneticWeight_two_mul]
  simp only [ofReal_sub, ofReal_natCast, map_mul, hc, conj_ofReal, sub_self, ofReal_zero, zero_mul,
    mul_zero, exp_zero, mul_one]
  linear_combination (Real.sqrt ((2 * l + 1) / (4 * π)) * exp (I * ((i - l) * (-α : ℝ))) *
    wignerSmallD (2 * l) i l β) * hs

/-- **The rotation law of the spherical harmonics**: for a unit vector `x` of `ℝ³`,
`Y_l^m(R(g)⁻¹ x) = Σ_{m'} D^l_{m'm}(g) Y_l^{m'}(x)`. The hypothesis `‖x‖ = 1` is needed for
`l ≥ 2`, where the family `sphericalHarmonic l` is not homogeneous (for instance the zonal
`sphericalHarmonic l l`). -/
theorem sphericalHarmonic_rotation (l : ℕ) (i : Fin (2 * l + 1)) (g : SU2)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    sphericalHarmonic l i
        (WithLp.toLp 2 ((toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp x)) =
      ∑ j : Fin (2 * l + 1), matrixElement (2 * l) j i g * sphericalHarmonic l j x := by
  obtain ⟨h, rfl⟩ : x ∈ Set.range orbitPoint := by
    rw [range_orbitPoint, mem_sphere_zero_iff_norm]
    exact hx
  rw [← orbitPoint_mul, sphericalHarmonic_orbitPoint, matrixElement_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sphericalHarmonic_orbitPoint, map_mul, matrixElement_inv, conj_conj]
  ring

end SU2

end TauCeti
