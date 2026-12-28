/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.SO3
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Jacobi
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares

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

## Main definitions

* `TauCeti.spherePoint θ ϕ`: the point `(sin θ cos ϕ, sin θ sin ϕ, cos θ)` of `S²`.
* `TauCeti.SU2.orbitPoint g`: the image `R(g) e₃` of the north pole.
* `TauCeti.sphericalHarmonic l i`: DLMF's `Y_l^m`, `m = i - l`, as a polynomial on `ℝ³`.

## Main results

* `TauCeti.SU2.orbitPoint_euler`: `R(euler α β γ) e₃ = spherePoint β (π - α)`.
* `TauCeti.SU2.range_orbitPoint`: the orbit of the north pole is the unit sphere.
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

/-! ### Points of the sphere -/

/-- The point `(sin θ cos ϕ, sin θ sin ϕ, cos θ)` of the unit sphere of `ℝ³`, with polar angle `θ`
and azimuth `ϕ`. -/
noncomputable def spherePoint (θ ϕ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos ϕ, Real.sin θ * Real.sin ϕ, Real.cos θ]

/-- The first coordinate of `spherePoint θ ϕ` is `sin θ cos ϕ`. -/
@[simp]
theorem spherePoint_apply_zero (θ ϕ : ℝ) : spherePoint θ ϕ 0 = Real.sin θ * Real.cos ϕ := (rfl)

/-- The second coordinate of `spherePoint θ ϕ` is `sin θ sin ϕ`. -/
@[simp]
theorem spherePoint_apply_one (θ ϕ : ℝ) : spherePoint θ ϕ 1 = Real.sin θ * Real.sin ϕ := (rfl)

/-- The third coordinate of `spherePoint θ ϕ` is `cos θ`. -/
@[simp]
theorem spherePoint_apply_two (θ ϕ : ℝ) : spherePoint θ ϕ 2 = Real.cos θ := (rfl)

/-- `spherePoint θ ϕ` lies on the unit sphere. -/
@[simp]
theorem norm_spherePoint (θ ϕ : ℝ) : ‖spherePoint θ ϕ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [spherePoint_apply_zero, spherePoint_apply_one, spherePoint_apply_two,
    Real.norm_eq_abs, sq_abs]
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq ϕ + Real.sin_sq_add_cos_sq θ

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
theorem sphericalHarmonic_of_two_mul_lt {l i : ℕ} (h : 2 * l < i) (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalHarmonic l i x = 0 := by
  rw [sphericalHarmonic_of_le (by omega),
    iterate_derivative_eq_zero ((natDegree_jacobi_le _ _ _).trans_lt (by omega)), eval_zero,
    ofReal_zero, mul_zero]

/-- On the unit sphere, `x₁ + i x₂ = sin θ e^{iϕ}` at polar angle `θ` and azimuth `ϕ`. -/
private theorem spherePoint_zero_add_I_mul_one (θ ϕ : ℝ) :
    (spherePoint θ ϕ 0 : ℂ) + I * spherePoint θ ϕ 1 = Real.sin θ * exp (I * ϕ) := by
  rw [mul_comm I (ϕ : ℂ), exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [spherePoint_apply_zero, spherePoint_apply_one, ofReal_mul]
  ring

/-- On the unit sphere, `x₁ - i x₂ = sin θ e^{-iϕ}` at polar angle `θ` and azimuth `ϕ`. -/
private theorem spherePoint_zero_sub_I_mul_one (θ ϕ : ℝ) :
    (spherePoint θ ϕ 0 : ℂ) - I * spherePoint θ ϕ 1 = Real.sin θ * exp (-(I * ϕ)) := by
  rw [← mul_neg, ← ofReal_neg, mul_comm I ((-ϕ : ℝ) : ℂ), exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  simp only [spherePoint_apply_zero, spherePoint_apply_one, ofReal_mul, ofReal_neg]
  ring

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

/-! ### The orbit of the north pole -/

namespace SU2

/-- The image `R(g) e₃` of the north pole `e₃ = (0, 0, 1)` under the rotation `R(g) = toSO3 g`. -/
noncomputable def orbitPoint (g : SU2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1)

/-- The coordinates of `orbitPoint g` are the third column of the rotation `toSO3 g`. -/
theorem ofLp_orbitPoint (g : SU2) :
    WithLp.ofLp (orbitPoint g) = (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 := (rfl)

/-- The identity fixes the north pole. -/
@[simp]
theorem orbitPoint_one : orbitPoint 1 = EuclideanSpace.single 2 1 := by
  rw [orbitPoint, map_one, OneMemClass.coe_one, one_mulVec, PiLp.toLp_single]

/-- `orbitPoint` is equivariant: `R(gh) e₃ = R(g) (R(h) e₃)`. -/
theorem orbitPoint_mul (g h : SU2) :
    orbitPoint (g * h) =
      WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp (orbitPoint h)) := by
  rw [orbitPoint, ofLp_orbitPoint, map_mul, Submonoid.coe_mul, ← mulVec_mulVec]

/-- Two elements of SU(2) move the north pole to the same point exactly when they differ by an
element of the maximal torus on the right: the orbit of the north pole is `SU(2)/T`. -/
theorem orbitPoint_eq_orbitPoint_iff {g h : SU2} :
    orbitPoint g = orbitPoint h ↔ g⁻¹ * h ∈ torus := by
  have hT : (toSO3 (g⁻¹ * h) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 = Pi.single 2 1 ↔
      orbitPoint (g⁻¹ * h) = orbitPoint 1 := by
    rw [orbitPoint, orbitPoint, map_one, OneMemClass.coe_one, one_mulVec]
    exact (WithLp.toLp_injective 2).eq_iff.symm
  rw [← toSO3_mulVec_single_two_eq_self_iff, hT]
  constructor
  · intro e
    rw [orbitPoint_mul, ← e, ← orbitPoint_mul, inv_mul_cancel]
  · intro e
    rw [← mul_inv_cancel_left g h, orbitPoint_mul, e, ← orbitPoint_mul, mul_one]

/-- The torus stabilizes the north pole: `R(gk) e₃ = R(g) e₃` for `k ∈ T`. -/
theorem orbitPoint_mul_of_mem_torus (g : SU2) {k : SU2} (hk : k ∈ torus) :
    orbitPoint (g * k) = orbitPoint g :=
  (orbitPoint_eq_orbitPoint_iff.mpr (by rwa [inv_mul_cancel_left])).symm

/-- **The orbit of the north pole in Euler angles**: `R(euler α β γ) e₃` has polar angle `β` and
azimuth `π - α`. -/
theorem orbitPoint_euler (α β γ : ℝ) : orbitPoint (euler α β γ) = spherePoint β (π - α) := by
  rw [orbitPoint, toSO3_euler_mulVec_single_two, spherePoint, Real.cos_pi_sub, Real.sin_pi_sub]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The north pole moves on the unit sphere. -/
@[simp]
theorem norm_orbitPoint (g : SU2) : ‖orbitPoint g‖ = 1 := by
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  rw [orbitPoint_euler, norm_spherePoint]

/-- **The orbit of the north pole is the unit sphere.** -/
theorem range_orbitPoint : Set.range orbitPoint = Metric.sphere 0 1 := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun g ↦ by simp) fun x hx ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hx
  have hdot : (Pi.single 2 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single 2 1 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
    rw [show WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial], hx]
    simp
  obtain ⟨A, hA, hAx⟩ := Matrix.exists_mem_specialOrthogonalGroup_mulVec_eq (by simp) hdot
  obtain ⟨g, hg⟩ := toSO3_surjective ⟨A, hA⟩
  exact ⟨g, by rw [orbitPoint, hg]; exact congrArg (WithLp.toLp 2) hAx⟩

/-! ### Columns and rows of `D^l` -/

/-- The normalizations `√(4π/(2l+1))` and `√((2l+1)/(4π))` are inverse to each other. -/
private theorem sqrt_four_pi_div_mul_sqrt (l : ℕ) :
    (Real.sqrt (4 * π / (2 * l + 1)) : ℂ) * Real.sqrt ((2 * l + 1) / (4 * π)) = 1 := by
  rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm (4 * π),
    div_self (by positivity), Real.sqrt_one, ofReal_one]

/-- The magnetic quantum number of spin `l` and index `i` is `i - l`. -/
private theorem magneticWeight_two_mul (l i : ℕ) : (magneticWeight (2 * l) i : ℂ) = i - l := by
  rw [magneticWeight_def]
  push_cast
  ring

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
  simp only [sub_self, zero_mul, mul_zero, exp_zero, one_mul]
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
  rw [orbitPoint_euler, sphericalHarmonic_spherePoint, matrixElement_euler, magneticWeight_two_mul,
    magneticWeight_two_mul, he]
  simp only [map_mul, hc, conj_ofReal, sub_self, zero_mul, mul_zero, exp_zero, mul_one]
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
