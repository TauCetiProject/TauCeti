/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.SO3
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Jacobi

/-!
# Spherical harmonics as matrix elements of `SU(2)`

For integral spin `l` the central column `m' = 0` of the matrix elements `D^l_{m0}` of `SU(2)` is,
up to normalization, the complex conjugate of the spherical harmonic `Y_l^m` evaluated at the image
of the north pole `e₃` under the rotation `R(g)` of `g`. This file defines the spherical harmonics
as polynomials on `ℝ³` and proves this identity, together with the rotation law
`Y_l^m(R(g)⁻¹ x) = Σ_{m'} D^l_{m'm}(g) Y_l^{m'}(x)` on the unit sphere.

## Main definitions

* `TauCeti.SU2.spherePoint θ φ`: the point of `S²` with polar angle `θ` and azimuth `φ`.
* `TauCeti.SU2.orbitPoint g`: the image `R(g) e₃` of the north pole, with `R = TauCeti.SU2.toSO3`.
* `TauCeti.SU2.sphericalHarmonic l i`: the spherical harmonic `Y_l^m` of DLMF 14.30.1, with
  `m = i - l`, as a polynomial on `ℝ³` (with the Condon–Shortley phase).

## Main results

* `TauCeti.SU2.exists_spherePoint_eq`: spherical coordinates of a unit vector.
* `TauCeti.SU2.orbitPoint_euler`: `R(g(α, β, γ)) e₃ = spherePoint β (π - α)`.
* `TauCeti.SU2.matrixElement_euler_column`, `TauCeti.SU2.matrixElement_euler_row`:
  `D^l_{m0}(αβγ) = (-1)^m √(4π/(2l+1)) Y_l^m(β, α)` and `D^l_{0m}(αβγ) = √(4π/(2l+1)) Y_l^m(β, γ)`.
* `TauCeti.SU2.sphericalHarmonic_orbitPoint`: `Y_l^m(R(g) e₃) = √((2l+1)/(4π)) conj D^l_{m0}(g)`.
* `TauCeti.SU2.sphericalHarmonic_rotation`: the rotation law on the unit sphere.

## Implementation notes

The column formula is `TauCeti.SU2.wignerSmallD_eq_ferrers` for `m ≥ 0` and its reflection
`d^l_{-n,0} = (-1)^n d^l_{n0}` for `m < 0`; the row formula follows by `wignerSmallD_swap`. For the
orbit formula, the Euler angles `(π - α, β, γ)` of a point of `SU(2)` move the north pole to
`spherePoint β α`, and changing `α` to `π - α` conjugates the column up to the sign `(-1)^m`. The
rotation law then follows from the spherical coordinates of `x`, `matrixElement_mul` and
`matrixElement_inv`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (2.5.5)-(2.5.6) p. 21, (2.5.29)-(2.5.30) p. 24, (4.1.25) p. 59.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.3.11, p. 297.
* NIST *Digital Library of Mathematical Functions*, 14.30.1, <https://dlmf.nist.gov/14.30>.
-/

public section

noncomputable section

open Matrix Complex Polynomial
open scoped Real ComplexConjugate

namespace TauCeti.SU2

/-- The point of the unit sphere `S²` with polar angle `θ` and azimuth `φ`. -/
def spherePoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The first coordinate of `spherePoint θ φ` is `sin θ cos φ`. -/
@[simp]
theorem spherePoint_apply_zero (θ φ : ℝ) : spherePoint θ φ 0 = Real.sin θ * Real.cos φ := by
  simp [spherePoint]

/-- The second coordinate of `spherePoint θ φ` is `sin θ sin φ`. -/
@[simp]
theorem spherePoint_apply_one (θ φ : ℝ) : spherePoint θ φ 1 = Real.sin θ * Real.sin φ := by
  simp [spherePoint]

/-- The third coordinate of `spherePoint θ φ` is `cos θ`. -/
@[simp]
theorem spherePoint_apply_two (θ φ : ℝ) : spherePoint θ φ 2 = Real.cos θ := by
  simp [spherePoint]

/-- At `spherePoint θ φ`, `x₁ + i x₂ = sin θ e^{iφ}`. -/
theorem spherePoint_zero_add_I_mul_one (θ φ : ℝ) :
    (spherePoint θ φ 0 : ℂ) + I * spherePoint θ φ 1 = Real.sin θ * exp (φ * I) := by
  rw [spherePoint_apply_zero, spherePoint_apply_one, exp_mul_I]
  push_cast
  ring

/-- At `spherePoint θ φ`, `x₁ - i x₂ = sin θ e^{-iφ}`. -/
theorem spherePoint_zero_sub_I_mul_one (θ φ : ℝ) :
    (spherePoint θ φ 0 : ℂ) - I * spherePoint θ φ 1 = Real.sin θ * exp (-(φ * I)) := by
  rw [spherePoint_apply_zero, spherePoint_apply_one, ← neg_mul, ← ofReal_neg, exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- `spherePoint θ φ` is a unit vector. -/
@[simp]
theorem norm_spherePoint (θ φ : ℝ) : ‖spherePoint θ φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  simp only [spherePoint_apply_zero, spherePoint_apply_one, spherePoint_apply_two,
    Real.norm_eq_abs, sq_abs]
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

/-- **Spherical coordinates.** Every unit vector of `ℝ³` is `spherePoint θ φ` for a polar angle
`θ ∈ [0, π]` and an azimuth `φ`. -/
theorem exists_spherePoint_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    ∃ θ ∈ Set.Icc 0 π, ∃ φ, spherePoint θ φ = x := by
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one] at hx
    simpa only [Real.norm_eq_abs, sq_abs] using hx
  have h2 : x 2 ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  -- the azimuth is the argument of `x₁ + i x₂`, whose modulus is `sin θ`
  obtain ⟨z, hre, him⟩ : ∃ z : ℂ, z.re = x 0 ∧ z.im = x 1 := ⟨⟨x 0, x 1⟩, rfl, rfl⟩
  have hz : ‖z‖ = Real.sin (Real.arccos (x 2)) := by
    rw [Real.sin_arccos, Complex.norm_def, Complex.normSq_apply, hre, him]
    congr 1
    linarith
  refine ⟨Real.arccos (x 2), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, arg z, ?_⟩
  ext j
  fin_cases j
  · simp [← hz, hre]
  · simp [← hz, him]
  · simp [Real.cos_arccos h2.1 h2.2]

/-- The image `R(g) e₃` of the north pole under the rotation `toSO3 g`. -/
def orbitPoint (g : SU2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1)

/-- Unfold `orbitPoint g` to the image of `e₃` under the matrix of `toSO3 g`. -/
theorem orbitPoint_def (g : SU2) :
    orbitPoint g = WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1) :=
  (rfl)

/-- The orbit of the north pole is equivariant: `R(gh) e₃ = R(g) (R(h) e₃)`. -/
theorem orbitPoint_mul (g h : SU2) :
    orbitPoint (g * h) =
      WithLp.toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (orbitPoint h).ofLp) := by
  rw [orbitPoint_def, orbitPoint_def, map_mul, Submonoid.coe_mul, ← mulVec_mulVec]

/-- The identity fixes the north pole. -/
@[simp] theorem orbitPoint_one : orbitPoint 1 = WithLp.toLp 2 (Pi.single 2 1) := by
  rw [orbitPoint_def, map_one, Submonoid.coe_one, one_mulVec]

/-- Right multiplication by the diagonal torus preserves the image of the north pole. -/
@[simp] theorem orbitPoint_mul_torusExp (g : SU2) (t : ℝ) :
    orbitPoint (g * torusExp t) = orbitPoint g := by
  have ht : orbitPoint (torusExp t) = WithLp.toLp 2 (Pi.single 2 1) := by
    rw [orbitPoint_def, coe_toSO3_torusExp]
    ext i
    fin_cases i <;> simp [mulVec_single, rotationZ_apply]
  rw [orbitPoint_mul, ht, orbitPoint_def]

/-- **The Euler rotation of the north pole** has polar angle `β` and azimuth `π - α`. -/
@[simp]
theorem orbitPoint_euler (α β γ : ℝ) : orbitPoint (euler α β γ) = spherePoint β (π - α) := by
  rw [orbitPoint_def, toSO3_euler_mulVec_single_two, spherePoint, Real.cos_pi_sub,
    Real.sin_pi_sub, mul_neg, neg_mul]

/-- **The spherical harmonic** `Y_l^m` of DLMF 14.30.1, `m = i - l`, as a polynomial on `ℝ³`:
`N_{l|m|} w^{|m|} P_l^{(|m|)}(x₃)` with `w = -(x₁ + i x₂)` for `m ≥ 0` (the Condon–Shortley phase)
and `w = x₁ - i x₂` for `m < 0`, and `N_{lk} = √((2l+1)/(4π) (l-k)!/(l+k)!)`. -/
def sphericalHarmonic (l i : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (Real.sqrt ((2 * l + 1) / (4 * π) *
      ((l - Int.natAbs ((i : ℤ) - l)).factorial /
        (l + Int.natAbs ((i : ℤ) - l)).factorial)) : ℂ) *
    (if l ≤ i then (-(x 0 + I * x 1)) ^ (i - l) else (x 0 - I * x 1) ^ (l - i)) *
    ((((derivative^[Int.natAbs ((i : ℤ) - l)]) (jacobi (0 : ℝ) 0 l)).eval (x 2) : ℝ) : ℂ)

/-- The polynomial formula for the spherical harmonic at an arbitrary point. -/
theorem sphericalHarmonic_def (l i : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalHarmonic l i x =
      (Real.sqrt ((2 * l + 1) / (4 * π) *
          ((l - Int.natAbs ((i : ℤ) - l)).factorial /
            (l + Int.natAbs ((i : ℤ) - l)).factorial)) : ℂ) *
        (if l ≤ i then (-(x 0 + I * x 1)) ^ (i - l) else (x 0 - I * x 1) ^ (l - i)) *
        ((((derivative^[Int.natAbs ((i : ℤ) - l)]) (jacobi (0 : ℝ) 0 l)).eval (x 2) : ℝ) : ℂ) :=
  (rfl)

private theorem sphericalHarmonic_normalization (l : ℕ) (r : ℝ) :
    (Real.sqrt (4 * π / (2 * l + 1)) : ℂ) * Real.sqrt ((2 * l + 1) / (4 * π) * r) =
      Real.sqrt r := by
  rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), ← mul_assoc,
    div_mul_div_cancel₀ (by positivity), div_self (by positivity), one_mul]

/-- **A column of `D^l` is a spherical harmonic** (cf. Edmonds (4.1.25)),
in our phase convention with positive Euler exponents `e^{imα}` and `e^{imγ}`:
`D^l_{m0}(αβγ) = (-1)^m √(4π/(2l+1)) Y_l^m(β, α)`, with `m = i - l`. -/
theorem matrixElement_euler_column (l : ℕ) (i : Fin (2 * l + 1)) (α β γ : ℝ) :
    matrixElement (2 * l) i ⟨l, by omega⟩ (euler α β γ) =
      (-1) ^ (i + l : ℕ) * Real.sqrt (4 * π / (2 * l + 1)) *
        sphericalHarmonic l i (spherePoint β α) := by
  obtain ⟨i, hi⟩ := i
  have hsq := sphericalHarmonic_normalization l
  simp only [matrixElement_euler, magneticWeight_two_mul, sphericalHarmonic_def, sub_self,
    ofReal_zero,
    zero_mul, mul_zero, exp_zero, mul_one, spherePoint_apply_two]
  -- In each branch, match the azimuthal phase and sign with the Ferrers formula,
  -- then cancel the two normalization factors using hsq.
  rcases le_or_gt l i with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : Int.natAbs (((l + n : ℕ) : ℤ) - l) = n := by omega
    set P : ℂ := (((derivative^[n] (jacobi (0 : ℝ) 0 l)).eval (Real.cos β) : ℝ) : ℂ)
    set r : ℝ := (l - n).factorial / (l + n).factorial
    set E := cexp (I * (((((l + n : ℕ) : ℝ) - l : ℝ) : ℂ) * (α : ℂ)))
    -- the sign `(-1)^(m + 2l)` cancels the Condon–Shortley phase `(-1)^m`
    have hsign : (-1 : ℂ) ^ (l + n + l) * (-(Real.sin β * cexp (α * I))) ^ n =
        (Real.sin β : ℂ) ^ n * E := by
      rw [neg_pow ((Real.sin β : ℂ) * cexp (α * I)), ← mul_assoc, ← pow_add,
        add_assoc (l + n) l n, Even.neg_one_pow ⟨l + n, rfl⟩, one_mul, mul_pow, ← exp_natCast_mul]
      simp only [E]
      push_cast
      ring_nf
    rw [hk, ite_eq_left h, wignerSmallD_eq_ferrers, Nat.add_sub_cancel_left,
      spherePoint_zero_add_I_mul_one, ofReal_mul, ofReal_mul, ofReal_pow]
    linear_combination (-(E * (Real.sin β : ℂ) ^ n * P)) * hsq r -
      (Real.sqrt (4 * π / (2 * l + 1)) * Real.sqrt ((2 * l + 1) / (4 * π) * r) * P) * hsign
  · obtain ⟨n, hn, rfl⟩ : ∃ n, n ≤ l ∧ i = l - n := ⟨l - i, by omega, by omega⟩
    have hk : Int.natAbs (((l - n : ℕ) : ℤ) - l) = n := by omega
    set P : ℂ := (((derivative^[n] (jacobi (0 : ℝ) 0 l)).eval (Real.cos β) : ℝ) : ℂ)
    set r : ℝ := (l - n).factorial / (l + n).factorial
    set E := cexp (I * (((((l - n : ℕ) : ℝ) - l : ℝ) : ℂ) * (α : ℂ)))
    have hsign : (-1 : ℂ) ^ (l - n + l) * (Real.sin β * cexp (-(α * I))) ^ n =
        (-1) ^ n * (Real.sin β : ℂ) ^ n * E := by
      rw [neg_one_pow_congr (n := n) (by simp only [Nat.even_iff]; omega),
        mul_pow, ← exp_natCast_mul]
      simp only [E, Nat.cast_sub hn]
      push_cast
      ring_nf
    rw [hk, ite_eq_right (by omega), wignerSmallD_eq_ferrers_neg hn, Nat.sub_sub_self hn,
      spherePoint_zero_sub_I_mul_one, ofReal_mul, ofReal_mul, ofReal_mul, ofReal_pow, ofReal_pow,
      ofReal_neg, ofReal_one]
    linear_combination (-(E * (-1) ^ n * (Real.sin β : ℂ) ^ n * P)) * hsq r -
      (Real.sqrt (4 * π / (2 * l + 1)) * Real.sqrt ((2 * l + 1) / (4 * π) * r) * P) * hsign

/-- **A row of `D^l` is a spherical harmonic** (cf. Edmonds (4.1.25)),
in our phase convention with positive Euler exponents `e^{imα}` and `e^{imγ}`:
`D^l_{0m}(αβγ) = √(4π/(2l+1)) Y_l^m(β, γ)`, with `m = i - l`. -/
theorem matrixElement_euler_row (l : ℕ) (i : Fin (2 * l + 1)) (α β γ : ℝ) :
    matrixElement (2 * l) ⟨l, by omega⟩ i (euler α β γ) =
      Real.sqrt (4 * π / (2 * l + 1)) * sphericalHarmonic l i (spherePoint β γ) := by
  have h := matrixElement_euler_column l i γ β α
  have hsign : ((-1 : ℂ) ^ (l + i : ℕ)) * (-1) ^ (i + l : ℕ) = 1 := by
    rw [← pow_add, add_comm (i : ℕ) l]
    exact Even.neg_one_pow ⟨_, rfl⟩
  simp only [matrixElement_euler, magneticWeight_two_mul_self, ofReal_zero, zero_mul, mul_zero,
    exp_zero, one_mul, mul_one] at h ⊢
  rw [wignerSmallD_swap, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]
  linear_combination (-1 : ℂ) ^ (l + i : ℕ) * h +
    (Real.sqrt (4 * π / (2 * l + 1)) * sphericalHarmonic l i (spherePoint β γ)) * hsign

/-- The Euler angles `(π - α, β, γ)` and `(α, β, γ)` give conjugate central columns up to the sign
`(-1)^m`: `D^l_{m0}(g(π - α, β, γ)) = (-1)^m conj D^l_{m0}(g(α, β, γ))`. -/
private theorem matrixElement_euler_pi_sub_column (l : ℕ) (i : Fin (2 * l + 1)) (α β γ : ℝ) :
    matrixElement (2 * l) i ⟨l, by omega⟩ (euler (π - α) β γ) =
      (-1) ^ (i + l : ℕ) * conj (matrixElement (2 * l) i ⟨l, by omega⟩ (euler α β γ)) := by
  -- `e^{imπ} = (-1)^(i - l)`, written with natural exponents
  have hphase : cexp (I * (((i : ℝ) - l : ℝ) * (π - α : ℝ))) =
      (-1) ^ (i : ℕ) * (-1) ^ l * cexp (-(I * (((i : ℝ) - l : ℝ) * α))) := by
    have he : I * (((i : ℝ) - l : ℝ) * (π - α : ℝ)) =
        (i : ℕ) * (π * I) + -(l * (π * I)) + -(I * (((i : ℝ) - l : ℝ) * α)) := by
      push_cast
      ring
    rw [he, exp_add, exp_add, exp_neg (l * (π * I)), exp_natCast_mul, exp_natCast_mul,
      exp_pi_mul_I, ← inv_pow, inv_neg_one]
  simp only [matrixElement_euler, magneticWeight_two_mul_self, magneticWeight_two_mul,
    ofReal_zero, zero_mul,
    mul_zero, exp_zero, mul_one, map_mul, conj_ofReal, ← exp_conj, conj_I]
  rw [hphase, pow_add]
  ring_nf

/-- **Spherical harmonics on the orbit of the north pole:**
`Y_l^m(R(g) e₃) = √((2l+1)/(4π)) conj D^l_{m0}(g)`. -/
theorem sphericalHarmonic_orbitPoint (l : ℕ) (i : Fin (2 * l + 1)) (g : SU2) :
    sphericalHarmonic l i (orbitPoint g) =
      Real.sqrt ((2 * l + 1) / (4 * π)) * conj (matrixElement (2 * l) i ⟨l, by omega⟩ g) := by
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  have h3 := (matrixElement_euler_column l i (π - α) β γ).symm.trans
    (matrixElement_euler_pi_sub_column l i α β γ)
  rw [← orbitPoint_euler α β γ] at h3
  have hc : (Real.sqrt (4 * π / (2 * l + 1)) : ℂ) * Real.sqrt ((2 * l + 1) / (4 * π)) = 1 := by
    simpa using sphericalHarmonic_normalization l 1
  -- Cancel the common sign, then multiply by the reciprocal normalization.
  rw [mul_assoc] at h3
  have h := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) h3
  rw [← h, ← mul_assoc, mul_comm _ (Real.sqrt (4 * π / (2 * l + 1)) : ℂ), hc, one_mul]

/-- **The rotation law** `Y_l^m(R(g)⁻¹ x) = Σ_{m'} D^l_{m'm}(g) Y_l^{m'}(x)` for unit vectors `x`.
For `l ≥ 2` the polynomials are not homogeneous in general (for example, when `m = 0`),
so the law can fail off the sphere. -/
theorem sphericalHarmonic_rotation (l : ℕ) (i : Fin (2 * l + 1)) (g : SU2)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) :
    sphericalHarmonic l i (WithLp.toLp 2 ((toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)) =
      ∑ j : Fin (2 * l + 1), matrixElement (2 * l) j i g * sphericalHarmonic l j x := by
  obtain ⟨θ, -, φ, rfl⟩ := exists_spherePoint_eq hx
  rw [show spherePoint θ φ = orbitPoint (euler (π - φ) θ 0) by
    rw [orbitPoint_euler, sub_sub_cancel], ← orbitPoint_mul, sphericalHarmonic_orbitPoint,
    matrixElement_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sphericalHarmonic_orbitPoint, matrixElement_inv, map_mul, conj_conj]
  ring

end TauCeti.SU2
