/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.SphericalHarmonic.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.RepresentationTheory.SU2.Euler.Haar
import TauCeti.RepresentationTheory.SU2.MatrixElement.Orthogonality
import TauCeti.RepresentationTheory.SU2.WignerSmallD.Addition
import TauCeti.RingTheory.Polynomial.Jacobi.Basic

/-!
# Orthonormality and the addition theorem for spherical harmonics

The spherical harmonics `Y_l^m = TauCeti.SU2.sphericalHarmonic l i`, with `m = i - l`, form an
orthonormal family on the unit sphere. For unit vectors `x` and `y`, `4π/(2l+1)` times the sum
over the magnetic indices of a fixed degree `l` of `conj (Y_l^m(x)) * Y_l^m(y)` is the Legendre
polynomial at the inner product of `x` and `y`. These identities are used to expand functions on
the sphere in spherical harmonics.

Orthonormality follows from Schur orthogonality of the matrix elements of `SU(2)`, expressed in
Euler angles. The addition theorem follows from the addition theorem for Wigner's small
`d`-functions.

## Main results

* `TauCeti.SU2.integral_conj_sphericalHarmonic_mul`: orthonormality in spherical coordinates.
* `TauCeti.SU2.legendre_eq_sum_sphericalHarmonic`: the addition theorem.
* `TauCeti.SU2.sum_norm_sq_sphericalHarmonic`: Unsöld's identity for the sum of squared norms.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 9.4.1 and Theorem 9.6.3.
* NIST Digital Library of Mathematical Functions, §14.30, (14.30.8) and (14.30.9),
  <https://dlmf.nist.gov/14.30>.
-/

public section

noncomputable section

open Complex Polynomial
open scoped Real ComplexConjugate InnerProductSpace

namespace TauCeti.SU2

private theorem conj_sphericalHarmonic_mul_sphericalHarmonic
    (l₁ l₂ i₁ i₂ : ℕ) (θ₁ θ₂ φ₁ φ₂ : ℝ) :
    conj (sphericalHarmonic l₁ i₁ (spherePoint θ₁ φ₁)) *
        sphericalHarmonic l₂ i₂ (spherePoint θ₂ φ₂) =
      (((-1) ^ (i₁ + l₁) * (-1) ^ (i₂ + l₂) *
        Real.sqrt ((2 * l₁ + 1) / (4 * π)) * Real.sqrt ((2 * l₂ + 1) / (4 * π)) *
        wignerSmallD (2 * l₁) i₁ l₁ θ₁ * wignerSmallD (2 * l₂) i₂ l₂ θ₂ : ℝ) : ℂ) *
      exp (I * ((((i₂ : ℝ) - l₂) * φ₂ - ((i₁ : ℝ) - l₁) * φ₁ : ℝ) : ℂ)) := by
  have he : exp (conj (I * (((i₁ : ℂ) - l₁) * φ₁))) *
      exp (I * (((i₂ : ℂ) - l₂) * φ₂)) =
      exp (I * ((((i₂ : ℝ) - l₂) * φ₂ - ((i₁ : ℝ) - l₁) * φ₁ : ℝ) : ℂ)) := by
    rw [← exp_add]
    congr 1
    simp only [map_mul, map_sub, conj_I, map_natCast, conj_ofReal]
    push_cast
    ring
  rw [sphericalHarmonic_spherePoint, sphericalHarmonic_spherePoint, ← he]
  simp only [map_mul, map_pow, map_neg, map_one, conj_ofReal, ← exp_conj,
    ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]
  ring

private theorem inv_mul_sqrt_mul_integral_conj_sphericalHarmonic_mul
    (l₁ l₂ i₁ i₂ : ℕ) :
    (((4 * π)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (4 * π / (2 * l₁ + 1)) : ℂ) *
            Real.sqrt (4 * π / (2 * l₂ + 1))) *
          ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π,
            conj (sphericalHarmonic l₁ i₁ (spherePoint θ φ)) *
              sphericalHarmonic l₂ i₂ (spherePoint θ φ) * Real.sin θ) =
      if l₁ = l₂ ∧ i₁ = i₂ ∧ i₁ ≤ 2 * l₁ then ((2 * l₂ + 1 : ℕ) : ℂ)⁻¹ else 0 := by
  by_cases hr : i₁ ≤ 2 * l₁ ∧ i₂ ≤ 2 * l₂
  swap
  · have hn : ¬ (l₁ = l₂ ∧ i₁ = i₂ ∧ i₁ ≤ 2 * l₁) := by
      rintro ⟨rfl, rfl, h⟩
      exact hr ⟨h, h⟩
    rcases not_and_or.1 hr with h | h <;>
      simp [sphericalHarmonic_eq_zero_of_two_mul_lt (not_le.1 h), hn]
  obtain ⟨h₁, h₂⟩ := hr
  let u (θ : ℝ) : ℂ :=
    (((-1) ^ (i₁ + l₁) * (-1) ^ (i₂ + l₂) *
      Real.sqrt ((2 * l₁ + 1) / (4 * π)) * Real.sqrt ((2 * l₂ + 1) / (4 * π)) *
      wignerSmallD (2 * l₁) i₁ l₁ θ * wignerSmallD (2 * l₂) i₂ l₂ θ : ℝ) : ℂ)
  let e (φ : ℝ) : ℂ :=
    exp (I * (((((i₂ : ℝ) - l₂) - ((i₁ : ℝ) - l₁)) * φ : ℝ) : ℂ))
  let K : ℂ :=
    (Real.sqrt (4 * π / (2 * l₁ + 1)) : ℂ) * Real.sqrt (4 * π / (2 * l₂ + 1))
  have hsep (θ φ : ℝ) :
      conj (sphericalHarmonic l₁ i₁ (spherePoint θ φ)) *
        sphericalHarmonic l₂ i₂ (spherePoint θ φ) = u θ * e φ := by
    rw [conj_sphericalHarmonic_mul_sphericalHarmonic]
    dsimp only [u, e]
    congr 2
    push_cast
    ring
  have hhaar := integral_haarProb_of_euler_eq_mul
    (f := fun g ↦ matrixElement (2 * l₂) ⟨l₂, by omega⟩ ⟨i₂, by omega⟩ g *
      conj (matrixElement (2 * l₁) ⟨l₁, by omega⟩ ⟨i₁, by omega⟩ g))
    (u := fun θ ↦ K * u θ) (e := e) fun α β γ ↦ by
      simp only [matrixElement_euler_row, map_mul, conj_ofReal]
      rw [mul_assoc K, ← hsep]
      dsimp only [K]
      ring
  have h := hhaar.symm.trans (integral_matrixElement_mul_conj (2 * l₂) (2 * l₁)
    ⟨l₂, by omega⟩ ⟨i₂, by omega⟩ ⟨l₁, by omega⟩ ⟨i₁, by omega⟩)
  have hswap :
      (∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π, u θ * e φ * Real.sin θ) =
        ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, u θ * e φ * Real.sin θ := by
    have hr (θ φ : ℝ) : u θ * e φ * (Real.sin θ : ℂ) = (u θ * (Real.sin θ : ℂ)) * e φ := by
      ring
    simp_rw [hr, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_const_mul _ _
  simp only [mul_assoc K, intervalIntegral.integral_const_mul] at h
  simp_rw [hsep]
  rw [hswap]
  refine h.trans ?_
  have hiff : (2 * l₂ = 2 * l₁ ∧ l₂ = l₁ ∧ i₂ = i₁) ↔ (l₁ = l₂ ∧ i₁ = i₂ ∧ i₁ ≤ 2 * l₁) := by
    omega
  simp only [hiff]

/-- **Orthonormality of spherical harmonics** (DLMF 14.30.8). The integral over the unit sphere,
in spherical coordinates, of `conj (Y_{l₁}^{m₁}) Y_{l₂}^{m₂}` is `1` if the two harmonics have the
same degree and the same magnetic index within range, and `0` otherwise. -/
theorem integral_conj_sphericalHarmonic_mul
    (l₁ l₂ i₁ i₂ : ℕ) :
    ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π,
        conj (sphericalHarmonic l₁ i₁ (spherePoint θ φ)) *
          sphericalHarmonic l₂ i₂ (spherePoint θ φ) * Real.sin θ =
      if l₁ = l₂ ∧ i₁ = i₂ ∧ i₁ ≤ 2 * l₁ then 1 else 0 := by
  let K : ℂ :=
    (Real.sqrt (4 * π / (2 * l₁ + 1)) : ℂ) * Real.sqrt (4 * π / (2 * l₂ + 1))
  have h := inv_mul_sqrt_mul_integral_conj_sphericalHarmonic_mul l₁ l₂ i₁ i₂
  generalize (∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π,
    conj (sphericalHarmonic l₁ i₁ (spherePoint θ φ)) *
      sphericalHarmonic l₂ i₂ (spherePoint θ φ) * Real.sin θ) = J at h ⊢
  by_cases heq : l₁ = l₂ ∧ i₁ = i₂ ∧ i₁ ≤ 2 * l₁
  · obtain ⟨rfl, rfl, hr⟩ := heq
    simp only [hr, and_self, ite_true] at h ⊢
    have hK : K = (4 * π / (2 * l₁ + 1) : ℂ) := by
      dsimp only [K]
      rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
      simp only [ofReal_div, ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one, ofReal_ofNat]
    dsimp only [K] at hK
    rw [hK] at h
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hl : (2 * (l₁ : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (2 * l₁ + 1 : ℝ) ≠ 0)
    push_cast at h
    field_simp at h
    exact h
  · simp only [heq, ite_false] at h ⊢
    have hK : K ≠ 0 := by
      dsimp only [K]
      apply mul_ne_zero <;> apply ofReal_ne_zero.2 <;>
        exact (Real.sqrt_pos.2 (by positivity)).ne'
    have hπ : (((4 * π)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
    dsimp only [K] at hK
    simpa [hK, hπ] using h

private theorem jacobi_zero_zero_eq_sum_cos_mul_wignerSmallD (l : ℕ) (θ₁ θ₂ φ₁ φ₂ : ℝ) :
    (jacobi (0 : ℝ) 0 l).eval
        (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ * Real.cos (φ₁ - φ₂)) =
      ∑ i ∈ Finset.range (2 * l + 1),
        Real.cos (((i : ℝ) - l) * (φ₁ - φ₂)) * wignerSmallD (2 * l) i l θ₁ *
          wignerSmallD (2 * l) i l θ₂ := by
  have hadd := legendre_addition l θ₁ θ₂ (π - (φ₁ - φ₂))
  have hleft : Real.cos θ₁ * Real.cos θ₂ -
      Real.sin θ₁ * Real.sin θ₂ * Real.cos (π - (φ₁ - φ₂)) =
      Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ * Real.cos (φ₁ - φ₂) := by
    rw [Real.cos_pi_sub]
    ring
  rw [hleft] at hadd
  rw [hadd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg : ((i : ℝ) - l) * (π - (φ₁ - φ₂)) =
      (((i : ℤ) - l : ℤ) : ℝ) * π - ((i : ℝ) - l) * (φ₁ - φ₂) := by
    push_cast
    ring
  have hs : (-1 : ℝ) ^ ((i : ℤ) - l) = (-1 : ℝ) ^ (i + l) := by
    rw [← zpow_natCast]
    apply neg_one_zpow_eq_of_even_sub
    refine ⟨-(l : ℤ), ?_⟩
    push_cast
    ring
  rw [harg, Real.cos_int_mul_pi_sub, hs, ← mul_assoc,
    neg_one_pow_mul_neg_one_pow, one_mul]

private theorem sum_sin_mul_wignerSmallD (l : ℕ) (θ₁ θ₂ x : ℝ) :
    ∑ i ∈ Finset.range (2 * l + 1),
      Real.sin (((i : ℝ) - l) * x) * wignerSmallD (2 * l) i l θ₁ *
        wignerSmallD (2 * l) i l θ₂ = 0 := by
  let f (i : ℕ) : ℝ :=
    Real.sin (((i : ℝ) - l) * x) * wignerSmallD (2 * l) i l θ₁ *
      wignerSmallD (2 * l) i l θ₂
  have href : ∀ i ∈ Finset.range (2 * l + 1), f (2 * l + 1 - 1 - i) = -f i := by
    intro i hi
    have hi' : i ≤ 2 * l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hsin : Real.sin ((((2 * l - i : ℕ) : ℝ) - l) * x) =
        -Real.sin (((i : ℝ) - l) * x) := by
      rw [← Real.sin_neg, Nat.cast_sub hi']
      congr 1
      push_cast
      ring
    have hs : ((-1 : ℝ) ^ (i + l)) * (-1) ^ (i + l) = 1 :=
      neg_one_pow_mul_neg_one_pow _
    dsimp only [f]
    rw [show 2 * l + 1 - 1 - i = 2 * l - i by omega, hsin]
    rw [wignerSmallD_reflect (2 * l) i l hi' (by omega) θ₁,
      wignerSmallD_reflect (2 * l) i l hi' (by omega) θ₂,
      show 2 * l - l = l by omega]
    linear_combination
      (Real.sin (((i : ℝ) - l) * x) * wignerSmallD (2 * l) (2 * l - i) l θ₁ *
        wignerSmallD (2 * l) (2 * l - i) l θ₂) * hs
  have h := Finset.sum_range_reflect f (2 * l + 1)
  rw [Finset.sum_congr rfl href, Finset.sum_neg_distrib] at h
  dsimp only [f] at h
  linarith

private theorem normalized_conj_sphericalHarmonic_mul (l i : ℕ) (θ₁ θ₂ φ₁ φ₂ : ℝ) :
    (4 * π / (2 * l + 1) : ℂ) *
        (conj (sphericalHarmonic l i (spherePoint θ₁ φ₁)) *
          sphericalHarmonic l i (spherePoint θ₂ φ₂)) =
      (Real.cos (((i : ℝ) - l) * (φ₁ - φ₂)) : ℂ) *
          wignerSmallD (2 * l) i l θ₁ * wignerSmallD (2 * l) i l θ₂ +
        (Real.sin (((i : ℝ) - l) * (φ₂ - φ₁)) : ℂ) *
          wignerSmallD (2 * l) i l θ₁ * wignerSmallD (2 * l) i l θ₂ * I := by
  rw [conj_sphericalHarmonic_mul_sphericalHarmonic]
  let y : ℝ := ((i : ℝ) - l) * (φ₂ - φ₁)
  have hy : ((((i : ℝ) - l) * φ₂ - ((i : ℝ) - l) * φ₁ : ℝ) : ℂ) = (y : ℂ) := by
    dsimp only [y]
    push_cast
    ring
  have hexp : exp (I * (y : ℂ)) = (Real.cos y : ℂ) + (Real.sin y : ℂ) * I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hcos : Real.cos y = Real.cos (((i : ℝ) - l) * (φ₁ - φ₂)) := by
    rw [← Real.cos_neg]
    congr 1
    dsimp only [y]
    ring
  have hn : (4 * π / (2 * l + 1) : ℝ) *
      (Real.sqrt ((2 * l + 1) / (4 * π)) * Real.sqrt ((2 * l + 1) / (4 * π))) = 1 := by
    rw [Real.mul_self_sqrt (by positivity)]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
  have hs : ((-1 : ℂ) ^ (i + l)) * (-1) ^ (i + l) = 1 :=
    neg_one_pow_mul_neg_one_pow _
  rw [hy, hexp, hcos]
  dsimp only [y]
  have hn' : (4 * π / (2 * l + 1) : ℂ) *
      ((Real.sqrt ((2 * l + 1) / (4 * π)) : ℂ) *
        Real.sqrt ((2 * l + 1) / (4 * π))) = 1 := by
    exact_mod_cast hn
  simp only [ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]
  linear_combination
    (((Real.cos (((i : ℝ) - l) * (φ₁ - φ₂)) : ℂ) +
        (Real.sin (((i : ℝ) - l) * (φ₂ - φ₁)) : ℂ) * I) *
      wignerSmallD (2 * l) i l θ₁ * wignerSmallD (2 * l) i l θ₂) *
      (((-1 : ℂ) ^ (i + l) * (-1) ^ (i + l)) * hn' + hs)

private theorem jacobi_zero_zero_eval_cos_eq_sum_sphericalHarmonic (l : ℕ) (θ₁ θ₂ φ₁ φ₂ : ℝ) :
    (((jacobi (0 : ℝ) 0 l).eval
        (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ * Real.cos (φ₁ - φ₂)) : ℝ) : ℂ) =
      (4 * π / (2 * l + 1) : ℂ) *
        ∑ i ∈ Finset.range (2 * l + 1),
          conj (sphericalHarmonic l i (spherePoint θ₁ φ₁)) *
            sphericalHarmonic l i (spherePoint θ₂ φ₂) := by
  rw [jacobi_zero_zero_eq_sum_cos_mul_wignerSmallD l θ₁ θ₂ φ₁ φ₂]
  rw [Finset.mul_sum]
  simp_rw [normalized_conj_sphericalHarmonic_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsin := congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_sin_mul_wignerSmallD l θ₁ θ₂ (φ₂ - φ₁))
  push_cast at hsin ⊢
  rw [hsin, zero_mul, add_zero]

/-- **The addition theorem for spherical harmonics** (DLMF 14.30.9). For unit vectors `x` and `y`,
the Legendre polynomial evaluated at their inner product is `4π/(2l+1)` times the sum over the
magnetic indices of `conj (Y_l^m(x)) * Y_l^m(y)`. -/
theorem legendre_eq_sum_sphericalHarmonic (l : ℕ) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (((jacobi (0 : ℝ) 0 l).eval ⟪x, y⟫_ℝ : ℝ) : ℂ) =
      (4 * π / (2 * l + 1) : ℂ) *
        ∑ i ∈ Finset.range (2 * l + 1),
          conj (sphericalHarmonic l i x) * sphericalHarmonic l i y := by
  obtain ⟨θ₁, -, φ₁, rfl⟩ := exists_spherePoint_eq hx
  obtain ⟨θ₂, -, φ₂, rfl⟩ := exists_spherePoint_eq hy
  have hinner : ⟪spherePoint θ₁ φ₁, spherePoint θ₂ φ₂⟫_ℝ =
      Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ * Real.cos (φ₁ - φ₂) := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, Real.cos_sub]
    ring
  rw [hinner]
  exact jacobi_zero_zero_eval_cos_eq_sum_sphericalHarmonic l θ₁ θ₂ φ₁ φ₂

/-- **Unsöld's identity.** The sum of the squared norms of the spherical harmonics of degree `l`
is constant on the unit sphere. -/
theorem sum_norm_sq_sphericalHarmonic (l : ℕ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) :
    ∑ i ∈ Finset.range (2 * l + 1), ‖sphericalHarmonic l i x‖ ^ 2 =
      (2 * l + 1) / (4 * π) := by
  have h := legendre_eq_sum_sphericalHarmonic l hx hx
  have harg : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hone : (jacobi (0 : ℝ) 0 l).eval 1 = 1 := by
    rw [eval_one_jacobi_real, zero_add, ascPochhammer_eval_one, div_self (by positivity)]
  rw [harg, hone] at h
  simp only [Complex.conj_mul'] at h
  have hreal : (1 : ℝ) = (4 * π / (2 * l + 1)) *
      ∑ i ∈ Finset.range (2 * l + 1), ‖sphericalHarmonic l i x‖ ^ 2 := by
    exact_mod_cast h
  have hπ : π ≠ 0 := Real.pi_ne_zero
  generalize (∑ i ∈ Finset.range (2 * l + 1),
    ‖sphericalHarmonic l i x‖ ^ 2) = S at hreal ⊢
  field_simp at hreal ⊢
  linarith

end TauCeti.SU2

