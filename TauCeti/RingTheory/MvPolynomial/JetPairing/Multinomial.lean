/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.LinearAlgebra.BilinearForm.Hom
import TauCeti.RingTheory.LocalRing.Multinomial
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution

/-!
# Integral transpose pairings for linear substitution

A symmetric form diagonal on monomials can make substitution by a matrix and substitution
by its transpose adjoint. In a local ring with torsion-free additive group where the prime
`p` is not a unit, one prime power clears the multinomial denominators of the weights through
degree `p ^ f`; the weights in larger degrees can be taken to be zero.

The normalization follows `New.Average.exists_isAdjointWeight` and uses the factorial transpose
identity corresponding to `New.Average.prod_factorial_mul_coeff_linSubst` in
`grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The bilinear pairing in which the monomials are orthogonal with diagonal weights `w`. -/
noncomputable def monomialDiagonalPairing (w : (σ →₀ ℕ) → R) :
    LinearMap.BilinForm R (MvPolynomial σ R) :=
  (basisMonomials σ R).constr R fun d ↦ w d • lcoeff R d

/-- A monomial in the first argument tests the weighted coefficient at its exponent. -/
@[simp]
theorem monomialDiagonalPairing_monomial_left (w : (σ →₀ ℕ) → R) (a : σ →₀ ℕ) (c : R)
    (P : MvPolynomial σ R) : monomialDiagonalPairing w (monomial a c) P =
      c * (w a * P.coeff a) := by
  have h : monomial a c = c • basisMonomials σ R a := by
    simp [coe_basisMonomials, smul_monomial]
  rw [h, map_smul, monomialDiagonalPairing, Module.Basis.constr_basis]
  rfl

/-- Flipping the monomial-diagonal pairing leaves it unchanged. -/
@[simp]
theorem monomialDiagonalPairing_flip (w : (σ →₀ ℕ) → R) :
    (monomialDiagonalPairing w).flip = monomialDiagonalPairing w := by
  classical
  apply LinearMap.BilinForm.ext_basis (basisMonomials σ R)
  intro b d
  simp only [LinearMap.BilinForm.flip_apply, coe_basisMonomials,
    monomialDiagonalPairing_monomial_left, one_mul, coeff_monomial]
  by_cases h : b = d <;> simp [h, eq_comm]

/-- The monomial-diagonal pairing is symmetric on arbitrary polynomials. -/
theorem monomialDiagonalPairing_comm (w : (σ →₀ ℕ) → R) (P Q : MvPolynomial σ R) :
    monomialDiagonalPairing w P Q = monomialDiagonalPairing w Q P := by
  simpa only [LinearMap.BilinForm.flip_apply] using
    LinearMap.congr_fun₂ (monomialDiagonalPairing_flip w) Q P

/-- A monomial in the second argument tests the weighted coefficient at its exponent. -/
@[simp]
theorem monomialDiagonalPairing_monomial_right (w : (σ →₀ ℕ) → R) (P : MvPolynomial σ R)
    (a : σ →₀ ℕ) (c : R) : monomialDiagonalPairing w P (monomial a c) =
      c * (w a * P.coeff a) := by
  rw [monomialDiagonalPairing_comm w P, monomialDiagonalPairing_monomial_left]

end MvPolynomial

open Finset Matrix MvPolynomial

private theorem weighted_coeff_linearSubst {σ R : Type*} [Fintype σ] [CommRing R]
    [HasUniqueDiv R] {w : (σ →₀ ℕ) → R} {C : R} {D : ℕ}
    (hw : ∀ a : σ →₀ ℕ, if a.degree ≤ D then (Nat.multinomial univ a : R) * w a = C else w a = 0)
    (A : Matrix σ σ R) (a b : σ →₀ ℕ) :
    w a * (linearSubst A (monomial b 1)).coeff a =
      w b * (linearSubst Aᵀ (monomial a 1)).coeff b := by
  classical
  by_cases hab : a.degree = b.degree
  · by_cases ha : a.degree ≤ D
    · have hscale (d : σ →₀ ℕ) (hd : d.degree ≤ D) :
          (d.degree.factorial : R) * w d = C * d.prod (fun _ m ↦ (m.factorial : R)) := by
        have hfac := congrArg (Nat.cast (R := R)) (Nat.multinomial_spec univ d)
        push_cast at hfac
        rw [← Finsupp.degree_eq_sum,
          ← Finsupp.prod_fintype d (fun _ m ↦ (m.factorial : R)) (by simp)] at hfac
        have hd' := ite_eq_left hd ▸ hw d
        rw [← hfac, mul_assoc, hd', mul_comm]
      have h := A.factorial_mul_coeff_aeval_toMvPolynomial a b
      simp only [aeval_toMvPolynomial_eq_linearSubst] at h
      apply nsmul_right_injective (Nat.factorial_ne_zero a.degree)
      simp only [nsmul_eq_mul, ← mul_assoc, hscale a ha]
      rw [hab, hscale b (hab ▸ ha)]
      simpa only [mul_assoc] using congrArg (C * ·) h
    · simp [ite_eq_right ha ▸ hw a, ite_eq_right (hab ▸ ha) ▸ hw b]
  · have hmono (M : Matrix σ σ R) (d : σ →₀ ℕ) :
        (linearSubst M (monomial d 1)).IsHomogeneous d.degree :=
      (isHomogeneous_monomial (1 : R) rfl).linearSubst M
    simp [(hmono A b).coeff_eq_zero hab, (hmono Aᵀ a).coeff_eq_zero (Ne.symm hab)]

/-- In a local ring with torsion-free additive group where `p` is not a unit, a uniform power
of `p` clears the multinomial denominators through degree `p ^ f`. The resulting diagonal
pairing makes linear substitution adjoint to substitution by the transpose. Its weights are
zero above the cutoff. -/
theorem Nat.Prime.exists_multinomial_adjoint_weights {σ R : Type*} [Fintype σ] [CommRing R]
    [IsLocalRing R] [HasUniqueDiv R] {p : ℕ} (hp : p.Prime) (hpR : ¬ IsUnit (p : R)) (f : ℕ) :
    ∃ w : (σ →₀ ℕ) → R,
      (∀ a : σ →₀ ℕ, if a.degree ≤ p ^ f then (Nat.multinomial univ a : R) * w a =
        (p : R) ^ (Fintype.card σ * f) else w a = 0) ∧
      ∀ (A : Matrix σ σ R) (P Q : MvPolynomial σ R),
        monomialDiagonalPairing w P (linearSubst A Q) =
          monomialDiagonalPairing w (linearSubst Aᵀ P) Q := by
  classical
  have hw (a : σ →₀ ℕ) : ∃ w : R, if a.degree ≤ p ^ f then
      (Nat.multinomial univ a : R) * w = (p : R) ^ (Fintype.card σ * f) else w = 0 := by
    split_ifs with ha
    · rw [Finsupp.degree_eq_sum] at ha
      have hlog := (Nat.log_mono_right ha).trans_eq (Nat.log_pow hp.one_lt f)
      exact hp.exists_multinomial_mul_eq_prime_pow hpR univ a (Nat.mul_le_mul (Nat.sub_le _ _) hlog)
    · exact ⟨0, rfl⟩
  choose w hw using hw
  refine ⟨w, hw, fun A P Q ↦ ?_⟩
  let B := monomialDiagonalPairing w
  have h : B.compRight (linearSubst A).toLinearMap = B.compLeft (linearSubst Aᵀ).toLinearMap := by
    refine LinearMap.BilinForm.ext_basis (basisMonomials σ R) fun a b ↦ ?_
    simpa [B, coe_basisMonomials] using weighted_coeff_linearSubst hw A a b
  exact LinearMap.congr_fun₂ h P Q
