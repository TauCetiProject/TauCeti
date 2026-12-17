/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.RingTheory.MvPolynomial.DiagonalPairing
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.LocalRing.Multinomial
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution

/-!
# Integral transpose pairings for linear substitution

Over a ring with torsion-free additive group, a symmetric form diagonal on monomials makes
substitutions by a matrix and its transpose adjoint if the product of each weight with its
multinomial coefficient is constant within each degree. If the ring is local and the prime `p`
is not a unit, one prime power clears the multinomial denominators through degree `p ^ f`;
the weights in larger degrees can be taken to be zero.

The normalization follows `New.Average.exists_isAdjointWeight` and uses the factorial transpose
identity corresponding to `New.Average.prod_factorial_mul_coeff_linSubst` in
`grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open Finset Matrix MvPolynomial

private theorem weighted_coeff_linearSubst {σ R : Type*} [Fintype σ] [CommRing R]
    [HasUniqueDiv R] {w : (σ →₀ ℕ) → R} {C : ℕ → R}
    (hw : ∀ a : σ →₀ ℕ, (Nat.multinomial univ a : R) * w a = C a.degree)
    (A : Matrix σ σ R) (a b : σ →₀ ℕ) :
    w a * (linearSubst A (monomial b 1)).coeff a =
      w b * (linearSubst Aᵀ (monomial a 1)).coeff b := by
  classical
  by_cases hab : a.degree = b.degree
  · have hscale (d : σ →₀ ℕ) :
        (d.degree.factorial : R) * w d = C d.degree * d.prod (fun _ m ↦ (m.factorial : R)) := by
      have hfac := congrArg (Nat.cast (R := R)) (Nat.multinomial_spec univ d)
      push_cast at hfac
      rw [← Finsupp.degree_eq_sum,
        ← Finsupp.prod_fintype d (fun _ m ↦ (m.factorial : R)) (by simp)] at hfac
      rw [← hfac, mul_assoc, hw, mul_comm]
    have hD : IsLeftRegular (a.degree.factorial : R) := by
      simpa only [IsLeftRegular, nsmul_eq_mul] using
        (nsmul_right_injective (M := R) (Nat.factorial_ne_zero a.degree))
    simpa only [aeval_toMvPolynomial_eq_linearSubst] using
      A.weight_mul_coeff_aeval_toMvPolynomial a b hD (hscale a) (by rw [hab]; exact hscale b)
  · have hmono (M : Matrix σ σ R) (d : σ →₀ ℕ) :
        (linearSubst M (monomial d 1)).IsHomogeneous d.degree :=
      (isHomogeneous_monomial (1 : R) rfl).linearSubst M
    simp [(hmono A b).coeff_eq_zero hab, (hmono Aᵀ a).coeff_eq_zero (Ne.symm hab)]

/-- If the weight times the multinomial coefficient depends only on the monomial's degree,
linear substitution is adjoint to substitution by the transpose in the diagonal pairing. -/
theorem MvPolynomial.monomialDiagonalPairing_linearSubst {σ R : Type*} [Fintype σ] [CommRing R]
    [HasUniqueDiv R] {w : (σ →₀ ℕ) → R} {C : ℕ → R}
    (hw : ∀ a : σ →₀ ℕ, (Nat.multinomial univ a : R) * w a = C a.degree)
    (A : Matrix σ σ R) (P Q : MvPolynomial σ R) :
    monomialDiagonalPairing w P (linearSubst A Q) =
      monomialDiagonalPairing w (linearSubst Aᵀ P) Q := by
  let B := monomialDiagonalPairing w
  have h : B.compRight (linearSubst A).toLinearMap = B.compLeft (linearSubst Aᵀ).toLinearMap := by
    refine LinearMap.BilinForm.ext_basis (basisMonomials σ R) fun a b ↦ ?_
    simpa [B, coe_basisMonomials] using weighted_coeff_linearSubst hw A a b
  exact LinearMap.congr_fun₂ h P Q

/-- In a local ring with torsion-free additive group where `p` is not a unit, a uniform power
of `p` clears the multinomial denominators through degree `p ^ f`. The resulting diagonal
pairing makes linear substitution adjoint to substitution by the transpose. Its weights are
zero above the cutoff. -/
theorem Nat.Prime.exists_multinomial_adjoint_weights {σ R : Type*} [Fintype σ] [CommRing R]
    [IsLocalRing R] [HasUniqueDiv R] {p : ℕ} (hp : p.Prime) (hpR : ¬ IsUnit (p : R)) (f : ℕ) :
    ∃ w : (σ →₀ ℕ) → R,
      (∀ a : σ →₀ ℕ, a.degree ≤ p ^ f →
        (Nat.multinomial univ a : R) * w a = (p : R) ^ (Fintype.card σ * f)) ∧
      (∀ a : σ →₀ ℕ, p ^ f < a.degree → w a = 0) ∧
      ∀ (A : Matrix σ σ R) (P Q : MvPolynomial σ R),
        monomialDiagonalPairing w P (linearSubst A Q) =
          monomialDiagonalPairing w (linearSubst Aᵀ P) Q := by
  classical
  have hw (a : σ →₀ ℕ) : ∃ w : R,
      (a.degree ≤ p ^ f → (Nat.multinomial univ a : R) * w = (p : R) ^ (Fintype.card σ * f)) ∧
      (p ^ f < a.degree → w = 0) := by
    by_cases ha : a.degree ≤ p ^ f
    · obtain ⟨w, hw⟩ := hp.exists_multinomial_mul_eq_prime_pow_of_sum_le hpR univ a
        (Finsupp.degree_eq_sum a ▸ ha) (Nat.mul_le_mul_right f (Nat.sub_le _ _))
      exact ⟨w, fun _ ↦ hw, fun h ↦ (h.not_ge ha).elim⟩
    · exact ⟨0, fun h ↦ (ha h).elim, fun _ ↦ rfl⟩
  choose w hnorm hzero using hw
  refine ⟨w, hnorm, hzero, monomialDiagonalPairing_linearSubst
    (C := fun n ↦ if n ≤ p ^ f then (p : R) ^ (Fintype.card σ * f) else 0) ?_⟩
  intro a
  split_ifs with ha
  · exact hnorm a ha
  · rw [hzero a (lt_of_not_ge ha), mul_zero]
