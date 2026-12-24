/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.JetAlgebra.Basic
public import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# Polynomial jet coordinates

For a polynomial ring `R[σ]`, substituting the truncated universal jet
`∑ j xᵢ⁽ʲ⁾ uʲ` for each variable produces a polynomial in `u` whose coefficients are the
jet coordinates of the original polynomial.  This file records that substitution and its
coefficient calculus.  These are the algebraic ingredients used by presentations of jets of
affine space and of quotients of polynomial rings.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti
namespace JetAlgebra

variable {R : Type*} [CommRing R] {σ : Type*}

/-- The universal substitution into the polynomial ring in the jet coordinates. -/
def polyJetAlgHom (m : ℕ) : MvPolynomial σ R →ₐ[R]
    Polynomial (MvPolynomial (σ × Fin (m + 1)) R) :=
  MvPolynomial.aeval (fun i : σ ↦ ∑ j : Fin (m + 1),
    Polynomial.monomial (j : ℕ) (MvPolynomial.X (i, j)))

/-- The polynomial obtained by substituting the universal jet coordinates into `f`. -/
def polyJetPolynomial (f : MvPolynomial σ R) (m : ℕ) :
    Polynomial (MvPolynomial (σ × Fin (m + 1)) R) :=
  polyJetAlgHom m f

/-- Evaluation of a polynomial in the jet coordinates at the truncated parameter. -/
def polyJetEval (m : ℕ) :
    Polynomial (MvPolynomial (σ × Fin (m + 1)) R) →ₐ[R]
      AdjoinRoot (X ^ (m + 1) : (MvPolynomial (σ × Fin (m + 1)) R)[X]) :=
  (Polynomial.aeval (AdjoinRoot.root (X ^ (m + 1) :
    (MvPolynomial (σ × Fin (m + 1)) R)[X]))).restrictScalars R

/-- The universal truncated jet point of affine space. -/
def polyJetPoint (m : ℕ) : MvPolynomial σ R →ₐ[R]
    AdjoinRoot (X ^ (m + 1) : (MvPolynomial (σ × Fin (m + 1)) R)[X]) :=
  (polyJetEval m).comp (polyJetAlgHom m)

@[simp]
theorem polyJetPoint_X (i : σ) (m : ℕ) :
    polyJetPoint (σ := σ) m (MvPolynomial.X i) =
      ∑ j : Fin (m + 1),
        algebraMap (MvPolynomial (σ × Fin (m + 1)) R)
          (AdjoinRoot (X ^ (m + 1) : (MvPolynomial (σ × Fin (m + 1)) R)[X]))
          (MvPolynomial.X (i, j)) *
          AdjoinRoot.root (X ^ (m + 1) : (MvPolynomial (σ × Fin (m + 1)) R)[X]) ^ (j : ℕ) := by
  simp [polyJetPoint, polyJetEval, polyJetAlgHom, Polynomial.aeval_def, Polynomial.eval₂_monomial]

/-- The `k`-th coefficient of the universal polynomial jet of `f`. -/
def polyJet (f : MvPolynomial σ R) (m k : ℕ) : MvPolynomial (σ × Fin (m + 1)) R :=
  (polyJetPolynomial f m).coeff k

@[simp]
theorem polyJetPolynomial_C (r : R) (m : ℕ) :
    polyJetPolynomial (σ := σ) (MvPolynomial.C r) m =
      Polynomial.C (MvPolynomial.C r) := by
  simp [polyJetPolynomial, polyJetAlgHom]

@[simp]
theorem polyJetPolynomial_X (i : σ) (m : ℕ) :
    polyJetPolynomial (MvPolynomial.X (R := R) i) m =
      ∑ j : Fin (m + 1), Polynomial.monomial (j : ℕ) (MvPolynomial.X (i, j)) := by
  simp [polyJetPolynomial, polyJetAlgHom]

@[simp]
theorem polyJet_C (r : R) (m k : ℕ) :
    polyJet (σ := σ) (MvPolynomial.C r) m k =
      if k = 0 then (MvPolynomial.C r : MvPolynomial (σ × Fin (m + 1)) R) else 0 := by
  by_cases hk : k = 0 <;> simp [polyJet, hk, Polynomial.coeff_C]

@[simp]
theorem polyJet_zero (m k : ℕ) : polyJet (σ := σ) (0 : MvPolynomial σ R) m k = 0 := by
  -- Expose the substitution homomorphism hidden by `polyJet`'s coefficient definition.
  change (polyJetAlgHom (σ := σ) m (0 : MvPolynomial σ R)).coeff k = 0
  rw [map_zero]
  simp

@[simp]
theorem polyJet_one (m k : ℕ) :
    polyJet (σ := σ) (1 : MvPolynomial σ R) m k =
      if k = 0 then (1 : MvPolynomial (σ × Fin (m + 1)) R) else 0 := by
  -- Expose the substitution homomorphism hidden by `polyJet`'s coefficient definition.
  change (polyJetAlgHom (σ := σ) m (1 : MvPolynomial σ R)).coeff k = _
  rw [map_one]
  by_cases hk : k = 0 <;> simp [hk, Polynomial.coeff_one]

/-- Polynomial jets are additive. -/
theorem polyJet_add (f g : MvPolynomial σ R) (m k : ℕ) :
    polyJet (f + g) m k = polyJet f m k + polyJet g m k := by
  -- Expose the substitution homomorphism hidden by `polyJet`'s coefficient definition.
  change (polyJetAlgHom (σ := σ) m (f + g)).coeff k = _
  rw [map_add]
  rfl

/-- Polynomial jets satisfy the Hasse--Schmidt product rule. -/
theorem polyJet_mul (f g : MvPolynomial σ R) (m k : ℕ) :
    polyJet (f * g) m k =
      ∑ q ∈ Finset.antidiagonal k, polyJet f m q.1 * polyJet g m q.2 := by
  -- Expose the substitution homomorphism hidden by `polyJet`'s coefficient definition.
  change (polyJetAlgHom (σ := σ) m (f * g)).coeff k = _
  rw [map_mul, Polynomial.coeff_mul]
  rfl

/-- `polyJet` is the coefficient functional of `polyJetAlgHom`. -/
theorem polyJet_eq_coeff (f : MvPolynomial σ R) (m k : ℕ) :
    polyJet f m k = (polyJetAlgHom (σ := σ) m f).coeff k := by
  rfl

/-- The substitution map is compatible with multiplication before taking coefficients. -/
theorem polyJetPolynomial_mul (f g : MvPolynomial σ R) (m : ℕ) :
    polyJetPolynomial (f * g) m = polyJetPolynomial f m * polyJetPolynomial g m := by
  exact map_mul (polyJetAlgHom (σ := σ) m) f g

/-- The substitution map is compatible with addition before taking coefficients. -/
theorem polyJetPolynomial_add (f g : MvPolynomial σ R) (m : ℕ) :
    polyJetPolynomial (f + g) m = polyJetPolynomial f m + polyJetPolynomial g m := by
  exact map_add (polyJetAlgHom (σ := σ) m) f g

/-- The coordinate map from the jet algebra of affine space to the polynomial ring in its jet
coordinates.  It is classified by `polyJetPoint`. -/
def affineJetCoordinateMap (m : ℕ) :
    JetAlgebra R (MvPolynomial σ R) m →ₐ[R] MvPolynomial (σ × Fin (m + 1)) R :=
  (JetAlgebra.homEquiv R (MvPolynomial σ R) m
    (MvPolynomial (σ × Fin (m + 1)) R)).symm (polyJetPoint m)

/-- Coefficients below the truncation order recover the polynomial jet coordinates. -/
theorem coeff_polyJetPoint (f : MvPolynomial σ R) (m k : ℕ) (hk : k ≤ m) :
    (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1)) (polyJetPoint m f)).coeff k =
      polyJet f m k := by
  -- Unfold the two comparison maps to apply the canonical representative lemma.
  change (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1))
      ((Polynomial.aeval (AdjoinRoot.root (X ^ (m + 1) :
        (MvPolynomial (σ × Fin (m + 1)) R)[X]))) (polyJetAlgHom m f))).coeff k =
    (polyJetAlgHom m f).coeff k
  have h : Polynomial.aeval (AdjoinRoot.root (X ^ (m + 1) :
      (MvPolynomial (σ × Fin (m + 1)) R)[X])) (polyJetAlgHom m f) =
      AdjoinRoot.mk (X ^ (m + 1)) (polyJetAlgHom m f) := by
    symm
    exact AdjoinRoot.algHom_mk (AlgHom.id _ _) _
  rw [h, AdjoinRoot.coeff_modByMonicHom_mk_X_pow]
  simp [hk]

/-- The coordinate map sends `f⁽ᵏ⁾` to the coefficient of the substituted polynomial jet. -/
@[simp]
theorem affineJetCoordinateMap_jetCoord (f : MvPolynomial σ R) (m k : ℕ) (hk : k ≤ m) :
    affineJetCoordinateMap (σ := σ) m (jetCoord R m f k) = polyJet f m k := by
  rw [affineJetCoordinateMap, JetAlgebra.homEquiv_symm_apply_jetCoord]
  exact coeff_polyJetPoint f m k hk

end JetAlgebra
end TauCeti
