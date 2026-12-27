/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Flow
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.RingTheory.Derivation.LocallyNilpotent
import TauCeti.RingTheory.MvPolynomial.Derivation

/-!
# Line derivations of multivariate polynomials

For a direction `u : σ → R`, the line derivation (directional derivative)
`MvPolynomial.lineDerivation u = ∑ᵢ uᵢ ∂/∂Xᵢ` is the derivation of `MvPolynomial σ R` sending
each variable `Xᵢ` to the constant `uᵢ`. It is locally nilpotent, and over a `ℚ`-algebra its
polynomial flow at `t` is the Taylor shift `p ↦ p(X + t u)` along the line through `u`.

## Main definitions

* `MvPolynomial.lineDerivation u`: the derivative `∑ᵢ uᵢ ∂/∂Xᵢ` in the direction `u`.
* `MvPolynomial.lineDerivationₗ`: the map `u ↦ ∂_u`, bundled as a linear map.

## Main results

* `MvPolynomial.exists_iterate_lineDerivation_eq_zero`: directional derivatives are locally
  nilpotent.
* `MvPolynomial.taylorExpAt_lineDerivation`: the polynomial flow of `∂_u` at `t` is the Taylor
  shift `MvPolynomial.taylor (t • u)`.
-/

public section

namespace MvPolynomial

open Finset

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The directional derivative `∂_u = ∑ᵢ uᵢ ∂/∂Xᵢ` in the direction `u`: the derivation sending
each variable `Xᵢ` to the constant `uᵢ`. -/
noncomputable def lineDerivation (u : σ → R) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkDerivation R fun i ↦ C (u i)

/-- The directional derivative sends each variable `Xᵢ` to the constant `uᵢ`. -/
@[simp]
theorem lineDerivation_X (u : σ → R) (i : σ) :
    lineDerivation u (X i : MvPolynomial σ R) = C (u i) :=
  mkDerivation_X R _ i

/-- For finitely many variables, `∂_u` is the sum `∑ᵢ uᵢ ∂/∂Xᵢ` of partial derivatives. -/
theorem lineDerivation_apply [Fintype σ] (u : σ → R) (p : MvPolynomial σ R) :
    lineDerivation u p = ∑ i, u i • pderiv i p := by
  classical
  have h : lineDerivation u = ∑ i, u i • pderiv i :=
    derivation_ext fun j ↦ by simp [pderiv_X, Pi.single_apply, smul_eq_C_mul]
  simp [h]

/-- The derivative in the zero direction vanishes. -/
@[simp]
theorem lineDerivation_zero : lineDerivation (0 : σ → R) = 0 :=
  derivation_ext fun i ↦ by simp

/-- The directional derivative `u ↦ ∂_u`, bundled as a linear map in the direction `u`. -/
noncomputable def lineDerivationₗ :
    (σ → R) →ₗ[R] Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  (mkDerivationEquiv R).toLinearMap ∘ₗ (Algebra.linearMap R (MvPolynomial σ R)).compLeft σ

@[simp]
theorem lineDerivationₗ_apply (u : σ → R) : lineDerivationₗ u = lineDerivation u :=
  derivation_ext fun i ↦ by simp [lineDerivationₗ, mkDerivationEquiv_apply]

@[simp]
theorem lineDerivation_add (u v : σ → R) :
    lineDerivation (u + v) = lineDerivation u + lineDerivation v :=
  map_add lineDerivationₗ u v

@[simp]
theorem lineDerivation_smul (c : R) (u : σ → R) :
    lineDerivation (c • u) = c • lineDerivation u :=
  map_smul lineDerivationₗ c u

/-- The derivative in the direction of a basis vector is the partial derivative. -/
@[simp]
theorem lineDerivation_single [DecidableEq σ] (i : σ) :
    lineDerivation (Pi.single i 1) = pderiv (R := R) i :=
  derivation_ext fun j ↦ by simp [pderiv_X, Pi.single_apply, apply_ite C]

/-- Directional derivatives are locally nilpotent. -/
theorem exists_iterate_lineDerivation_eq_zero (u : σ → R) (p : MvPolynomial σ R) :
    ∃ k, (lineDerivation u)^[k] p = 0 := by
  refine (lineDerivation u).exists_iterate_eq_zero_of_adjoin_eq_top (adjoin_range_X (R := R))
    ?_ p
  rintro _ ⟨i, rfl⟩
  exact ⟨2, by simp⟩

end CommSemiring

/-- **The flow of a directional derivative.** Over a `ℚ`-algebra, the polynomial flow at `t` of
the directional derivative `∂_u` is the Taylor shift `p ↦ p(X + t u)`. -/
theorem taylorExpAt_lineDerivation [CommRing R] [Algebra ℚ R] (u : σ → R) (t : R) :
    (lineDerivation u).taylorExpAt (exists_iterate_lineDerivation_eq_zero u) t =
      taylor (t • u) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [Derivation.taylorExpAt_apply_eq_sum _ _ t (n := 2)
    (by rw [Function.iterate_succ_apply, Function.iterate_one, lineDerivation_X,
      derivation_C])]
  simp [sum_range_succ, smul_eq_C_mul]

end MvPolynomial
