/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.Poisson.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Derivation

/-!
# Poisson brackets on polynomial algebras

A biderivation of a polynomial algebra `R[Xᵢ]` is determined by the polynomials `Pᵢⱼ = {Xᵢ, Xⱼ}`,
which can be chosen freely. It is a Poisson bracket exactly when `P` is alternating and the Jacobi
identity holds on the variables, and then `{f, g} = ∑ᵢⱼ Pᵢⱼ ∂ᵢf ∂ⱼg`. In two variables the Jacobi
identity is automatic, so every polynomial `h` gives a Poisson bracket with `{X₀, X₁} = h`.

## Main definitions

* `TauCeti.PoissonBracket.mvPolynomial`: the Poisson bracket with prescribed values on the
  variables.
* `TauCeti.PoissonBracket.plane h`: the Poisson bracket on `R[X₀, X₁]` with `{X₀, X₁} = h`.

## Main results

* `TauCeti.PoissonBracket.apply_apply_eq_sum_vars_pderiv`: the formula
  `{f, g} = ∑ᵢⱼ ∂ᵢf ∂ⱼg {Xᵢ, Xⱼ}`, summed over the variables of `f` and of `g`. In finitely many
  variables, `TauCeti.PoissonBracket.apply_apply_eq_sum_pderiv` sums over all of them.
* `TauCeti.PoissonBracket.ext_mvPolynomial`: a Poisson bracket on a polynomial algebra is
  determined by its values on the variables.
* `TauCeti.PoissonBracket.plane_apply`: `{f, g} = h (∂₀f ∂₁g - ∂₁f ∂₀g)` for `plane h`.
* `TauCeti.PoissonBracket.eq_plane`: every Poisson bracket in two variables is of this form.
-/

public section

open MvPolynomial

namespace TauCeti.PoissonBracket

variable {R σ : Type*} [CommRing R]

/-- Poisson brackets on a polynomial algebra that agree on the variables are equal. -/
theorem ext_mvPolynomial {π ρ : PoissonBracket R (MvPolynomial σ R)}
    (h : ∀ i j, π (X i) (X j) = ρ (X i) (X j)) : π = ρ :=
  ext_of_adjoin_eq_top adjoin_range_X (by simpa using h)

section Prescribed

variable (P : σ → σ → MvPolynomial σ R)

variable (hself : ∀ i, P i i = 0) (hskew : ∀ i j, P i j + P j i = 0)
  (hjacobi : ∀ i j k, mkDerivation R (P i) (P j k) + mkDerivation R (P j) (P k i) +
    mkDerivation R (P k) (P i j) = 0)

/-- The Poisson bracket on `MvPolynomial σ R` with `{Xᵢ, Xⱼ} = Pᵢⱼ`, for an alternating matrix `P`
of polynomials satisfying the Jacobi identity on the variables. The derivation
`mkDerivation R (P i)` is the Hamiltonian derivation of `Xᵢ`. -/
noncomputable def mvPolynomial : PoissonBracket R (MvPolynomial σ R) :=
  ofAdjoinEqTop (mkBiderivation R P) adjoin_range_X (by simpa using hself) (by simpa using hskew)
    (by simpa using hjacobi)

/-- The Hamiltonian derivation of a variable. -/
@[simp]
theorem mvPolynomial_X (i : σ) :
    mvPolynomial P hself hskew hjacobi (X i) = mkDerivation R (P i) :=
  (ofAdjoinEqTop_apply ..).trans (mkBiderivation_X P i)

/-- The bracket of two variables is the prescribed polynomial. -/
theorem mvPolynomial_X_X (i j : σ) :
    mvPolynomial P hself hskew hjacobi (X i) (X j) = P i j := by simp

end Prescribed

/-- Constant polynomials have zero Hamiltonian derivation. -/
@[simp]
theorem map_C (π : PoissonBracket R (MvPolynomial σ R)) (r : R) : π (C r) = 0 :=
  derivation_C π.toDerivation r

/-- The Hamiltonian derivation of `f` is `∑ᵢ ∂ᵢf • {Xᵢ, ·}`, summed over the variables of `f`. -/
theorem apply_eq_sum_vars_pderiv_smul (π : PoissonBracket R (MvPolynomial σ R))
    (f : MvPolynomial σ R) : π f = ∑ i ∈ f.vars, pderiv i f • π (X i) :=
  derivation_apply_eq_sum_vars π.toDerivation f

/-- A Poisson bracket on a polynomial algebra is `{f, g} = ∑ᵢⱼ ∂ᵢf ∂ⱼg {Xᵢ, Xⱼ}`, summed over the
variables `Xᵢ` of `f` and `Xⱼ` of `g`. -/
theorem apply_apply_eq_sum_vars_pderiv (π : PoissonBracket R (MvPolynomial σ R))
    (f g : MvPolynomial σ R) :
    π f g = ∑ i ∈ f.vars, ∑ j ∈ g.vars, pderiv i f * pderiv j g * π (X i) (X j) := by
  rw [apply_eq_sum_vars_pderiv_smul]
  simp [derivation_apply_eq_sum_vars (π (X _)) g, Finset.mul_sum, mul_assoc]

/-- In finitely many variables the Hamiltonian derivation of `f` is `∑ᵢ ∂ᵢf • {Xᵢ, ·}`, summed over
all variables. -/
theorem apply_eq_sum_pderiv_smul [Fintype σ] (π : PoissonBracket R (MvPolynomial σ R))
    (f : MvPolynomial σ R) : π f = ∑ i, pderiv i f • π (X i) :=
  derivation_apply_eq_sum π.toDerivation f

/-- A Poisson bracket on a polynomial algebra in finitely many variables is
`{f, g} = ∑ᵢⱼ ∂ᵢf ∂ⱼg {Xᵢ, Xⱼ}`. -/
theorem apply_apply_eq_sum_pderiv [Fintype σ] (π : PoissonBracket R (MvPolynomial σ R))
    (f g : MvPolynomial σ R) :
    π f g = ∑ i, ∑ j, pderiv i f * pderiv j g * π (X i) (X j) := by
  rw [apply_eq_sum_pderiv_smul]
  simp [derivation_apply_eq_sum (π (X _)) g, Finset.mul_sum, mul_assoc]

/-! ### Two variables -/

section Plane

variable (h : MvPolynomial (Fin 2) R)

/-- The Poisson bracket on `R[X₀, X₁]` with `{X₀, X₁} = h`, for an arbitrary polynomial `h`. -/
noncomputable def plane : PoissonBracket R (MvPolynomial (Fin 2) R) :=
  mvPolynomial ![![0, h], ![-h, 0]] (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two])
    (by simp [Fin.forall_fin_two])

@[simp]
theorem plane_X_zero_X_one : plane h (X 0) (X 1) = h := by simp [plane]

@[simp]
theorem plane_X_one_X_zero : plane h (X 1) (X 0) = -h := by simp [plane]

/-- The formula `{f, g} = h (∂₀f ∂₁g - ∂₁f ∂₀g)` for the bracket with `{X₀, X₁} = h`. -/
theorem plane_apply (f g : MvPolynomial (Fin 2) R) :
    plane h f g = h * (pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g) := by
  rw [apply_apply_eq_sum_pderiv]
  simp [Fin.sum_univ_two]
  ring

/-- Every Poisson bracket in two variables is determined by `{X₀, X₁}`. -/
theorem eq_plane (π : PoissonBracket R (MvPolynomial (Fin 2) R)) : π = plane (π (X 0) (X 1)) :=
  ext_mvPolynomial (by simp [Fin.forall_fin_two, π.apply_skew])

end Plane

end TauCeti.PoissonBracket
