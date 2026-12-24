/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Matrix

/-!
# Monomials and linear combinations of algebraically independent families

The monomials in an algebraically independent family are linearly independent
(`AlgebraicIndependent.linearIndependent_prod_pow`).

If the linear combinations `i ↦ ∑ j, C i j • x j` formed from a matrix `C : Matrix ι κ R` in an
`R`-algebra `A` are algebraically independent over `R`, then the rows of `C` are `R`-linearly
independent (`AlgebraicIndependent.linearIndependent_row`).

## Main results

* `AlgebraicIndependent.linearIndependent_prod_pow`: the monomials in an algebraically independent
  family are linearly independent.
* `AlgebraicIndependent.linearIndependent_row`: algebraic independence of `i ↦ ∑ j, C i j • x j`
  implies `LinearIndependent R C.row`.

## Provenance

`AlgebraicIndependent.linearIndependent_prod_pow` is adapted from
`New.Variety.linearIndependent_prod_pow_of_algebraicIndependent` in
`src/Lib/General/Combinatorics.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC.
-/

public section

namespace AlgebraicIndependent

/-- The monomials `∏ i, x i ^ m i` in an algebraically independent family `x`, indexed by the
finitely supported exponents `m`, are linearly independent. -/
theorem linearIndependent_prod_pow {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {x : ι → A} (hx : AlgebraicIndependent R x) :
    LinearIndependent R fun m : ι →₀ ℕ ↦ m.prod fun i k ↦ x i ^ k := by
  have h := (MvPolynomial.basisMonomials ι R).linearIndependent.map_injOn
    (MvPolynomial.aeval x).toLinearMap hx.injOn
  simpa [Function.comp_def, MvPolynomial.aeval_monomial] using h

/-- If the linear combinations `i ↦ ∑ j, C i j • x j` in an `R`-algebra `A` are algebraically
independent over `R`, then the rows of `C` are `R`-linearly independent. -/
theorem linearIndependent_row {ι κ R A : Type*} [Fintype κ] [CommRing R] [CommRing A]
    [Algebra R A] {C : Matrix ι κ R} {x : κ → A}
    (hy : AlgebraicIndependent R fun i ↦ ∑ j, C i j • x j) :
    LinearIndependent R C.row :=
  hy.linearIndependent.row_of_sum_smul

end AlgebraicIndependent
