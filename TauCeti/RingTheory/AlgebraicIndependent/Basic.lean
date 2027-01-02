/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Matrix
import TauCeti.LinearAlgebra.LinearIndependent.Semilinear

/-!
# Algebraic independence and linear independence

A family is algebraically independent if and only if its monomials are linearly independent
(`TauCeti.algebraicIndependent_iff_linearIndependent_monomial`; the forward direction is also
available as `AlgebraicIndependent.linearIndependent_prod_pow`). Hence criteria for linear
independence give criteria for algebraic independence. For instance, if `σ` is an endomorphism of a
field `E` whose fixed elements lie in a subfield `F`, then a family in an `E`-algebra that is fixed
by a `σ`-semilinear ring endomorphism is algebraically independent over `E` as soon as it is so over
`F` (`AlgebraicIndependent.extend_scalars_of_semilinear_eq`).

If the linear combinations `i ↦ ∑ j, C i j • x j` formed from a matrix `C : Matrix ι κ R` in an
`R`-algebra `A` are algebraically independent over `R`, then the rows of `C` are `R`-linearly
independent (`AlgebraicIndependent.linearIndependent_row`).

## Main results

* `TauCeti.algebraicIndependent_iff_linearIndependent_monomial`: algebraic independence is linear
  independence of the monomials.
* `AlgebraicIndependent.linearIndependent_prod_pow`: the monomials in an algebraically independent
  family are linearly independent.
* `AlgebraicIndependent.units_smul`: rescaling by units preserves algebraic independence.
* `AlgebraicIndependent.extend_scalars_of_semilinear_eq`: extension of scalars for families fixed by
  a semilinear endomorphism.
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

/-- A family is algebraically independent if and only if its monomials are linearly independent. -/
theorem TauCeti.algebraicIndependent_iff_linearIndependent_monomial {ι R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {x : ι → A} : AlgebraicIndependent R x ↔
      LinearIndependent R fun d : ι →₀ ℕ ↦ d.prod fun i n ↦ x i ^ n := by
  have h : ⇑(MvPolynomial.aeval (R := R) x) =
      Finsupp.linearCombination R (fun d : ι →₀ ℕ ↦ d.prod fun i n ↦ x i ^ n) ∘
        (MvPolynomial.basisMonomials ι R).repr := by
    refine funext <| LinearMap.congr_fun (f := (MvPolynomial.aeval (R := R) x).toLinearMap)
      (g := Finsupp.linearCombination R _ ∘ₗ (MvPolynomial.basisMonomials ι R).repr.toLinearMap)
      ((MvPolynomial.basisMonomials ι R).ext fun d ↦ ?_)
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self]
    simp [MvPolynomial.aeval_monomial]
  rw [algebraicIndependent_iff_injective_aeval, h, EquivLike.injective_comp, LinearIndependent]

namespace AlgebraicIndependent

/-- The monomials `∏ i, x i ^ m i` in an algebraically independent family `x`, indexed by the
finitely supported exponents `m`, are linearly independent. -/
theorem linearIndependent_prod_pow {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {x : ι → A} (hx : AlgebraicIndependent R x) :
    LinearIndependent R fun m : ι →₀ ℕ ↦ m.prod fun i k ↦ x i ^ k := by
  have h := (MvPolynomial.basisMonomials ι R).linearIndependent.map_injOn
    (MvPolynomial.aeval x).toLinearMap hx.injOn
  simpa [Function.comp_def, MvPolynomial.aeval_monomial] using h

/-- Rescaling the members of a family by units preserves algebraic independence. -/
theorem units_smul {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {x : ι → A}
    (hx : AlgebraicIndependent R x) (w : ι → Rˣ) : AlgebraicIndependent R (w • x) := by
  rw [TauCeti.algebraicIndependent_iff_linearIndependent_monomial]
  convert hx.linearIndependent_prod_pow.units_smul fun m ↦ m.prod fun i k ↦ w i ^ k using 1
  ext m
  simp [Finsupp.prod, smul_pow, Finset.prod_smul]

/-- If the linear combinations `i ↦ ∑ j, C i j • x j` in an `R`-algebra `A` are algebraically
independent over `R`, then the rows of `C` are `R`-linearly independent. -/
theorem linearIndependent_row {ι κ R A : Type*} [Fintype κ] [CommRing R] [CommRing A]
    [Algebra R A] {C : Matrix ι κ R} {x : κ → A}
    (hy : AlgebraicIndependent R fun i ↦ ∑ j, C i j • x j) :
    LinearIndependent R C.row :=
  hy.linearIndependent.row_of_sum_smul

/-- **Extension of scalars for fixed families.** Let `E` be a field over `F` with an endomorphism
`σ` whose fixed elements lie in `F`, and let `ψ` be a `σ`-semilinear ring endomorphism of an
`E`-algebra `A`. If a family of elements fixed by `ψ` is algebraically independent over `F`, then it
is algebraically independent over `E`. -/
theorem extend_scalars_of_semilinear_eq {F E A ι : Type*} [CommRing F] [Field E] [Algebra F E]
    [CommRing A] [Algebra F A] [Algebra E A] [IsScalarTower F E A] {σ : E →+* E}
    (hσ : ∀ x, σ x = x → x ∈ (algebraMap F E).range) {ψ : A →+* A}
    (hψ : ∀ c, ψ (algebraMap E A c) = algebraMap E A (σ c)) {x : ι → A} (hx : ∀ i, ψ (x i) = x i)
    (h : AlgebraicIndependent F x) : AlgebraicIndependent E x := by
  rw [TauCeti.algebraicIndependent_iff_linearIndependent_monomial] at h ⊢
  let P : A →ₛₗ[σ] A :=
    { toFun := ψ, map_add' := map_add ψ, map_smul' := fun c a ↦ by simp [Algebra.smul_def, hψ] }
  refine h.extend_scalars_of_semilinear_eq
    (fun x hx ↦ (hσ x hx).imp fun a ha ↦ (Algebra.algebraMap_eq_smul_one a).symm.trans ha)
    P .id Function.injective_id fun d ↦ ?_
  simp [P, Finsupp.prod, hx]

end AlgebraicIndependent
