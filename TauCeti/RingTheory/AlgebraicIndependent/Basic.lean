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
(`TauCeti.algebraicIndependent_iff_linearIndependent_monomial`). Hence criteria for linear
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
* `AlgebraicIndependent.extend_scalars_of_semilinear_eq`: extension of scalars for families fixed by
  a semilinear endomorphism.
* `AlgebraicIndependent.linearIndependent_row`: algebraic independence of `i ↦ ∑ j, C i j • x j`
  implies `LinearIndependent R C.row`.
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
  refine h.extend_scalars_of_semilinear_eq hσ P .id Function.injective_id fun d ↦ ?_
  simp [P, Finsupp.prod, hx]

end AlgebraicIndependent
