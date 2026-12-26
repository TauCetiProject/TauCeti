/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.Algebra.Subalgebra.Range

/-!
# Extension of scalars between the ranges of injective algebra homomorphisms

Let `S` be an algebra over a commutative semiring `R`. Let `φ : A → B` be an injective homomorphism
of `R`-algebras with range `P`, and `ψ : A' → B'` a homomorphism of `S`-algebras with range `P'`. A
homomorphism `κ : A → A'` of `R`-algebras then induces a homomorphism `P → P'`, which sends `φ x` to
`ψ (κ x)` (`AlgHom.mapOfRangeEq`). If `ψ` is injective and `κ` is an extension of scalars along
`R → S`, then so is `P → P'`.

## Main results

* `IsBaseChange.mapOfRangeEq`: if `ψ` is injective and `κ` is an extension of scalars, then so is
  `P → P'`.
-/

public section

variable {R S A B A' B' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring A'] [Algebra S A'] [Algebra R A'] [IsScalarTower R S A']
  [Semiring B'] [Algebra S B'] [Algebra R B'] [IsScalarTower R S B']
  {κ : A →ₐ[R] A'} {φ : A →ₐ[R] B} {ψ : A' →ₐ[S] B'} {P : Subalgebra R B} {P' : Subalgebra S B'}

/-- If `κ : A → A'` is an extension of scalars along `R → S`, then so is the homomorphism `P → P'`
which it induces between the ranges of injective homomorphisms `φ : A → B` over `R` and
`ψ : A' → B'` over `S`. -/
theorem IsBaseChange.mapOfRangeEq (h : IsBaseChange S κ.toLinearMap) (hφ : Function.Injective φ)
    (hP : φ.range = P) (hψ : Function.Injective ψ) (hP' : ψ.range = P') :
    IsBaseChange S (κ.mapOfRangeEq hφ hP hP').toLinearMap := by
  refine (IsBaseChange.iff_of_equiv_comm (φ.equivOfRangeEq hφ hP).toLinearEquiv
    (ψ.equivOfRangeEq hψ hP').toLinearEquiv (LinearMap.ext fun x => Subtype.ext ?_)).1 h
  simp
