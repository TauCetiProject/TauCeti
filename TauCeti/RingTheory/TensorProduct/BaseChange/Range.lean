/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.Algebra.Subalgebra.Basic

/-!
# Extension of scalars between the ranges of injective algebra homomorphisms

Let `S` be an algebra over a commutative semiring `R`. Let `φ : A → B` be an injective homomorphism
of `R`-algebras with range `P`, and `ψ : A' → B'` a homomorphism of `S`-algebras with range `P'`. A
homomorphism `κ : A → A'` of `R`-algebras then induces a homomorphism `P → P'`, which sends `φ x` to
`ψ (κ x)`. If `ψ` is injective and `κ` is an extension of scalars along `R → S`, then so is
`P → P'`.

## Main definitions and results

* `AlgHom.mapOfRangeEq`: the homomorphism `P → P'` induced by `κ`.
* `AlgHom.coe_mapOfRangeEq_eq`: a map on `P` that sends `φ x` to `ψ (κ x)` for all `x` agrees with
  it.
* `IsBaseChange.mapOfRangeEq`: if `ψ` is injective and `κ` is an extension of scalars, then so is
  `P → P'`.
-/

public section

variable {R S A B A' B' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring A'] [Algebra S A'] [Algebra R A'] [IsScalarTower R S A']
  [Semiring B'] [Algebra S B'] [Algebra R B'] [IsScalarTower R S B']
  {κ : A →ₐ[R] A'} {φ : A →ₐ[R] B} {ψ : A' →ₐ[S] B'} {P : Subalgebra R B} {P' : Subalgebra S B'}

namespace AlgHom

variable (κ) in
/-- Let `φ : A → B` be an injective homomorphism of `R`-algebras with range `P`, and `ψ : A' → B'` a
homomorphism of algebras over an `R`-algebra `S`, with range `P'`. This is the homomorphism `P → P'`
of `R`-algebras induced by a homomorphism `κ : A → A'`. It sends `φ x` to `ψ (κ x)`. -/
noncomputable def mapOfRangeEq (hφ : Function.Injective φ) (hP : φ.range = P)
    (hP' : ψ.range = P') : P →ₐ[R] P' :=
  ((ψ.codRestrict P' fun x => hP'.le (ψ.mem_range_self x)).restrictScalars R).comp
    (κ.comp (φ.equivOfRangeEq hφ hP).symm.toAlgHom)

variable (hφ : Function.Injective φ) (hP : φ.range = P) (hP' : ψ.range = P')

@[simp]
theorem coe_mapOfRangeEq_equivOfRangeEq (x : A) :
    (κ.mapOfRangeEq hφ hP hP' (φ.equivOfRangeEq hφ hP x) : B') = ψ (κ x) := by
  simp [mapOfRangeEq]

/-- The homomorphism `P → P'` induced by `κ` sends `φ x` to `ψ (κ x)`. -/
@[simp]
theorem coe_mapOfRangeEq_apply (x : A) (hx : φ x ∈ P) :
    (κ.mapOfRangeEq hφ hP hP' ⟨φ x, hx⟩ : B') = ψ (κ x) := by
  have h : φ.equivOfRangeEq hφ hP x = ⟨φ x, hx⟩ :=
    Subtype.ext (φ.coe_equivOfRangeEq_apply hφ hP x)
  rw [← h, coe_mapOfRangeEq_equivOfRangeEq]

/-- A map on `P` that sends `φ x` to `ψ (κ x)` for all `x` agrees with the homomorphism `P → P'`
induced by `κ`. -/
theorem coe_mapOfRangeEq_eq {g : P → B'} (hg : ∀ x (hx : φ x ∈ P), g ⟨φ x, hx⟩ = ψ (κ x))
    (y : P) :
    (κ.mapOfRangeEq hφ hP hP' y : B') = g y := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl⟩ := φ.mem_range.1 (hP.ge hy)
  rw [coe_mapOfRangeEq_apply, hg]

end AlgHom

/-- If `κ : A → A'` is an extension of scalars along `R → S`, then so is the homomorphism `P → P'`
which it induces between the ranges of injective homomorphisms `φ : A → B` over `R` and
`ψ : A' → B'` over `S`. -/
theorem IsBaseChange.mapOfRangeEq (h : IsBaseChange S κ.toLinearMap) (hφ : Function.Injective φ)
    (hP : φ.range = P) (hψ : Function.Injective ψ) (hP' : ψ.range = P') :
    IsBaseChange S (κ.mapOfRangeEq hφ hP hP').toLinearMap := by
  refine (IsBaseChange.iff_of_equiv_comm (φ.equivOfRangeEq hφ hP).toLinearEquiv
    (ψ.equivOfRangeEq hψ hP').toLinearEquiv (LinearMap.ext fun x => Subtype.ext ?_)).1 h
  simp
