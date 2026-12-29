/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Ideal
public import TauCeti.Algebra.Lie.Derivation.Action
public import TauCeti.RingTheory.Poisson.Basic

/-!
# The Lie algebra of a Poisson bracket

A Poisson bracket `π` on a commutative `R`-algebra `A` makes `A` a Lie algebra over `R`, with
bracket `⁅a, b⁆ = {a, b}`: the bracket is bilinear and alternating, and the Jacobi identity is the
Leibniz rule `{a, {b, c}} = {{a, b}, c} + {b, {a, c}}`. Since one algebra can carry several Poisson
brackets, this Lie algebra lives on the type synonym `TauCeti.PoissonBracket.Lie π`, identified
with `A` by the `R`-linear equivalence `TauCeti.PoissonBracket.toLie`. The synonym keeps the
product of `A`, which `toLie` preserves, and the bracket acts by derivations of it
(`TauCeti.IsDerivationAction`): `π.Lie` is a Poisson algebra.

The Hamiltonian map `a ↦ {a, ·}` is then a Lie algebra homomorphism into the derivations of `A`
(`TauCeti.PoissonBracket.hamiltonianLieHom`). Its kernel consists of the Casimir elements, those
with `{a, ·} = 0`, and it is the centre of the Lie algebra
(`TauCeti.PoissonBracket.ker_hamiltonianLieHom`).

## Main definitions

* `TauCeti.PoissonBracket.Lie π`: `A` with the Lie algebra structure of `π`, with the instances
  `CommRing`, `Algebra R`, `LieRing`, `LieAlgebra R` and, for the Leibniz rule,
  `TauCeti.IsDerivationAction`.
* `TauCeti.PoissonBracket.toLie`: the identification `A ≃ₗ[R] π.Lie`.
* `TauCeti.PoissonBracket.hamiltonianLieHom`: the Lie algebra homomorphism `a ↦ {a, ·}` from
  `π.Lie` to `Derivation R A A`.

## Main results

* `TauCeti.PoissonBracket.toLie_lie_toLie`: `⁅a, b⁆ = {a, b}`.
* `TauCeti.PoissonBracket.toLie_mul_toLie` and `TauCeti.PoissonBracket.toLie_one`: `toLie`
  preserves the product and the unit.
* `TauCeti.PoissonBracket.toLie_mem_center_iff`: the centre of `π.Lie` consists of the Casimir
  elements.
* `TauCeti.PoissonBracket.ker_hamiltonianLieHom`: the kernel of the Hamiltonian map is the centre.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Chapter 1.
-/

public section

namespace TauCeti.PoissonBracket

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The **Lie algebra of a Poisson bracket** `π` on `A`: a type synonym of `A` whose Lie bracket
is `⁅a, b⁆ = π a b = {a, b}`. The identification with `A` is `TauCeti.PoissonBracket.toLie`. -/
-- `@[expose]` is mandated by the compiler for a type synonym carrying computable instances under
-- the module system: without it, the instances and `toLie` below are rejected because their
-- locally inferred compilation type differs from the type that would be inferred in other
-- modules. Consumers should still go through `toLie` rather than through the body.
@[expose] def Lie (_π : PoissonBracket R A) : Type _ := A

variable (π : PoissonBracket R A)

-- `π.Lie` keeps the product of `A`. Mathlib's commutator bracket `Ring.instBracket` has priority
-- 100, so `⁅x, y⁆` on `π.Lie` is still the bracket of the `LieRing` instance below; the `rfl`
-- proof of `toLie_lie_toLie` checks this.
instance : CommRing π.Lie := inferInstanceAs (CommRing A)

instance : Algebra R π.Lie := inferInstanceAs (Algebra R A)

/-- The identification of `A` with the Lie algebra of the Poisson bracket `π`. -/
def toLie : A ≃ₗ[R] π.Lie := .refl R A

/-- The product of the Lie algebra of `π` is the product of `A`. -/
@[simp]
theorem toLie_mul_toLie (a b : A) : π.toLie a * π.toLie b = π.toLie (a * b) := (rfl)

/-- The product of the Lie algebra of `π`, read in `A`. -/
@[simp]
theorem toLie_symm_mul (x y : π.Lie) :
    π.toLie.symm (x * y) = π.toLie.symm x * π.toLie.symm y := (rfl)

/-- The unit of the Lie algebra of `π` is the unit of `A`. -/
@[simp]
theorem toLie_one : π.toLie 1 = 1 := (rfl)

/-- The unit of the Lie algebra of `π`, read in `A`. -/
@[simp]
theorem toLie_symm_one : π.toLie.symm 1 = 1 := (rfl)

instance : LieRing π.Lie where
  bracket x y := π.toLie (π (π.toLie.symm x) (π.toLie.symm y))
  add_lie x y z := by simp only [map_add, _root_.add_apply]
  lie_add x y z := by simp only [map_add]
  lie_self x := by simp only [apply_self, map_zero]
  leibniz_lie x y z := by
    simp only [LinearEquiv.symm_apply_apply, ← map_add, π.map_apply,
      Derivation.commutator_apply, sub_add_cancel]

/-- The bracket of the Lie algebra of `π` is the Poisson bracket: `⁅a, b⁆ = {a, b}`. -/
@[simp]
theorem toLie_lie_toLie (a b : A) : ⁅π.toLie a, π.toLie b⁆ = π.toLie (π a b) := (rfl)

/-- The bracket of the Lie algebra of `π`, read in `A`. -/
@[simp]
theorem toLie_symm_lie (x y : π.Lie) :
    π.toLie.symm ⁅x, y⁆ = π (π.toLie.symm x) (π.toLie.symm y) := (rfl)

instance : LieAlgebra R π.Lie where
  lie_smul r x y := π.toLie.symm.injective <| by
    rw [toLie_symm_lie, LinearEquiv.map_smul, Derivation.map_smul, LinearEquiv.map_smul,
      toLie_symm_lie]

/-- **The Leibniz rule.** The bracket of the Lie algebra of `π` acts by derivations of its product,
`⁅x, a * b⁆ = a * ⁅x, b⁆ + ⁅x, a⁆ * b`, so `π.Lie` is a Poisson algebra. -/
instance : IsDerivationAction π.Lie π.Lie where
  lie_mul x a b := π.toLie.symm.injective <| by
    simp [smul_eq_mul, mul_comm]

/-- The **Hamiltonian homomorphism** of a Poisson bracket: the map `a ↦ {a, ·}` from the Lie
algebra of `π` to the derivations of `A` is a Lie algebra homomorphism, by the Jacobi identity
`{{a, b}, ·} = ⁅{a, ·}, {b, ·}⁆`. -/
def hamiltonianLieHom : π.Lie →ₗ⁅R⁆ Derivation R A A where
  toFun x := π (π.toLie.symm x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by simp only [map_smul, RingHom.id_apply]
  map_lie' {x y} := by rw [toLie_symm_lie, π.map_apply]

/-- The Hamiltonian homomorphism sends `a` to the Hamiltonian derivation `{a, ·}`. -/
@[simp]
theorem hamiltonianLieHom_toLie (a : A) : π.hamiltonianLieHom (π.toLie a) = π a := (rfl)

/-- An element of the Lie algebra of `π` is central exactly when it is a **Casimir element**: its
Poisson bracket with every element vanishes. -/
theorem toLie_mem_center_iff {a : A} :
    π.toLie a ∈ LieAlgebra.center R π.Lie ↔ ∀ b, π a b = 0 := by
  rw [LieModule.mem_maxTrivSubmodule, π.toLie.symm.surjective.forall]
  refine forall_congr' fun b ↦ ?_
  rw [← π.apply_skew, neg_eq_zero, ← π.toLie.injective.eq_iff, map_zero, ← toLie_lie_toLie,
    LinearEquiv.apply_symm_apply]

/-- The kernel of the Hamiltonian homomorphism is the centre of the Lie algebra of `π`: an element
has zero Hamiltonian derivation exactly when it Poisson-commutes with everything. -/
theorem ker_hamiltonianLieHom : π.hamiltonianLieHom.ker = LieAlgebra.center R π.Lie := by
  ext x
  obtain ⟨a, rfl⟩ := π.toLie.surjective x
  rw [LieHom.mem_ker, hamiltonianLieHom_toLie, toLie_mem_center_iff]
  exact ⟨fun h b ↦ by rw [h, _root_.zero_apply], fun h ↦ Derivation.ext fun b ↦ by
    rw [h, _root_.zero_apply]⟩

end TauCeti.PoissonBracket
