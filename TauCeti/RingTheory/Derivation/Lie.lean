/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie

/-!
# Derivations as a Lie subalgebra of linear endomorphisms

The bracket of two `R`-derivations of a commutative `R`-algebra `A` is the commutator of their
underlying endomorphisms (`Derivation.commutator_coe_linear_map`). This file packages the
inclusion `Derivation R A A → Module.End R A` as an injective morphism of Lie algebras, where
`Module.End R A` is bracketed by its ring commutator. It is the analogue for derivations of
Mathlib's `LieDerivation.toLinearMapLieHom`, and it moves identities between brackets of
derivations and powers in the associative algebra `Module.End R A`.

## Main declarations

* `Derivation.toLinearMapLieHom`: the inclusion of derivations into linear endomorphisms, as a
  morphism of Lie algebras.
* `Derivation.toLinearMapLieHom_injective`: this morphism is injective.
* `Derivation.lie_smul_smul`: the bracket `⁅a • D, b • D⁆ = (a * D b - b * D a) • D`.
* `Derivation.Compatible.smul`: scaling a compatible derivation pair `P : Derivation.couple k R S`
  by `r : R` to `(algebraMap R S r • P.val.1, r • P.val.2)`.
* `Derivation.Compatible.pullbackDiscrepancy`: the `R`-derivation `S → T` measuring the
  discrepancy between two compatible lifts of the same base derivation along `S → T`.
-/

public section

namespace Derivation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section

variable (R A)

/-- The inclusion of derivations into `R`-linear endomorphisms, as a morphism of Lie algebras for
the commutator bracket of `Module.End R A`. -/
def toLinearMapLieHom : Derivation R A A →ₗ⁅R⁆ Module.End R A where
  toFun D := D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := commutator_coe_linear_map

end

/-- `toLinearMapLieHom` sends a derivation to its underlying endomorphism. -/
@[simp]
theorem toLinearMapLieHom_apply (D : Derivation R A A) :
    toLinearMapLieHom R A D = (D : Module.End R A) :=
  (rfl)

/-- A derivation is determined by its underlying endomorphism. -/
theorem toLinearMapLieHom_injective : Function.Injective (toLinearMapLieHom R A) :=
  fun _ _ h ↦ ext fun a ↦ by simpa using LinearMap.congr_fun h a

/-- The Lie bracket of two scalar multiples `a • D` and `b • D` of a derivation `D` is
`(a * D b - b * D a) • D`. -/
theorem lie_smul_smul (D : Derivation R A A) (a b : A) :
    ⁅a • D, b • D⁆ = (a * D b - b * D a) • D := by
  ext c
  simp only [commutator_apply, smul_apply, smul_eq_mul, leibniz]
  ring

section Compatible

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- Scaling a compatible derivation pair `P : Derivation.couple k R S` by `r : R` multiplies the
upper derivation by `algebraMap R S r` and the base derivation by `r`. -/
def Compatible.smul (r : R) (P : Derivation.couple k R S) : Derivation.couple k R S :=
  Compatible.mk (algebraMap R S r • P.val.1) (r • P.val.2) <| funext fun x ↦ by
    simp only [Function.comp_apply, Algebra.ofId_apply, _root_.smul_apply, smul_eq_mul, map_mul]
    have hP : P.val.1 (algebraMap R S x) = algebraMap R S (P.val.2 x) := Compatible.apply P x
    rw [hP]

/-- The upper derivation of `Compatible.smul r P` is `algebraMap R S r • P.val.1`. -/
@[simp]
theorem Compatible.smul_fst (r : R) (P : Derivation.couple k R S) :
    (Compatible.smul r P).val.1 = algebraMap R S r • P.val.1 :=
  (rfl)

/-- The base derivation of `Compatible.smul r P` is `r • P.val.2`. -/
@[simp]
theorem Compatible.smul_snd (r : R) (P : Derivation.couple k R S) :
    (Compatible.smul r P).val.2 = r • P.val.2 :=
  (rfl)

end Compatible

section PullbackDiscrepancy

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [IsScalarTower k R T]

/-- For a tower `k → R → S → T` and compatible lifts `P : Derivation.couple k R S`,
`Q : Derivation.couple k R T` of the same base derivation (`P.val.2 = Q.val.2`), the discrepancy
`s ↦ algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s)` is an `R`-derivation `S → T`. -/
def Compatible.pullbackDiscrepancy (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) :
    Derivation R S T where
  toFun s := algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s)
  map_add' s₁ s₂ := by
    simp only [map_add]
    abel
  map_smul' r s := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S T,
      P.val.1.leibniz, Q.val.1.leibniz, map_add, Algebra.algebraMap_self]
    have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := Compatible.apply P r
    have hQ : Q.val.1 (algebraMap R T r) = algebraMap R T (Q.val.2 r) := Compatible.apply Q r
    rw [hP, hQ, ← IsScalarTower.algebraMap_apply R S T, h]
    ring
  map_one_eq_zero' := by simp
  leibniz' s₁ s₂ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, P.val.1.leibniz, Q.val.1.leibniz, map_add,
      smul_eq_mul, Algebra.smul_def]
    ring

/-- Evaluation of `Compatible.pullbackDiscrepancy` on `s : S`. -/
@[simp]
theorem Compatible.pullbackDiscrepancy_apply (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (s : S) :
    Compatible.pullbackDiscrepancy P Q h s =
      algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s) :=
  (rfl)

end PullbackDiscrepancy

end Derivation
