/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.Derivation.Basic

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
* `Derivation.Compatible.subRelative`: the difference of two compatible lifts of the same base
  derivation, viewed as a relative `R`-derivation of `S`.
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

/-- The difference of two compatible lifts of the same base derivation is a relative
`R`-derivation of `S`. -/
def Compatible.subRelative (P Q : Derivation.couple k R S) (h : P.val.2 = Q.val.2) :
    Derivation R S S :=
  (P.val.1 - Q.val.1).ofMapAlgebraMap (R := R) fun r ↦ by
    simp only [_root_.sub_apply]
    have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := Compatible.apply P r
    have hQ : Q.val.1 (algebraMap R S r) = algebraMap R S (Q.val.2 r) := Compatible.apply Q r
    rw [hP, hQ, h, sub_self]

/-- Evaluation of `Compatible.subRelative` on `s : S` is `P.val.1 s - Q.val.1 s`. -/
@[simp]
theorem Compatible.subRelative_apply (P Q : Derivation.couple k R S) (h : P.val.2 = Q.val.2)
    (s : S) :
    Compatible.subRelative P Q h s = P.val.1 s - Q.val.1 s := by
  simp [subRelative]

end Compatible

end Derivation
