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
derivations and powers in the associative algebra `Module.End R A`. In the same algebra of
endomorphisms of an `A`-module, an operator satisfying the Leibniz rule along a derivation `D`
has iterated commutators with multiplication by `c` equal to multiplication by the iterates of `D`
at `c`, in any characteristic.

The file also treats compatible pairs of derivations, the elements of `Derivation.couple k R S`:
a derivation of `S` together with a derivation of `R` that it lifts. Such pairs can be scaled by
elements of `R`, and two lifts of the same derivation of `R` differ by a relative derivation, that
is, an `R`-derivation of `S`.

## Main declarations

* `Derivation.ad_pow_apply_smul_one_of_leibniz`: if an operator `X` on an `A`-module satisfies the
  Leibniz rule along `D`, then `(ad X) ^ n` sends multiplication by `c` to multiplication by
  `D^[n] c`.
* `Derivation.toLinearMapLieHom`: the inclusion of derivations into linear endomorphisms, as a
  morphism of Lie algebras.
* `Derivation.toLinearMapLieHom_injective`: this morphism is injective.
* `Derivation.lie_smul_smul`: the bracket `⁅a • D, b • D⁆ = (a * D b - b * D a) • D`.
* `Derivation.Compatible.iterate_apply`: iterates of a compatible derivation pair intertwine
  `algebraMap R S`.
* `Derivation.Compatible.smul`: scaling a compatible derivation pair `P : Derivation.couple k R S`
  by `r : R` to `(algebraMap R S r • P.val.1, r • P.val.2)`.
* `Derivation.Compatible.apply_algebraMap_eq`: two compatible lifts of the same base derivation
  agree on `algebraMap R S`.
* `Derivation.Compatible.subRelative`: the difference of two compatible lifts of the same base
  derivation, viewed as a relative `R`-derivation of `S`.
* `Derivation.pullbackDiscrepancy`: the `R`-derivation `S → T` measuring the discrepancy along
  `S → T` between derivations of `S` and `T` that agree on `R`.
* `Derivation.Compatible.pullbackDiscrepancy`: the case of two compatible lifts of the same base
  derivation.
-/

public section

namespace Derivation

attribute [local instance 100] LieRing.ofAssociativeRing

section LeibnizCommutator

variable {R A M : Type*} [CommRing R] [CommSemiring A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M]

/-- **Iterated commutators with a Leibniz operator.** If an operator `X` on an `A`-module
satisfies the Leibniz rule `X (c • m) = c • X m + D c • m` along a derivation `D`, then the
commutator of `X` with multiplication by `c` is multiplication by `D c`, so the `n`-fold iterated
commutator is multiplication by `D^[n] c`. Examples of `X` are covariant derivatives of a
connection and Lie derivatives on Kähler differentials. -/
theorem ad_pow_apply_smul_one_of_leibniz [SMulCommClass R A M] (D : Derivation R A A)
    {X : Module.End R M} (hX : ∀ (c : A) (m : M), X (c • m) = c • X m + D c • m) (n : ℕ) (c : A) :
    (LieAlgebra.ad R _ X ^ n) (c • (1 : Module.End R M)) = D^[n] c • (1 : Module.End R M) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have h1 : LieAlgebra.ad R _ X (c • (1 : Module.End R M)) = D c • (1 : Module.End R M) := by
      rw [LieAlgebra.ad_apply, Ring.lie_def]
      refine LinearMap.ext fun m ↦ ?_
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        one_apply_eq_self, hX, add_sub_cancel_left]
    rw [pow_succ, mul_apply_eq_comp, h1, ih, Function.iterate_succ_apply]

end LeibnizCommutator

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

/-- Two compatible lifts of the same base derivation agree on `algebraMap R S`. -/
theorem Compatible.apply_algebraMap_eq (P Q : Derivation.couple k R S) (h : P.val.2 = Q.val.2)
    (r : R) : P.val.1 (algebraMap R S r) = Q.val.1 (algebraMap R S r) := by
  have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := Compatible.apply P r
  have hQ : Q.val.1 (algebraMap R S r) = algebraMap R S (Q.val.2 r) := Compatible.apply Q r
  rw [hP, hQ, h]

/-- The difference of two compatible lifts of the same base derivation is a relative
`R`-derivation of `S`. -/
def Compatible.subRelative (P Q : Derivation.couple k R S) (h : P.val.2 = Q.val.2) :
    Derivation R S S :=
  Derivation.subRelative P.val.1 Q.val.1 (Compatible.apply_algebraMap_eq P Q h)

/-- `Compatible.subRelative P Q h` is `Derivation.subRelative` applied to the upper derivations. -/
theorem Compatible.subRelative_eq (P Q : Derivation.couple k R S) (h : P.val.2 = Q.val.2) :
    Compatible.subRelative P Q h =
      Derivation.subRelative P.val.1 Q.val.1 (Compatible.apply_algebraMap_eq P Q h) :=
  (rfl)

/-- Evaluation of `Compatible.subRelative` on `s : S` is `P.val.1 s - Q.val.1 s`. -/
@[simp]
theorem Compatible.subRelative_apply (P Q : Derivation.couple k R S) (h : P.val.2 = Q.val.2)
    (s : S) :
    Compatible.subRelative P Q h s = P.val.1 s - Q.val.1 s :=
  Derivation.subRelative_apply P.val.1 Q.val.1 (Compatible.apply_algebraMap_eq P Q h) s

/-- Iterates of a compatible derivation pair intertwine `algebraMap R S`. -/
theorem Compatible.iterate_apply (P : Derivation.couple k R S) (n : ℕ) (r : R) :
    P.val.1^[n] (algebraMap R S r) = algebraMap R S (P.val.2^[n] r) :=
  (Function.Semiconj.iterate_right (fun a ↦ (Compatible.apply P a).symm) n r).symm

end Compatible

section PullbackDiscrepancy

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k S] [Algebra R S] [Algebra k T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- For a tower `R → S → T` and `k`-derivations `δS` of `S` and `δT` of `T` that agree on the image
of `R` in `T`, the discrepancy `s ↦ algebraMap S T (δS s) - δT (algebraMap S T s)` is an
`R`-derivation `S → T`. -/
def pullbackDiscrepancy [IsScalarTower k S T] (δS : Derivation k S S) (δT : Derivation k T T)
    (h : ∀ r : R, algebraMap S T (δS (algebraMap R S r)) = δT (algebraMap R T r)) :
    Derivation R S T :=
  subRelative ((Algebra.linearMap S T).compDer δS) (δT.compAlgebraMap S) fun r ↦ by
    simpa [← IsScalarTower.algebraMap_apply R S T] using h r

/-- Evaluation of `pullbackDiscrepancy` on `s : S`. -/
@[simp]
theorem pullbackDiscrepancy_apply [IsScalarTower k S T] (δS : Derivation k S S)
    (δT : Derivation k T T)
    (h : ∀ r : R, algebraMap S T (δS (algebraMap R S r)) = δT (algebraMap R T r)) (s : S) :
    pullbackDiscrepancy δS δT h s = algebraMap S T (δS s) - δT (algebraMap S T s) := by
  simp [pullbackDiscrepancy]

variable [Algebra k R] [IsScalarTower k R S] [IsScalarTower k R T]

/-- Compatible lifts of the same base derivation to `S` and to `T` agree on the image of `R` in
`T`. -/
theorem Compatible.algebraMap_apply_algebraMap_eq (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (r : R) :
    algebraMap S T (P.val.1 (algebraMap R S r)) = Q.val.1 (algebraMap R T r) := by
  have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := Compatible.apply P r
  have hQ : Q.val.1 (algebraMap R T r) = algebraMap R T (Q.val.2 r) := Compatible.apply Q r
  rw [hP, hQ, ← IsScalarTower.algebraMap_apply R S T, h]

/-- For a tower `k → R → S → T` and compatible lifts `P : Derivation.couple k R S`,
`Q : Derivation.couple k R T` of the same base derivation (`P.val.2 = Q.val.2`), the discrepancy
`s ↦ algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s)` is an `R`-derivation `S → T`. -/
def Compatible.pullbackDiscrepancy (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) :
    Derivation R S T :=
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k R T, IsScalarTower.algebraMap_apply R S T,
      ← IsScalarTower.algebraMap_apply k R S]
  Derivation.pullbackDiscrepancy P.val.1 Q.val.1 (Compatible.algebraMap_apply_algebraMap_eq P Q h)

/-- Evaluation of `Compatible.pullbackDiscrepancy` on `s : S`. -/
@[simp]
theorem Compatible.pullbackDiscrepancy_apply (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (s : S) :
    Compatible.pullbackDiscrepancy P Q h s =
      algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s) := by
  simp [Compatible.pullbackDiscrepancy]

/-- For `T = S`, `Compatible.pullbackDiscrepancy` agrees with `Compatible.subRelative`. -/
@[simp]
theorem Compatible.pullbackDiscrepancy_self (P Q : Derivation.couple k R S)
    (h : P.val.2 = Q.val.2) :
    Compatible.pullbackDiscrepancy P Q h = Compatible.subRelative P Q h := by
  ext s
  simp

end PullbackDiscrepancy

end Derivation
