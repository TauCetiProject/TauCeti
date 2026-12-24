/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Algebra maps out of a localization of a polynomial ring

Let `p` be a polynomial over a commutative semiring `R` and `S` a localization of `R[X]` away from
`p`. For an `R`-algebra `B`, an `R`-algebra map `S →ₐ[R] B` is determined by the image `b` of `X`,
which can be any element of `B` at which the value of `p` is a unit
(`IsLocalization.Away.polynomialAlgHomEquiv`). For commutative `B` this says, in the language of
points, that the `B`-points of the basic open `D(p)` of the affine line over `R` are the `b : B`
with `p(b)` a unit.
-/

public section

open Polynomial

namespace IsLocalization.Away

variable {R : Type*} [CommSemiring R] (p : R[X]) (S : Type*) [CommSemiring S] [Algebra R S]
  [Algebra R[X] S] [IsScalarTower R R[X] S] [IsLocalization.Away p S]
  (B : Type*) [Semiring B] [Algebra R B]

/-- **Algebra maps out of `R[X][1/p]` are the elements at which `p` is a unit.** For a localization
`S` of `R[X]` away from `p`, an `R`-algebra map `S →ₐ[R] B` is determined by the image of `X`, which
can be any `b : B` with `p(b)` a unit. The target need not be commutative. -/
noncomputable def polynomialAlgHomEquiv : (S →ₐ[R] B) ≃ {b : B // IsUnit (aeval b p)} where
  toFun φ := ⟨φ (algebraMap R[X] S X), by
    rw [aeval_algHom_apply, aeval_algebraMap_apply, aeval_X_left_apply]
    exact (algebraMap_isUnit p).map φ⟩
  -- `IsLocalization.Away.liftAlgHom` asks for a commutative target.
  invFun b :=
    { liftNoncomm p (aeval (b : B)).toRingHom b.property with
      commutes' r := by
        simp [IsScalarTower.algebraMap_apply R R[X] S] }
  left_inv φ := IsLocalization.algHom_ext (.powers p) <| Polynomial.algHom_ext <| by
    simp [Algebra.algHom]
  right_inv b := Subtype.ext <| by simp

variable {p S B}

/-- `polynomialAlgHomEquiv` sends an algebra map to the image of `X`. -/
@[simp]
theorem coe_polynomialAlgHomEquiv_apply (φ : S →ₐ[R] B) :
    (polynomialAlgHomEquiv p S B φ : B) = φ (algebraMap R[X] S X) :=
  (rfl)

/-- The algebra map attached to `b` sends the image of a polynomial `q` to `q(b)`. -/
@[simp]
theorem polynomialAlgHomEquiv_symm_apply_algebraMap (b : {b : B // IsUnit (aeval b p)})
    (q : R[X]) :
    (polynomialAlgHomEquiv p S B).symm b (algebraMap R[X] S q) = aeval (b : B) q :=
  liftNoncomm_eq p _ b.property q

end IsLocalization.Away
