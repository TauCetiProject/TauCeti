/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SumTmul
public import TauCeti.RingTheory.PolynomialLaw.Determinant.CharpolyRev
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Evaluating a determinant on monoid algebras

Let `D` be a determinant on an `A`-algebra `R` with values in `A`, and `m : Γ →* R` a
multiplicative map. The law `D` has a value at each element of `B ⊗ R` for every commutative
`A`-algebra `B`, so it assigns to a finite sum `∑ b_g g ∈ B[Γ]` the element `D(∑ b_g ⊗ m g)` of
`B ⊗ A = B`. This is a multiplicative map `B[Γ] → B`, natural in `B`. When `R = A[Γ]` and `m` is
the inclusion `MonoidAlgebra.of A Γ` of `Γ`, the sums `∑ b_g ⊗ g` are all the elements of `B ⊗ R`,
so these maps give the whole law, with no tensor products.

## Main declarations

* `TauCeti.Determinant.evalMonoidAlgebra D m B`: the monoid homomorphism `B[Γ] →* B`.
* `TauCeti.Determinant.map_evalMonoidAlgebra`: it is natural in the `A`-algebra `B`.
* `TauCeti.Determinant.evalMonoidAlgebra_one_sub_single`: its value at `1 - b g` is the value at
  `b` of the reverse characteristic polynomial of `m g`.
* `TauCeti.Determinant.evalMonoidAlgebra_sub_mem`: it preserves congruences modulo an ideal.
-/

public section

noncomputable section

open TensorProduct Polynomial

namespace TauCeti.Determinant

universe u

section CommSemiring

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d) {Γ : Type*} [Monoid Γ] (m : Γ →* R)
  (B : Type*) [CommSemiring B] [Algebra A B]

/-- A determinant `D` on `R`, evaluated along a multiplicative map `m : Γ →* R` over a commutative
`A`-algebra `B`: the multiplicative map `B[Γ] → B` sending `∑ b_g g` to `D(∑ b_g ⊗ m g)`. -/
def evalMonoidAlgebra : MonoidAlgebra B Γ →* B :=
  ((Algebra.TensorProduct.rid A A B : B ⊗[A] A →* B).comp (D.toFunMonoidHom B)).comp
    (MonoidAlgebra.sumTmul A m (RingHom.id B) : MonoidAlgebra B Γ →* B ⊗[A] R)

variable {B}

/-- The evaluation in terms of the scalar-extended law. -/
theorem evalMonoidAlgebra_apply (x : MonoidAlgebra B Γ) :
    D.evalMonoidAlgebra m B x = Algebra.TensorProduct.rid A A B
      (D.toLaw.toFun B (MonoidAlgebra.sumTmul A m (RingHom.id B) x)) := by
  simp [evalMonoidAlgebra]

/-- The evaluation of a determinant on a monoid algebra is natural in the coefficient algebra. -/
theorem map_evalMonoidAlgebra {B' : Type*} [CommSemiring B'] [Algebra A B'] (φ : B →ₐ[A] B')
    (x : MonoidAlgebra B Γ) :
    φ (D.evalMonoidAlgebra m B x) =
      D.evalMonoidAlgebra m B' (MonoidAlgebra.mapRingHom Γ (φ : B →+* B') x) := by
  rw [evalMonoidAlgebra_apply, evalMonoidAlgebra_apply, φ.apply_tensorProduct_rid,
    PolynomialLaw.isCompat_apply, MonoidAlgebra.sumTmul_mapRingHom m (RingHom.id B) (RingHom.id B')
      (φ : B →+* B') φ (fun _ ↦ rfl)]

/-- The evaluation preserves congruences modulo an ideal: if `x` and `y` agree modulo `I`, then so
do the values at `x` and `y`. -/
theorem evalMonoidAlgebra_sub_mem {B : Type*} [CommRing B] [Algebra A B] {I : Ideal B}
    {x y : MonoidAlgebra B Γ} (h : MonoidAlgebra.mapRingHom Γ (Ideal.Quotient.mk I) x =
      MonoidAlgebra.mapRingHom Γ (Ideal.Quotient.mk I) y) :
    D.evalMonoidAlgebra m B x - D.evalMonoidAlgebra m B y ∈ I := by
  rw [← Ideal.Quotient.eq]
  exact (D.map_evalMonoidAlgebra m (Ideal.Quotient.mkₐ A I) x).trans
    ((congrArg _ h).trans (D.map_evalMonoidAlgebra m (Ideal.Quotient.mkₐ A I) y).symm)

end CommSemiring

/-- The value at `1 - b g` is the value at `b` of the reverse characteristic polynomial of
`m g`. -/
@[simp]
theorem evalMonoidAlgebra_one_sub_single {A : Type u} [CommRing A] {R : Type*} [Semiring R]
    [Algebra A R] {d : ℕ} (D : Determinant A R d) {Γ : Type*} [Monoid Γ] (m : Γ →* R) {B : Type*}
    [CommRing B] [Algebra A B] (g : Γ) (b : B) :
    D.evalMonoidAlgebra m B (1 - MonoidAlgebra.single g b) = aeval b (D.charpolyRev (m g)) := by
  let : Ring (B ⊗[A] R) := Algebra.semiringToRing A
  rw [aeval_charpolyRev, evalMonoidAlgebra_apply, map_sub, _root_.map_one,
    MonoidAlgebra.sumTmul_single, RingHom.id_apply]

end TauCeti.Determinant
