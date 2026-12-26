/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SumTmul
public import TauCeti.RingTheory.PolynomialLaw.Determinant.CharpolyRev
public import TauCeti.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Evaluating a determinant on monoid algebras

Let `D` be a determinant on an `A`-algebra `R` with values in `A`, and `m : Γ →* R` a
multiplicative map. The law `D` has a value at each element of `B ⊗ R` for every commutative
`A`-algebra `B`, so it assigns to a finite sum `∑ b_g g ∈ B[Γ]` the element `D(∑ b_g ⊗ m g)` of
`B ⊗ A = B`. This is a multiplicative map `B[Γ] → B`, natural in `B`. When `R = A[Γ]` and `m` is
the inclusion `MonoidAlgebra.of A Γ` of `Γ`, the sums `∑ b_g ⊗ g` are all the elements of `B ⊗ R`,
so these maps give the whole law, with no tensor products
(`TauCeti.Determinant.evalMonoidAlgebra_of_tensorCommAlgEquivL`), and determine the determinant
(`TauCeti.Determinant.ext_evalMonoidAlgebra`).

## Main declarations

* `TauCeti.Determinant.evalMonoidAlgebra D m B`: the monoid homomorphism `B[Γ] →* B`.
* `TauCeti.Determinant.evalMonoidAlgebra_self`: over `A` itself it sends `∑ a_g g` to the value of
  `D` at `∑ a_g m(g)`.
* `TauCeti.Determinant.evalMonoidAlgebra_smul`: it is homogeneous of degree `d` in the scalars `B`.
* `TauCeti.Determinant.evalMonoidAlgebra_single`: its value at `b g` is `bᵈ D(m g)`.
* `TauCeti.Determinant.evalMonoidAlgebra_comap`, `TauCeti.Determinant.evalMonoidAlgebra_mul`: its
  values for the restriction of a determinant along an algebra map and for a product of
  determinants.
* `TauCeti.Determinant.map_evalMonoidAlgebra`: it is natural in the `A`-algebra `B`.
* `TauCeti.Determinant.evalMonoidAlgebra_of_tensorCommAlgEquivL`: for `R = A[Γ]` it is the law of
  `D`, under the identification of `B ⊗ A[Γ]` with `B[Γ]`.
* `TauCeti.Determinant.ext_evalMonoidAlgebra`: a determinant on `A[Γ]` is determined by these maps.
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

/-- With coefficients in `A` itself, the evaluation at `∑ a_g g` is the value of `D` at the element
`∑ a_g m(g)` of `R`. -/
@[simp]
theorem evalMonoidAlgebra_self (x : MonoidAlgebra A Γ) :
    D.evalMonoidAlgebra m A x = D (MonoidAlgebra.lift A R Γ m x) := by
  have h : MonoidAlgebra.sumTmul A m (RingHom.id A) x = 1 ⊗ₜ MonoidAlgebra.lift A R Γ m x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, tmul_add]
    | single g a => simp [smul_tmul']
  rw [evalMonoidAlgebra_apply, h]
  exact (D.apply_eq_rid_toFun_of_rTensor_eq (AlgHom.id A A) (by simp)).symm

/-- The evaluation of a `d`-dimensional determinant is homogeneous of degree `d` in the
coefficient algebra. -/
@[simp]
theorem evalMonoidAlgebra_smul (b : B) (x : MonoidAlgebra B Γ) :
    D.evalMonoidAlgebra m B (b • x) = b ^ d * D.evalMonoidAlgebra m B x := by
  rw [evalMonoidAlgebra_apply, evalMonoidAlgebra_apply, MonoidAlgebra.sumTmul_smul,
    RingHom.id_apply, D.isHomogeneousOfDegree.toFun_smul, Algebra.TensorProduct.coe_rid,
    ← Algebra.TensorProduct.coe_rid (S := B), _root_.map_smul, smul_eq_mul]

/-- The value at a monomial `b g` is `bᵈ D(m g)`. -/
@[simp]
theorem evalMonoidAlgebra_single (g : Γ) (b : B) :
    D.evalMonoidAlgebra m B (MonoidAlgebra.single g b) = b ^ d * algebraMap A B (D (m g)) := by
  have h : MonoidAlgebra.single g b = b • MonoidAlgebra.single g (1 : B) := by simp
  rw [h, evalMonoidAlgebra_smul, evalMonoidAlgebra_apply, MonoidAlgebra.sumTmul_single,
    _root_.map_one, PolynomialLaw.rid_toFun_one_tmul, ground_toLaw]

/-- The evaluation of a restriction: that of `D ∘ φ` along `m` is that of `D` along `φ ∘ m`. -/
@[simp]
theorem evalMonoidAlgebra_comap {R' : Type*} [Semiring R'] [Algebra A R'] (φ : R' →ₐ[A] R)
    (m : Γ →* R') (x : MonoidAlgebra B Γ) :
    (D.comap φ).evalMonoidAlgebra m B x = D.evalMonoidAlgebra ((φ : R' →* R).comp m) B x := by
  have h : Algebra.TensorProduct.map (AlgHom.id A B) φ
      (MonoidAlgebra.sumTmul A m (RingHom.id B) x) =
      MonoidAlgebra.sumTmul A ((φ : R' →* R).comp m) (RingHom.id B) x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g b => simp
  rw [evalMonoidAlgebra_apply, evalMonoidAlgebra_apply, comap_toFun, h]

/-- The evaluation of a product of determinants is the product of their evaluations. -/
@[simp]
theorem evalMonoidAlgebra_mul {d' : ℕ} (E : Determinant A R d') (x : MonoidAlgebra B Γ) :
    (D.mul E).evalMonoidAlgebra m B x = D.evalMonoidAlgebra m B x * E.evalMonoidAlgebra m B x := by
  rw [evalMonoidAlgebra_apply, evalMonoidAlgebra_apply, evalMonoidAlgebra_apply, toLaw_mul,
    PolynomialLaw.mul_toFun, _root_.map_mul]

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
  have hI : (Ideal.Quotient.mkₐ A I : B →+* B ⧸ I) = Ideal.Quotient.mk I :=
    Ideal.Quotient.mkₐ_toRingHom A I
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk A I, map_evalMonoidAlgebra,
    map_evalMonoidAlgebra, hI, h]

/-- For a determinant on `A[Γ]`, the evaluation along the inclusion of `Γ` is the scalar-extended
law, under the identification of `B ⊗ A[Γ]` with `B[Γ]`. -/
@[simp]
theorem evalMonoidAlgebra_of_tensorCommAlgEquivL (D : Determinant A (MonoidAlgebra A Γ) d)
    (x : B ⊗[A] MonoidAlgebra A Γ) :
    D.evalMonoidAlgebra (MonoidAlgebra.of A Γ) B (MonoidAlgebra.tensorCommAlgEquivL A B Γ x) =
      Algebra.TensorProduct.rid A A B (D.toLaw.toFun B x) := by
  rw [evalMonoidAlgebra_apply]
  congr 2
  apply (MonoidAlgebra.tensorCommAlgEquivL A B Γ).injective
  rw [MonoidAlgebra.tensorCommAlgEquivL_sumTmul_of, MonoidAlgebra.mapRingHom_id, RingHom.id_apply]

/-- Two determinants on `A[Γ]` are equal if their evaluations along the inclusion of `Γ` agree over
every commutative `A`-algebra. -/
theorem ext_evalMonoidAlgebra {D E : Determinant A (MonoidAlgebra A Γ) d}
    (h : ∀ (B : Type u) [CommSemiring B] [Algebra A B] (x : MonoidAlgebra B Γ),
      D.evalMonoidAlgebra (MonoidAlgebra.of A Γ) B x =
        E.evalMonoidAlgebra (MonoidAlgebra.of A Γ) B x) : D = E := by
  ext B _ _ x
  apply (Algebra.TensorProduct.rid A A B).injective
  rw [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun,
    ← evalMonoidAlgebra_of_tensorCommAlgEquivL, ← evalMonoidAlgebra_of_tensorCommAlgEquivL, h]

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
