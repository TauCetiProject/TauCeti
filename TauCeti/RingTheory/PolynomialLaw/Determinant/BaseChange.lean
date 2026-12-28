/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Comap
public import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Scalar extension of determinants

For a `d`-dimensional `A`-valued determinant `D` on an `A`-algebra `R` and a commutative
`A`-algebra `S`, the scalar extension `D ⊗_A S` is an `S`-valued `d`-dimensional determinant on
`S ⊗[A] R`. Its polynomial law is the scalar extension of the law of `D`
(`PolynomialLaw.baseChange`), followed by `S ⊗[A] A ≃ S`; after scalar extension to a
commutative `S`-algebra `T` it is the law of `D` on `T ⊗[A] R`. On `1 ⊗ x` it takes the value
`D x` read in `S`, and its characteristic coefficients, trace and characteristic polynomial at
`1 ⊗ x` are the images of those of `D` at `x`.

Scalar extension is how a determinant over a coefficient ring is compared with its reductions and
specializations, for instance modulo an ideal or to a residue field.

## Main declarations

* `TauCeti.Determinant.baseChange`: the scalar extension `D ⊗_A S`.
* `TauCeti.Determinant.rid_toFun_baseChange`: after scalar extension to `T`, the law of `D ⊗_A S`
  is the law of `D` on `T ⊗[A] R`.
* `TauCeti.Determinant.baseChange_apply`, `TauCeti.Determinant.baseChange_apply_one_tmul`: the
  value of `D ⊗_A S` on `S ⊗[A] R` is the scalar extension of `D` to `S`, and on `1 ⊗ x` it is the
  image of `D x`.
* `TauCeti.Determinant.charCoeff_baseChange`, `TauCeti.Determinant.trace_baseChange`,
  `TauCeti.Determinant.charpoly_baseChange`: characteristic coefficients, trace and
  characteristic polynomial commute with scalar extension.
* `TauCeti.Determinant.comap_baseChange_self`: scalar extension to `A` itself is `D`, under
  `A ⊗[A] R ≃ R`.
* `TauCeti.Determinant.baseChange_comap`: scalar extension commutes with restriction along an
  algebra map.
* `TauCeti.Determinant.baseChange_baseChange`: scalar extension in two steps `A → S → T` is
  scalar extension to `T`, under `T ⊗[S] (S ⊗[A] R) ≃ T ⊗[A] R`.
* `TauCeti.Determinant.algHomDet_baseChange`: the scalar extension of `det ∘ ρ` is the determinant
  of `ρ` extended to matrices over `S`.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Remark 1.4 and §1.5](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

universe u v

open TensorProduct Polynomial

namespace TauCeti

namespace Determinant

section CommSemiring

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d) (S : Type v) [CommSemiring S] [Algebra A S]

/-- The scalar extension `D ⊗_A S` of a determinant to a commutative `A`-algebra `S`: the
`S`-valued determinant on `S ⊗[A] R` whose law is the scalar extension of the law of `D`,
followed by `S ⊗[A] A ≃ S`. -/
def baseChange : Determinant S (S ⊗[A] R) d where
  toLaw := (Algebra.TensorProduct.rid A S S).toAlgHom.toLinearMap.toPolynomialLaw.comp
    (D.toLaw.baseChange S)
  isHomogeneousOfDegree := by
    simpa using (LinearMap.isHomogeneousOfDegree_toPolynomialLaw
      (Algebra.TensorProduct.rid A S S).toAlgHom.toLinearMap).comp
        (D.isHomogeneousOfDegree.baseChange (S := S))
  isMultiplicative :=
    (Algebra.TensorProduct.rid A S S).toAlgHom.isMultiplicative_toPolynomialLaw.comp
      (D.isMultiplicative.baseChange (S := S))

/-- The law of `D ⊗_A S` is the scalar extension of the law of `D`, followed by
`S ⊗[A] A ≃ S`. -/
theorem toLaw_baseChange :
    (D.baseChange S).toLaw =
      (Algebra.TensorProduct.rid A S S).toAlgHom.toLinearMap.toPolynomialLaw.comp
        (D.toLaw.baseChange S) :=
  (rfl)

variable {S}

/-- After scalar extension to a commutative `S`-algebra `T` in any universe, with a compatible
`A`-algebra structure, the law of `D ⊗_A S` is the law of `D` on `T ⊗[A] R`, read through
`T ⊗[S] (S ⊗[A] R) ≃ T ⊗[A] R`. -/
theorem rid_toFun_baseChange {T : Type*} [CommSemiring T] [Algebra A T] [Algebra S T]
    [IsScalarTower A S T] (x : T ⊗[S] (S ⊗[A] R)) :
    Algebra.TensorProduct.rid S S T ((D.baseChange S).toLaw.toFun T x) =
      Algebra.TensorProduct.rid A A T
        (D.toLaw.toFun T (AlgebraTensorModule.cancelBaseChange A S T T R x)) := by
  rw [toLaw_baseChange, PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    PolynomialLaw.toFun_baseChange]
  induction D.toLaw.toFun T (AlgebraTensorModule.cancelBaseChange A S T T R x) using
    TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul t a =>
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply A S T, mul_comm]

/-- The value of `D ⊗_A S` on `S ⊗[A] R` is the scalar extension of `D` to `S`. -/
theorem baseChange_apply (y : S ⊗[A] R) :
    D.baseChange S y = Algebra.TensorProduct.rid A A S (D.toLaw.toFun S y) := by
  rw [← ground_toLaw, toLaw_baseChange, PolynomialLaw.ground_comp,
    PolynomialLaw.ground_baseChange, LinearMap.ground_toPolynomialLaw]
  induction D.toLaw.toFun S y using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s a => simp

/-- The value of `D ⊗_A S` on `1 ⊗ x` is the image of `D x` in `S`. -/
@[simp]
theorem baseChange_apply_one_tmul (x : R) : D.baseChange S (1 ⊗ₜ x) = algebraMap A S (D x) := by
  rw [baseChange_apply, PolynomialLaw.rid_toFun_one_tmul, ground_toLaw]

/-- The characteristic coefficients of `D ⊗_A S` at `1 ⊗ x` are the images of those of `D` at
`x`. -/
@[simp]
theorem charCoeff_baseChange (i : ℕ) (x : R) :
    (D.baseChange S).charCoeff i (1 ⊗ₜ x) = algebraMap A S (D.charCoeff i x) := by
  rcases lt_or_ge d i with hi | hi
  · rw [charCoeff_eq_zero _ hi, charCoeff_eq_zero _ hi, map_zero]
  rw [← coeff_rid_toFun_one_tmul_add_X_tmul_one _ hi,
    ← D.coeff_rid_toFun_one_tmul_add_X_tmul_one_algebraMap hi]
  have h := D.rid_toFun_baseChange (T := S[X])
    ((1 : S[X]) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] x) + (X : S[X]) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] (1 : R)))
  rw [map_add, AlgebraTensorModule.cancelBaseChange_tmul,
    AlgebraTensorModule.cancelBaseChange_tmul, one_smul, one_smul,
    ← Algebra.TensorProduct.one_def] at h
  rw [h]

/-- The trace of `D ⊗_A S` at `1 ⊗ x` is the image of the trace of `D` at `x`. -/
@[simp]
theorem trace_baseChange (x : R) :
    (D.baseChange S).trace (1 ⊗ₜ x) = algebraMap A S (D.trace x) := by
  rw [trace_apply, trace_apply, charCoeff_baseChange]

/-- Scalar extension to `A` itself is `D`, under `A ⊗[A] R ≃ R`. -/
@[simp]
theorem comap_baseChange_self :
    (D.baseChange A).comap (Algebra.TensorProduct.lid A R).symm.toAlgHom = D := by
  ext T _ _ x
  rw [comap_toFun', PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun]
  apply (Algebra.TensorProduct.rid A A T).injective
  rw [rid_toFun_baseChange]
  congr 2
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul t r => simp

/-- Scalar extension commutes with restriction: the scalar extension of `D.comap φ` is the
restriction of `D ⊗_A S` along `φ` extended to `S`. -/
@[simp]
theorem baseChange_comap {R' : Type*} [Semiring R'] [Algebra A R'] (φ : R' →ₐ[A] R) :
    (D.comap φ).baseChange S =
      (D.baseChange S).comap (Algebra.TensorProduct.map (AlgHom.id S S) φ) := by
  have hφ : φ.toLinearMap.baseChange S =
      (Algebra.TensorProduct.map (AlgHom.id S S) φ).toLinearMap := by
    ext
    simp
  refine Determinant.ext ?_
  rw [toLaw_baseChange, toLaw_comap, toLaw_comap, toLaw_baseChange,
    PolynomialLaw.baseChange_comp, LinearMap.toPolynomialLaw_baseChange, hφ,
    PolynomialLaw.comp_assoc]

/-- Scalar extension in two steps `A → S → T` is scalar extension to `T`, under
`T ⊗[S] (S ⊗[A] R) ≃ T ⊗[A] R`. -/
theorem baseChange_baseChange (T : Type*) [CommSemiring T] [Algebra A T] [Algebra S T]
    [IsScalarTower A S T] :
    (D.baseChange S).baseChange T =
      (D.baseChange T).comap
        (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv A S R T).toAlgHom := by
  refine Determinant.ext ?_
  rw [toLaw_baseChange, toLaw_baseChange, PolynomialLaw.baseChange_comp,
    LinearMap.toPolynomialLaw_baseChange, PolynomialLaw.baseChange_baseChange, toLaw_comap,
    toLaw_baseChange, PolynomialLaw.comp_assoc, PolynomialLaw.comp_assoc,
    PolynomialLaw.comp_assoc, ← LinearMap.toPolynomialLaw_comp, ← LinearMap.toPolynomialLaw_comp]
  congr 2
  · congr 1
    ext
    simp
  · ext
    simp

end CommSemiring

section CommRing

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d) {S : Type v} [CommRing S] [Algebra A S]

/-- The characteristic polynomial of `D ⊗_A S` at `1 ⊗ x` is the image of the characteristic
polynomial of `D` at `x`. -/
@[simp]
theorem charpoly_baseChange (x : R) :
    (D.baseChange S).charpoly (1 ⊗ₜ x) = (D.charpoly x).map (algebraMap A S) := by
  simp [charpoly_eq_sum, Polynomial.map_sum]

/-- The scalar extension of `det ∘ ρ` is `det ∘ (ρ ⊗ S)`, the determinant of `ρ` extended to
matrices over `S`. -/
@[simp]
theorem algHomDet_baseChange {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : R →ₐ[A] Matrix n n A) :
    (algHomDet ρ).baseChange S =
      algHomDet ((TauCeti.Algebra.matrixBaseChangeAlgEquiv A S n).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id S S) ρ)) := by
  ext T _ _ x
  let : Algebra A T := Algebra.compHom T (algebraMap A S)
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq' rfl
  rw [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun]
  apply (Algebra.TensorProduct.rid S S T).injective
  rw [rid_toFun_baseChange, algHomDet_toFun_eq_leibniz, algHomDet_toFun_eq_leibniz]
  simp only [Algebra.TensorProduct.rid_tmul, one_smul]
  have hx : TauCeti.Algebra.matrixBaseChangeAlgEquiv A T n
      (Algebra.TensorProduct.map (AlgHom.id A T) ρ
        (AlgebraTensorModule.cancelBaseChange A S T T R x)) =
      TauCeti.Algebra.matrixBaseChangeAlgEquiv S T n
        (Algebra.TensorProduct.map (AlgHom.id S T)
          ((TauCeti.Algebra.matrixBaseChangeAlgEquiv A S n).toAlgHom.comp
            (Algebra.TensorProduct.map (AlgHom.id S S) ρ)) x) := by
    induction x using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t y =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul s r =>
        ext i j
        simp [IsScalarTower.algebraMap_apply A S T, TensorProduct.smul_tmul']
  rw [hx]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← IsScalarTower.algebraMap_smul S, map_intCast]

end CommRing

end Determinant

end TauCeti
