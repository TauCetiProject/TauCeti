/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Restriction of determinants

For an `A`-algebra map `φ : R' →ₐ[A] R`, the composite of a determinant law `D` with
`φ` is the determinant `D.comap φ`. Its values, characteristic coefficients, trace,
and characteristic polynomial at `x` are those of `D` at `φ x`.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.5](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

universe u

open TensorProduct Polynomial

namespace TauCeti

namespace Determinant

section CommSemiring

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
  {R' : Type*} [Semiring R'] [Algebra A R'] {R'' : Type*} [Semiring R''] [Algebra A R'']
  {d : ℕ} (D : Determinant A R d)

/-- The restriction `D ∘ φ` of a determinant along an algebra map `φ : R' →ₐ[A] R`: the
composite of the law of `D` with the degree-one law of `φ`, a determinant of the same
dimension. -/
def comap (φ : R' →ₐ[A] R) : Determinant A R' d where
  toLaw := D.toLaw.comp φ.toLinearMap.toPolynomialLaw
  isHomogeneousOfDegree := by
    simpa using D.isHomogeneousOfDegree.comp φ.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw
  isMultiplicative := D.isMultiplicative.comp φ.isMultiplicative_toPolynomialLaw

theorem toLaw_comap (φ : R' →ₐ[A] R) :
    (D.comap φ).toLaw = D.toLaw.comp φ.toLinearMap.toPolynomialLaw :=
  (rfl)

/-- After scalar extension to `S`, the law of `D.comap φ` is the law of `D` composed with `φ`
extended to `S`. -/
@[simp]
theorem comap_toFun (φ : R' →ₐ[A] R) (S : Type*) [CommSemiring S] [Algebra A S]
    (x : S ⊗[A] R') :
    (D.comap φ).toLaw.toFun S x =
      D.toLaw.toFun S (Algebra.TensorProduct.map (AlgHom.id A S) φ x) := by
  rw [toLaw_comap, PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    LinearMap.baseChange_eq_lTensor, AlgHom.lTensor_toLinearMap_apply]

/-- The `toFun'` form of `comap_toFun`, for `S` in the universe of `A`: the law of `D.comap φ`
at `S` is the law of `D` at `S` composed with `φ` extended to `S`. -/
@[simp]
theorem comap_toFun' (φ : R' →ₐ[A] R) (S : Type u) [CommSemiring S] [Algebra A S]
    (x : S ⊗[A] R') :
    (D.comap φ).toLaw.toFun' S x =
      D.toLaw.toFun' S (Algebra.TensorProduct.map (AlgHom.id A S) φ x) := by
  rw [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun, comap_toFun]

/-- The value of the restriction `D.comap φ` at `x` is `D (φ x)`. -/
@[simp]
theorem comap_apply (φ : R' →ₐ[A] R) (x : R') : D.comap φ x = D (φ x) := by
  rw [apply_eq_lid_toFun, comap_toFun, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    ← apply_eq_lid_toFun]

/-- Restriction along the identity is the identity. -/
@[simp]
theorem comap_id : D.comap (AlgHom.id A R) = D := by
  ext S _ _ x
  rw [comap_toFun', Algebra.TensorProduct.map_id, AlgHom.id_apply]

/-- Restriction along `ψ ∘ φ` is restriction along `ψ`, then along `φ`. -/
theorem comap_comp (ψ : R' →ₐ[A] R) (φ : R'' →ₐ[A] R') :
    D.comap (ψ.comp φ) = (D.comap ψ).comap φ := by
  ext S _ _ x
  simp [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]

/-- The characteristic coefficients of a restriction: `Λᵢ(D ∘ φ, x) = Λᵢ(D, φ x)`. -/
@[simp]
theorem charCoeff_comap (φ : R' →ₐ[A] R) (i : ℕ) (x : R') :
    (D.comap φ).charCoeff i x = D.charCoeff i (φ x) := by
  rcases lt_or_ge d i with hi | hi
  · rw [charCoeff_eq_zero _ hi, charCoeff_eq_zero _ hi]
  rw [← coeff_rid_toFun_one_tmul_add_X_tmul_one _ hi,
    ← coeff_rid_toFun_one_tmul_add_X_tmul_one _ hi, comap_toFun]
  simp

/-- The trace of a restriction is the trace composed with `φ`. -/
@[simp]
theorem trace_comap (φ : R' →ₐ[A] R) (x : R') : (D.comap φ).trace x = D.trace (φ x) := by
  rw [trace_apply, trace_apply, charCoeff_comap]

/-- Restriction of `algHomPow ψ d` along `φ` is `algHomPow (ψ ∘ φ) d`. -/
@[simp]
theorem algHomPow_comap (ψ : R →ₐ[A] A) (φ : R' →ₐ[A] R) :
    (algHomPow ψ d).comap φ = algHomPow (ψ.comp φ) d := by
  ext S _ _ x
  simp [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]


end CommSemiring

section CommRing

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R]
  {R' : Type*} [Semiring R'] [Algebra A R'] {d : ℕ} (D : Determinant A R d)

/-- The characteristic polynomial of a restriction: `χ(D ∘ φ, x) = χ(D, φ x)`. -/
@[simp]
theorem charpoly_comap (φ : R' →ₐ[A] R) (x : R') : (D.comap φ).charpoly x = D.charpoly (φ x) := by
  simp [charpoly_eq_sum]

/-- Restriction of `det ∘ ρ` along `φ` is `det ∘ (ρ ∘ φ)`. -/
@[simp]
theorem algHomDet_comap {n : Type*} [Fintype n] [DecidableEq n] (ρ : R →ₐ[A] Matrix n n A)
    (φ : R' →ₐ[A] R) : (algHomDet ρ).comap φ = algHomDet (ρ.comp φ) := by
  ext S _ _ x
  simp [toLaw_comap, toLaw_algHomDet, LinearMap.toPolynomialLaw_comp, PolynomialLaw.comp_assoc]

end CommRing


end Determinant

end TauCeti
