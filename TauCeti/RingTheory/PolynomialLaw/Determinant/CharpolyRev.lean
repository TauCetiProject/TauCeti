/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.Comap
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.Algebra.Polynomial.Reverse.NormalizedReflect
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The reverse characteristic polynomial of a determinant

For a `d`-dimensional determinant `D : R → A` in the sense of Chenevier and `x ∈ R`, the reverse
characteristic polynomial is `D(1 - X x) ∈ A[X]`, computed after scalar extension to `A[X]`. It is
`∑ᵢ (-1)ⁱ Λᵢ(x) Xⁱ`, where `Λᵢ` are the characteristic coefficients of `D`, so it has constant
term `1`, degree at most `d`, and coefficient `(-1)ᵈ D(x)` in degree `d`. It carries the same
information as the characteristic polynomial `D(X - x)`. For the determinant of a matrix
representation it is `Matrix.charpolyRev`, the polynomial `det (1 - X M)`.

Unlike `D(X - x)`, this normalisation does not refer to `d`, so it is the one in which a
characteristic polynomial can be compared with a product of polynomials with constant term `1`.

## Main declarations

* `TauCeti.Determinant.charpolyRev`: the polynomial `D(1 - X x)`.
* `TauCeti.Determinant.coeff_charpolyRev`: its coefficients are `(-1)ⁱ Λᵢ(x)`.
* `TauCeti.Determinant.aeval_charpolyRev`, `TauCeti.Determinant.eval_charpolyRev`: its value at `s`
  is `D(1 - s x)`, over an `A`-algebra and over `A` itself.
* `TauCeti.Determinant.charpolyRev_smul`: scaling `x` by `a` substitutes `a X` for `X`.
* `TauCeti.Determinant.charpolyRev_one`: at `1` it is `(1 - X)ᵈ`.
* `TauCeti.Determinant.charpolyRev_mul_comm`, `TauCeti.Determinant.charpolyRev_units_conj`: it is
  invariant under exchanging two factors and under conjugation.
* `TauCeti.Determinant.reflect_charpoly`: it is `Xᵈ χ(x, X⁻¹)`, the characteristic polynomial
  `χ(x, X) = D(X - x)` with its coefficients in degrees `0` to `d` reversed.
* `TauCeti.Determinant.charpolyRev_inv`: at the inverse `u⁻¹` of a unit it is the normalized
  reflection of its value at `u`, so its roots are inverted.
* `TauCeti.Determinant.charpolyRev_eq_iff_charpoly_eq`: it determines, and is determined by, the
  characteristic polynomial.
* `TauCeti.Determinant.charpolyRev_comap`, `TauCeti.Determinant.charpolyRev_mul`: its values for
  the restriction of a determinant along an algebra map and for a product of determinants.
* `AlgHom.charpolyRev_algHomDet`: for the determinant of a matrix representation it is the reverse
  characteristic polynomial of the matrix.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.1](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

open TensorProduct Polynomial

namespace TauCeti.Determinant

universe u

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}
  (D : Determinant A R d)

/-- The reverse characteristic polynomial `D(1 - X x) ∈ A[X]` of a determinant at `x ∈ R`,
computed after scalar extension to the polynomial ring `A[X]`. -/
def charpolyRev (x : R) : A[X] :=
  Algebra.TensorProduct.rid A A A[X] (D.toLaw.toFun' A[X] (1 - X ⊗ₜ x))

/-- The reverse characteristic polynomial as the scalar-extended law evaluated at `1 - X ⊗ x`. -/
theorem charpolyRev_def (x : R) :
    D.charpolyRev x = Algebra.TensorProduct.rid A A A[X] (D.toLaw.toFun' A[X] (1 - X ⊗ₜ x)) :=
  (rfl)

/-- Evaluating the reverse characteristic polynomial at a scalar `s` computes the law at
`1 - s ⊗ x` over that scalar algebra. -/
theorem aeval_charpolyRev {S : Type*} [CommRing S] [Algebra A S] (x : R) (s : S) :
    aeval s (D.charpolyRev x) =
      Algebra.TensorProduct.rid A A S (D.toLaw.toFun S (1 - s ⊗ₜ x)) := by
  rw [charpolyRev_def, PolynomialLaw.toFun'_eq_toFun, (aeval s).apply_tensorProduct_rid,
    PolynomialLaw.isCompat_apply, Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def]
  simp only [map_sub, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, aeval_X, _root_.map_one]

/-- Over the base ring, evaluating the reverse characteristic polynomial at `s` gives the
determinant of `1 - s • x`. -/
theorem eval_charpolyRev {R : Type*} [Ring R] [Algebra A R] (D : Determinant A R d) (x : R)
    (s : A) : (D.charpolyRev x).eval s = D (1 - s • x) := by
  have hs : s ⊗ₜ[A] x = 1 ⊗ₜ[A] (s • x) := by rw [← smul_tmul, smul_eq_mul, mul_one]
  rw [← Polynomial.coe_aeval_eq_eval, D.aeval_charpolyRev, hs, Algebra.TensorProduct.one_def,
    ← tmul_sub, D.toLaw.rid_toFun_one_tmul, ground_toLaw, Algebra.algebraMap_self_apply]

/-- The reverse characteristic polynomial of `1` is `(1 - X) ^ d`. -/
@[simp]
theorem charpolyRev_one : D.charpolyRev 1 = (1 - X) ^ d := by
  rw [charpolyRev_def, Algebra.TensorProduct.one_def, ← sub_tmul, PolynomialLaw.toFun'_eq_toFun,
    toFun_tmul_one, Algebra.TensorProduct.rid_tmul, one_smul]

/-- The reverse characteristic polynomial in terms of the characteristic coefficients:
`D(1 - X x) = ∑ᵢ (-1)ⁱ Λᵢ(x) Xⁱ`. -/
theorem charpolyRev_eq_sum (x : R) :
    D.charpolyRev x = ∑ i ∈ Finset.range (d + 1), C ((-1) ^ i * D.charCoeff i x) * X ^ i := by
  have hx : (1 : A[X] ⊗[A] R) - X ⊗ₜ x = (-X : A[X]) ⊗ₜ x + 1 := by
    rw [neg_tmul, sub_eq_neg_add]
  rw [charpolyRev_def, hx, PolynomialLaw.toFun'_eq_toFun, rid_toFun_tmul_add_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply, neg_pow, C_mul, C_pow, C_neg,
    C_1]
  ring

/-- The coefficient of `Xⁱ` in `D(1 - X x)` is `(-1)ⁱ Λᵢ(x)`. -/
@[simp]
theorem coeff_charpolyRev (x : R) (i : ℕ) :
    (D.charpolyRev x).coeff i = (-1) ^ i * D.charCoeff i x := by
  rw [charpolyRev_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hi
  · rfl
  · rw [D.charCoeff_eq_zero (by omega), mul_zero]

/-- The reverse characteristic polynomial under scaling: `D(1 - X (a x))` is `D(1 - X x)` with
`a X` substituted for `X`. -/
theorem charpolyRev_smul (a : A) (x : R) :
    D.charpolyRev (a • x) = (D.charpolyRev x).comp (C a * X) := by
  ext i
  rw [comp_C_mul_X_coeff, coeff_charpolyRev, coeff_charpolyRev, charCoeff_smul, mul_left_comm,
    mul_comm]

/-- The reverse characteristic polynomial of a product is invariant under exchanging its two
factors. -/
theorem charpolyRev_mul_comm (x y : R) : D.charpolyRev (x * y) = D.charpolyRev (y * x) := by
  simp only [charpolyRev_eq_sum, D.charCoeff_mul_comm]

/-- The reverse characteristic polynomial is invariant under conjugation by a unit. -/
@[simp]
theorem charpolyRev_units_conj (u : Rˣ) (x : R) :
    D.charpolyRev (u * x * ↑u⁻¹) = D.charpolyRev x := by
  rw [charpolyRev_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- The reverse characteristic polynomial is invariant under conjugation `u⁻¹ * x * u` by a
unit. -/
@[simp]
theorem charpolyRev_units_conj' (u : Rˣ) (x : R) :
    D.charpolyRev (↑u⁻¹ * x * u) = D.charpolyRev x := by
  simpa using D.charpolyRev_units_conj u⁻¹ x

/-- The reverse characteristic polynomial has degree at most the dimension. -/
theorem natDegree_charpolyRev_le (x : R) : (D.charpolyRev x).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [coeff_charpolyRev, D.charCoeff_eq_zero hj, mul_zero]

/-- The reverse characteristic polynomial is the characteristic polynomial with its coefficients
in degrees `0` to `d` reversed: `D(1 - X x) = Xᵈ χ(x, X⁻¹)`. -/
theorem reflect_charpoly (x : R) : (D.charpoly x).reflect d = D.charpolyRev x := by
  ext i
  rw [coeff_reflect, coeff_charpolyRev, coeff_charpoly]
  rcases le_or_gt i d with hi | hi
  · rw [revAt_le hi, ite_eq_left (Nat.sub_le d i), Nat.sub_sub_self hi]
  · rw [revAt_eq_self_of_lt hi, ite_eq_right hi.not_ge, D.charCoeff_eq_zero hi, mul_zero]

/-- **The reverse characteristic polynomial at an inverse** is the normalized reflection
`D(u)⁻¹ (-1)ᵈ Xᵈ D(1 - X⁻¹ u)` of that at the unit `u`: its roots are the inverses of those of
`D(1 - X u)`. -/
theorem charpolyRev_inv (u : Rˣ) :
    D.charpolyRev ↑u⁻¹ = (D.charpolyRev u).normalizedReflect d := by
  have hc : (-1) ^ d * D u * ((-1) ^ d * D ↑u⁻¹) = 1 := by
    have hu : D u * D ↑u⁻¹ = 1 := by rw [← D.map_mul, Units.mul_inv, D.map_one]
    have hs : (-1 : A) ^ d * (-1) ^ d = 1 := by simp [← mul_pow]
    linear_combination D u * D ↑u⁻¹ * hs + hu
  have hinv : Ring.inverse ((-1) ^ d * D u) = (-1) ^ d * D ↑u⁻¹ := by
    simpa using (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ (.of_mul_eq_one _ hc)).2 hc.symm
  rw [normalizedReflect_def, coeff_charpolyRev, charCoeff_dim, hinv, ← reflect_charpoly,
    ← reflect_charpoly, reflect_reflect, charpoly_inv, reflect_C_mul, reflect_reflect]

/-- The reverse characteristic polynomials of two determinants of the same degree agree exactly
when their characteristic polynomials do. -/
theorem charpolyRev_eq_iff_charpoly_eq {R' : Type*} [Semiring R'] [Algebra A R']
    (E : Determinant A R' d) {x : R} {y : R'} :
    D.charpolyRev x = E.charpolyRev y ↔ D.charpoly x = E.charpoly y := by
  rw [charpoly_eq_iff_charCoeff_eq]
  refine ⟨fun h i ↦ (isUnit_neg_one.pow i).mul_right_inj.mp ?_, fun h ↦ ?_⟩
  · rw [← coeff_charpolyRev, h, coeff_charpolyRev]
  · ext i
    rw [coeff_charpolyRev, coeff_charpolyRev, h]

/-- The reverse characteristic polynomial of a restriction: that of `D ∘ φ` at `x` is that of `D`
at `φ x`. -/
@[simp]
theorem charpolyRev_comap {R' : Type*} [Semiring R'] [Algebra A R'] (φ : R' →ₐ[A] R) (x : R') :
    (D.comap φ).charpolyRev x = D.charpolyRev (φ x) := by
  ext i
  rw [coeff_charpolyRev, coeff_charpolyRev, charCoeff_comap]

/-- The reverse characteristic polynomial of a product of determinants is the product of their
reverse characteristic polynomials. -/
@[simp]
theorem charpolyRev_mul {d' : ℕ} (E : Determinant A R d') (x : R) :
    (D.mul E).charpolyRev x = D.charpolyRev x * E.charpolyRev x := by
  rw [charpolyRev_def, charpolyRev_def, charpolyRev_def, toLaw_mul, PolynomialLaw.mul_toFun',
    _root_.map_mul]

/-- The reverse characteristic polynomial of the determinant of a matrix representation is that of
the matrix, `det (1 - X M)`. -/
@[simp]
theorem _root_.AlgHom.charpolyRev_algHomDet {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : R →ₐ[A] Matrix n n A) (x : R) :
    (algHomDet ρ).charpolyRev x = (ρ x).charpolyRev := by
  rw [charpolyRev_def, PolynomialLaw.toFun'_eq_toFun, algHomDet_toFun]
  simp only [Algebra.TensorProduct.rid_tmul, one_smul, Matrix.charpolyRev]
  congr 1
  ext i j
  simp [Matrix.one_apply, Algebra.smul_def]

end TauCeti.Determinant
