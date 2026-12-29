/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Inverse
public import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.RingTheory.LocalRing.RingHom.Matrix

/-!
# Matrices of word series

A square matrix of series in noncommuting letters is the same thing as a series in the same letters
whose coefficients are square matrices. The coefficients of a word series may lie in any ring, so
results on units and inverses of word series carry over to matrices of word series. In particular a
matrix `M` of word series is a unit exactly when the matrix of its constant coefficients is, and
then the linear system `B ᵥ* M = d` has exactly one solution `B` for every row vector `d`.

## Main definitions

* `TauCeti.WordSeries.matrixEquiv`: the ring isomorphism between matrices of word series and word
  series with matrix coefficients.

## Main results

* `TauCeti.WordSeries.isUnit_iff_isUnit_map_constantCoeff`: the criterion for units, also available
  as an instance of `IsLocalHom`.
* `TauCeti.WordSeries.map_constantCoeff_inverse`: the constant coefficients of an inverse matrix.
* `TauCeti.WordSeries.map_coeff_inverse_one_sub`: the geometric series for matrices.
* `TauCeti.WordSeries.vecMul_eq_iff_eq_vecMul_inverse`: the unique solution of a linear system.
* `TauCeti.WordSeries.inverse_apply_mem`: if the entries of a matrix lie in a ring of series that
  contains the constants and is closed under inverses, so do the entries of its inverse.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Lemma 6.5.6, on linear systems of series over a field, for a matrix whose constant coefficients
  form the identity matrix.
* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapter 1, for linear systems of word series.
* The uniqueness statement in `TauCeti.WordSeries.vecMul_eq_iff_eq_vecMul_inverse` generalizes
  `EnumerativeCombinatorics.NCPowerSeries.linear_system_unique` of
  `EnumerativeCombinatorics/NoncommutativeSeries/Schutzenberger.lean` in the Axiom formalization of
  Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0). The proof is different.
* The isomorphism `TauCeti.WordSeries.matrixEquiv` and its basic lemmas are modelled on Mathlib's
  `matPolyEquiv`.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

open Finset Matrix
open scoped Ring

variable {ι R n : Type*} [Fintype n] [DecidableEq n]

section Semiring

variable [Semiring R]

/-- A square matrix of word series, read as the word series whose coefficient at a word is the
matrix of the coefficients at this word. -/
def matrixEquiv : Matrix n n (WordSeries ι R) ≃+* WordSeries ι (Matrix n n R) where
  toFun M := mk fun w => M.map (coeff w)
  invFun f := .of fun i j => mk fun w => coeff w f i j
  left_inv M := by ext; simp
  right_inv f := by ext; simp
  map_add' M N := by ext; simp
  map_mul' M N := by
    ext w i j
    simp only [coeff_mk, map_apply, Matrix.mul_apply, coeff_sum, coeff_mul, Matrix.sum_apply]
    exact sum_comm

@[simp] theorem coeff_matrixEquiv (w : FreeMonoid ι) (M : Matrix n n (WordSeries ι R)) :
    coeff w (matrixEquiv M) = M.map (coeff w) := coeff_mk ..

@[simp] theorem coeff_matrixEquiv_symm_apply (w : FreeMonoid ι) (f : WordSeries ι (Matrix n n R))
    (i j : n) : coeff w (matrixEquiv.symm f i j) = coeff w f i j := coeff_mk ..

@[simp] theorem constantCoeff_matrixEquiv (M : Matrix n n (WordSeries ι R)) :
    constantCoeff (matrixEquiv M) = M.map constantCoeff := by
  ext; simp [constantCoeff_apply]

@[simp] theorem constantCoeff_matrixEquiv_symm_apply (f : WordSeries ι (Matrix n n R)) (i j : n) :
    constantCoeff (matrixEquiv.symm f i j) = constantCoeff f i j := by
  simp [constantCoeff_apply]

/-- `matrixEquiv` commutes with the scalars that act on the coefficients. -/
@[simp] theorem matrixEquiv_smul {S : Type*} [Semiring S] [Module S R] (r : S)
    (M : Matrix n n (WordSeries ι R)) : matrixEquiv (r • M) = r • matrixEquiv M := by
  ext; simp

/-- `matrixEquiv.symm` commutes with the scalars that act on the coefficients. -/
@[simp] theorem matrixEquiv_symm_smul {S : Type*} [Semiring S] [Module S R] (r : S)
    (f : WordSeries ι (Matrix n n R)) : matrixEquiv.symm (r • f) = r • matrixEquiv.symm f := by
  ext; simp

@[simp] theorem matrixEquiv_map_monomial (w : FreeMonoid ι) (A : Matrix n n R) :
    matrixEquiv (A.map (monomial w)) = monomial w A := by
  ext v i j
  by_cases h : v = w <;> simp [h]

@[simp] theorem matrixEquiv_symm_monomial (w : FreeMonoid ι) (A : Matrix n n R) :
    matrixEquiv.symm (monomial w A) = A.map (monomial w) := by
  rw [← matrixEquiv_map_monomial, RingEquiv.symm_apply_apply]

@[simp] theorem matrixEquiv_map_C (A : Matrix n n R) :
    matrixEquiv (A.map (C : R →+* WordSeries ι R)) = C A := by
  ext w i j
  by_cases h : w = 1 <;> simp [h]

@[simp] theorem matrixEquiv_symm_C (A : Matrix n n R) :
    matrixEquiv.symm (C A : WordSeries ι (Matrix n n R)) = A.map C := by
  rw [← matrixEquiv_map_C, RingEquiv.symm_apply_apply]

@[simp] theorem matrixEquiv_diagonal_X (i : ι) :
    matrixEquiv (diagonal fun _ : n => (X i : WordSeries ι R)) = X i := by
  ext w j k
  by_cases h : w = .of i <;> by_cases hjk : j = k <;> simp [h, hjk]

@[simp] theorem matrixEquiv_symm_X (i : ι) :
    matrixEquiv.symm (X i : WordSeries ι (Matrix n n R)) = diagonal fun _ => X i := by
  rw [← matrixEquiv_diagonal_X, RingEquiv.symm_apply_apply]

end Semiring

section Ring

variable [Ring R] {M N : Matrix n n (WordSeries ι R)}

/-- A square matrix of word series is a unit if the matrix of its constant coefficients is. -/
instance isLocalHom_mapMatrix_constantCoeff :
    IsLocalHom (constantCoeff.mapMatrix : Matrix n n (WordSeries ι R) →+* Matrix n n R) :=
  RingHom.isLocalHom_mapMatrix_of_surjective (constantCoeff : WordSeries ι R →+* R)
    fun r => ⟨C r, constantCoeff_C r⟩

/-- A square matrix of word series is a unit exactly when the matrix of its constant coefficients
is a unit. -/
theorem isUnit_iff_isUnit_map_constantCoeff : IsUnit M ↔ IsUnit (M.map constantCoeff) := by
  rw [← RingHom.mapMatrix_apply, isUnit_map_iff]

/-- The matrix of constant coefficients of the inverse is the inverse of the matrix of constant
coefficients. If `M` is not a unit, both sides are `0`. -/
@[simp] theorem map_constantCoeff_inverse (M : Matrix n n (WordSeries ι R)) :
    M⁻¹ʳ.map constantCoeff = (M.map constantCoeff)⁻¹ʳ := by
  simp only [← RingHom.mapMatrix_apply, map_ringInverse]

/-- The geometric series for matrices: if the entries of `N` have zero constant coefficient, the
coefficients of `(1 - N)⁻¹` at a word `w` are those of any partial sum of `∑ Nᵏ` with more than
`|w|` terms. -/
theorem map_coeff_inverse_one_sub (hN : N.map constantCoeff = 0) {w : FreeMonoid ι} {m : ℕ}
    (hm : w.toList.length < m) :
    (1 - N)⁻¹ʳ.map (coeff w) = ∑ k ∈ range m, (N ^ k).map (coeff w) := by
  have h := coeff_inverse_one_sub (f := matrixEquiv N) (by rw [constantCoeff_matrixEquiv, hN]) hm
  rw [← map_one matrixEquiv, ← map_sub, ← map_ringInverse] at h
  simpa only [← map_pow, coeff_matrixEquiv] using h

/-- If the matrix of constant coefficients of `M` is a unit, the linear system `B ᵥ* M = d` has
exactly one solution `B`, namely `d ᵥ* M⁻¹ʳ`. -/
theorem vecMul_eq_iff_eq_vecMul_inverse (hM : IsUnit (M.map constantCoeff))
    {B d : n → WordSeries ι R} : B ᵥ* M = d ↔ B = d ᵥ* M⁻¹ʳ := by
  obtain ⟨g, rfl⟩ := isUnit_iff_isUnit_map_constantCoeff.mpr hM
  rw [Ring.inverse_unit]
  exact GeneralLinearGroup.vecMul_eq_iff_eq_vecMul_inv g B d

/-- Let `S` be a ring of word series that contains the constants and is closed under inverses. If
the entries of a square matrix lie in `S`, so do the entries of its inverse. If the matrix is not a
unit, its inverse is `0`. -/
theorem inverse_apply_mem {S : Subring (WordSeries ι R)} (hC : ∀ r, C r ∈ S)
    (hS : ∀ f ∈ S, f⁻¹ʳ ∈ S) (hM : ∀ i j, M i j ∈ S) (i j : n) : M⁻¹ʳ i j ∈ S := by
  -- The constant coefficient is a surjective local homomorphism on `S`, hence local on matrices
  -- over `S`, and so is the inclusion of `S`, through which it factors.
  have : IsLocalHom (constantCoeff.comp S.subtype) := ⟨fun f hf => by
    have hf' := isUnit_iff_isUnit_constantCoeff.mpr hf
    exact ⟨⟨f, ⟨_, hS f f.property⟩, Subtype.ext (Ring.mul_inverse_cancel _ hf'),
      Subtype.ext (Ring.inverse_mul_cancel _ hf')⟩, rfl⟩⟩
  have : IsLocalHom ((constantCoeff.mapMatrix : Matrix n n (WordSeries ι R) →+* _).comp
      S.subtype.mapMatrix) := by
    rw [RingHom.mapMatrix_comp]
    exact RingHom.isLocalHom_mapMatrix_of_surjective _ fun r => ⟨⟨C r, hC r⟩, constantCoeff_C r⟩
  have := isLocalHom_of_comp (S.subtype.mapMatrix : Matrix n n S →+* _) constantCoeff.mapMatrix
  let N : Matrix n n S := .of fun i j => ⟨M i j, hM i j⟩
  have hN : S.subtype.mapMatrix N = M := by ext; simp [N]
  rw [← hN, ← map_ringInverse, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact (N⁻¹ʳ i j).property

end Ring

end TauCeti.WordSeries
