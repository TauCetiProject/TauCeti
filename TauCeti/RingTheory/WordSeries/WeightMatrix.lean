/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Hadamard
public import Mathlib.Data.Matrix.Basic
import TauCeti.RingTheory.WordSeries.Matrix

/-!
# Weighting a word series by a multiplicative family of matrices

Let `μ` be a multiplicative family of square matrices `μ(w)`, indexed by the words `w`. Weighting
the coefficients of a series `f` in noncommuting letters by `μ` gives the matrix of series whose
entry `(s, t)` has the coefficient `μ(w) s t * ⟨f, w⟩` at `w`. This is an algebra homomorphism in
`f`. The Hadamard product with the series of a linear representation `(μ, λ, γ)` is a linear
combination of the entries of this matrix.

## Main definitions

* `TauCeti.WordSeries.weightMatrix`: the matrix of series obtained by weighting the coefficients of
  a series by a multiplicative family of matrices.

## Main results

* `TauCeti.WordSeries.coeff_weightMatrix`: the coefficients of the entries of the weighted matrix.
* `TauCeti.WordSeries.LinearRepresentation.toSeries_hadamard`: the Hadamard product with the series
  of a linear representation, as a linear combination of the entries of the weighted matrix.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  proof of Proposition 6.6.12, over a field and a finite alphabet.
* The definition is adapted from the Axiom formalization of Stanley's book,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0):
  `NCPowerSeries.weightMatrixAlgHom` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Hadamard.lean`. The linear combination is a step
  of the proof of `isAlgebraicNC_hadamard` in the same file.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

variable {ι σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

section weightMatrix

variable (μ : FreeMonoid ι →* Matrix σ σ R)

/-- The linear map underlying `TauCeti.WordSeries.weightMatrix`. -/
private def weightLinearMap : WordSeries ι R →ₗ[R] Matrix σ σ (WordSeries ι R) :=
  (Matrix.ofLinearEquiv R).toLinearMap ∘ₗ
    .pi fun s => .pi fun t => hadamardBilin (mk fun w => μ w s t)

/-- Under `TauCeti.WordSeries.matrixEquiv`, weighting multiplies the coefficient at `w` by the
matrix `μ w`. -/
private theorem coeff_matrixEquiv_weightLinearMap (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (matrixEquiv (weightLinearMap μ f)) = coeff w f • μ w := by
  ext s t
  simp [weightLinearMap, mul_comm]

/-- The matrix of series obtained by weighting the coefficients of a series by a multiplicative
family `μ` of matrices, as an `R`-algebra homomorphism: the entry `(s, t)` of the image of `f` has
the coefficient `μ w s t * coeff w f` at the word `w`. -/
def weightMatrix : WordSeries ι R →ₐ[R] Matrix σ σ (WordSeries ι R) :=
  AlgHom.ofLinearMap (weightLinearMap μ)
    (matrixEquiv.injective <| by
      ext w : 1
      rw [coeff_matrixEquiv_weightLinearMap, map_one]
      rcases eq_or_ne w 1 with rfl | hw <;> simp [*])
    fun f g => matrixEquiv.injective <| by
      ext w : 1
      rw [map_mul matrixEquiv, coeff_mul]
      simp only [coeff_matrixEquiv_weightLinearMap, coeff_mul, Finset.sum_smul,
        smul_mul_smul_comm, ← map_mul μ]
      exact Finset.sum_congr rfl fun p hp => by rw [Finset.mem_mulAntidiagonal.1 hp]

/-- The entries of the weighted matrix of `f` are Hadamard products with `f`. -/
theorem weightMatrix_apply (f : WordSeries ι R) (s t : σ) :
    weightMatrix μ f s t = hadamard (mk fun w => μ w s t) f := by
  simp [weightMatrix, weightLinearMap]

@[simp] theorem coeff_weightMatrix (f : WordSeries ι R) (s t : σ) (w : FreeMonoid ι) :
    coeff w (weightMatrix μ f s t) = μ w s t * coeff w f := by
  simp [weightMatrix_apply]

@[simp] theorem constantCoeff_weightMatrix (f : WordSeries ι R) (s t : σ) :
    constantCoeff (weightMatrix μ f s t) = (1 : Matrix σ σ R) s t * constantCoeff f := by
  simp [constantCoeff_apply]

/-- The weighted matrix of a constant is the scalar matrix of this constant. -/
@[simp] theorem weightMatrix_C (r : R) : weightMatrix μ (C r) = Matrix.diagonal fun _ => C r := by
  simpa only [algebraMap_eq_C, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def] using
    (weightMatrix μ).commutes r

/-- The weighted matrix of a multiple `r w` of a word is `r μ(w) w`. -/
@[simp] theorem weightMatrix_monomial (w : FreeMonoid ι) (r : R) (s t : σ) :
    weightMatrix μ (monomial w r) s t = monomial w (μ w s t * r) := by
  simp [weightMatrix_apply]

/-- The weighted matrix of a letter `x` is `μ(x) x`. -/
@[simp] theorem weightMatrix_X (i : ι) (s t : σ) :
    weightMatrix μ (X i) s t = μ (.of i) s t • X i := by
  ext w
  by_cases hw : w = .of i <;> simp [hw]

end weightMatrix

/-- The Hadamard product with the series of a linear representation `(μ, λ, γ)` is the linear
combination of the entries of the weighted matrix with the coefficients `λ s * γ t`. -/
theorem LinearRepresentation.toSeries_hadamard (L : LinearRepresentation ι R σ)
    (g : WordSeries ι R) :
    hadamard L.toSeries g = ∑ s, ∑ t, (L.row s * L.col t) • WordSeries.weightMatrix L.μ g s t := by
  ext w
  simp [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc,
    mul_left_comm]

end TauCeti.WordSeries
