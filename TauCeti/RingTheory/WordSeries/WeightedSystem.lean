/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Algebraic
public import TauCeti.RingTheory.WordSeries.Schutzenberger
public import Mathlib.Data.Matrix.Basic
import TauCeti.RingTheory.WordSeries.Matrix

/-!
# Hadamard products of rational and algebraic series

The Hadamard product of a rational and an algebraic series in noncommuting letters is algebraic,
over every commutative ring and every alphabet. More generally, over a commutative semiring the
Hadamard product of a recognizable and an algebraic series is algebraic.

Let `μ` be a multiplicative family of square matrices `μ(w)`, indexed by the words `w`. Weighting
the coefficients of a series `f` by `μ` gives the matrix of series whose entry `(s, t)` has the
coefficient `μ(w) s t * ⟨f, w⟩` at `w`. This is an algebra homomorphism in `f`. An algebraic system
is weighted by replacing each letter `x` by the matrix `μ(x) x` and each unknown `z` by a matrix of
new unknowns `z^(s, t)`. The weighted system of a proper system is proper, and its solution consists
of the entries of the weighted solution. So the weighted series of an algebraic series are
algebraic, and the Hadamard product with the series of a linear representation `(μ, λ, γ)` is a
linear combination of them.

## Main definitions

* `TauCeti.WordSeries.weightMatrix`: the matrix of series obtained by weighting the coefficients of
  a series by a multiplicative family of matrices.
* `TauCeti.WordSeries.systemWeightMatrix`: the corresponding substitution of matrices for the
  letters and unknowns of the right sides of an algebraic system.

## Main results

* `TauCeti.WordSeries.IsProperSystem.systemWeightMatrix` and
  `TauCeti.WordSeries.IsSolution.systemWeightMatrix`: the weighted system of a proper system is
  proper, and it is solved by the weighted solution.
* `TauCeti.WordSeries.IsAlgebraicSeries.weightMatrix`: the entries of the weighted matrix of an
  algebraic series are algebraic.
* `TauCeti.WordSeries.IsRecognizable.isAlgebraicSeries_hadamard` and
  `TauCeti.WordSeries.IsRational.isAlgebraicSeries_hadamard`: the Hadamard product of a recognizable
  or rational series and an algebraic series is algebraic.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Proposition 6.6.12 and its proof, over a field and a finite alphabet.
* A. Salomaa, M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*, Springer, 1978,
  Chapter IV.
* The definitions and the proof are adapted from the Axiom formalization of Stanley's book,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0):
  `NCPowerSeries.weightMatrixAlgHom`, `matrixSystemLetter`, `matrixSystem`,
  `IsProperAlgebraicSystem.matrixSystem`, `mapMatrix_substNC_comp_lift_matrixSystemLetter`,
  `isProperAlgebraicSystem_matrixSystem_and_isAlgSystemSolution` and `isAlgebraicNC_hadamard` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Hadamard.lean`. Properness is proved here with the
  affine part of a polynomial instead of the grading by word length.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

variable {ι κ σ R : Type*} [Fintype σ] [DecidableEq σ]

section CommSemiring

variable [CommSemiring R] (μ : FreeMonoid ι →* Matrix σ σ R)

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

/-- The substitution that weights the right sides of an algebraic system by a multiplicative family
`μ` of matrices: the `R`-algebra homomorphism that sends each letter `xᵢ = Sum.inl i` to the matrix
`μ(xᵢ) xᵢ` and each unknown `zⱼ = Sum.inr j` to the matrix of the new unknowns
`Sum.inr (j, s, t)`. -/
def systemWeightMatrix :
    FreeAlgebra R (ι ⊕ κ) →ₐ[R] Matrix σ σ (FreeAlgebra R (ι ⊕ κ × σ × σ)) :=
  FreeAlgebra.lift R (Sum.elim
    (fun i => Matrix.of fun s t => μ (.of i) s t • FreeAlgebra.ι R (.inl i))
    fun j => Matrix.of fun s t => FreeAlgebra.ι R (.inr (j, s, t)))

theorem systemWeightMatrix_def : systemWeightMatrix (κ := κ) μ =
    FreeAlgebra.lift R (Sum.elim
      (fun i => Matrix.of fun s t => μ (.of i) s t • FreeAlgebra.ι R (.inl i))
      fun j => Matrix.of fun s t => FreeAlgebra.ι R (.inr (j, s, t))) := (rfl)

@[simp] theorem systemWeightMatrix_ι_inl (i : ι) (s t : σ) :
    systemWeightMatrix (κ := κ) μ (FreeAlgebra.ι R (.inl i)) s t =
      μ (.of i) s t • FreeAlgebra.ι R (Sum.inl i) := by simp [systemWeightMatrix]

@[simp] theorem systemWeightMatrix_ι_inr (j : κ) (s t : σ) :
    systemWeightMatrix (ι := ι) μ (FreeAlgebra.ι R (.inr j)) s t =
      FreeAlgebra.ι R (Sum.inr (α := ι) (j, s, t)) := by
  simp [systemWeightMatrix]

/-- Substituting the entries of the weighted matrices of the series `r j` for the new unknowns is
substituting the series `r j` for the original unknowns and then weighting. -/
@[simp] theorem substSystem_systemWeightMatrix (r : κ → WordSeries ι R)
    (q : FreeAlgebra R (ι ⊕ κ)) (s t : σ) :
    substSystem (fun k : κ × σ × σ => weightMatrix μ (r k.1) k.2.1 k.2.2)
      (systemWeightMatrix μ q s t) = weightMatrix μ (substSystem r q) s t := by
  suffices h : (substSystem fun k : κ × σ × σ => weightMatrix μ (r k.1) k.2.1 k.2.2).mapMatrix.comp
      (systemWeightMatrix μ) = (weightMatrix μ).comp (substSystem r) by
    simpa only [AlgHom.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_apply] using
      congr_fun₂ (DFunLike.congr_fun h q) s t
  ext (i | j) s t : 4 <;> simp

/-- The affine parts of the entries of the weighted matrix of a polynomial: the constant term is
multiplied by the entries of the identity matrix, and the coefficient of the unknown `zⱼ` becomes
the coefficient of the new unknown `Sum.inr (j, s, t)`. -/
@[simp] theorem affinePart_systemWeightMatrix (q : FreeAlgebra R (ι ⊕ κ)) (s t : σ) :
    affinePart (systemWeightMatrix μ q s t) =
      .inl ((1 : Matrix σ σ R) s t * (affinePart q).fst) +
        .inr ((affinePart q).snd.mapDomain (·, s, t)) := by
  -- The right sides are the entries of a homomorphism on the square-zero extension.
  let φ : (κ →₀ R) →ₗ[R] Matrix σ σ (TrivSqZeroExt R (κ × σ × σ →₀ R)) :=
    (Matrix.ofLinearEquiv R).toLinearMap ∘ₗ
      .pi fun s => .pi fun t => TrivSqZeroExt.inrHom R _ ∘ₗ Finsupp.lmapDomain R R (·, s, t)
  have hφ (c d) : φ c * φ d = 0 := by ext : 3 <;> simp [φ, Matrix.mul_apply]
  have h : affinePart.mapMatrix.comp (systemWeightMatrix μ) =
      (TrivSqZeroExt.liftEquivOfComm ⟨φ, hφ⟩).comp (affinePart (ι := ι)) := by
    ext (i | j) s t : 4 <;> simp [φ]
  replace h := congr_fun₂ (DFunLike.congr_fun h q) s t
  simp only [AlgHom.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_apply] at h
  rw [h]
  rcases eq_or_ne s t with rfl | hst <;>
    simp [φ, TrivSqZeroExt.lift_def, Matrix.algebraMap_matrix_apply,
      TrivSqZeroExt.algebraMap_eq_inl, *]

/-- The weighted system of a proper system is proper. -/
theorem IsProperSystem.systemWeightMatrix {p : κ → FreeAlgebra R (ι ⊕ κ)} (hp : IsProperSystem p) :
    IsProperSystem fun k : κ × σ × σ => WordSeries.systemWeightMatrix μ (p k.1) k.2.1 k.2.2 :=
  isProperSystem_iff_affinePart_eq_zero.2 fun k =>
    by simp [-fst_affinePart, isProperSystem_iff_affinePart_eq_zero.1 hp k.1]

/-- The weighted system is solved by the entries of the weighted matrices of a solution. -/
theorem IsSolution.systemWeightMatrix {p : κ → FreeAlgebra R (ι ⊕ κ)} {r : κ → WordSeries ι R}
    (hr : IsSolution p r) :
    IsSolution (fun k : κ × σ × σ => WordSeries.systemWeightMatrix μ (p k.1) k.2.1 k.2.2)
      fun k => weightMatrix μ (r k.1) k.2.1 k.2.2 where
  constantCoeff_eq_zero k := by simp [hr.constantCoeff_eq_zero]
  eq_substSystem k := by simp [← hr.eq_substSystem]

variable {f g : WordSeries ι R}

/-- The entries of the weighted matrix of an algebraic series are algebraic. -/
theorem IsAlgebraicSeries.weightMatrix (hf : IsAlgebraicSeries f) (s t : σ) :
    IsAlgebraicSeries (WordSeries.weightMatrix μ f s t) := by
  obtain ⟨κ, _, p, r, k, hp, hr, hf⟩ := isAlgebraicSeries_def.1 hf
  have h := (hr.systemWeightMatrix μ).isAlgebraicSeries (hp.systemWeightMatrix μ) (k, s, t)
  refine (isAlgebraicSeries_congr fun w hw => ?_).1 h
  rw [coeff_weightMatrix, coeff_weightMatrix, ← hf]
  simp [hw]

/-- The Hadamard product with the series of a linear representation `(μ, λ, γ)` is the linear
combination of the entries of the weighted matrix with the coefficients `λ s * γ t`. -/
theorem LinearRepresentation.toSeries_hadamard (L : LinearRepresentation ι R σ)
    (g : WordSeries ι R) :
    hadamard L.toSeries g = ∑ s, ∑ t, (L.row s * L.col t) • WordSeries.weightMatrix L.μ g s t := by
  ext w
  simp [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc,
    mul_left_comm]

/-- The Hadamard product of a recognizable and an algebraic series is algebraic. -/
theorem IsRecognizable.isAlgebraicSeries_hadamard (hf : IsRecognizable f)
    (hg : IsAlgebraicSeries g) : IsAlgebraicSeries (WordSeries.hadamard f g) := by
  obtain ⟨σ, _, _, L, rfl⟩ := isRecognizable_def.1 hf
  rw [L.toSeries_hadamard]
  exact .sum fun s _ => .sum fun t _ => (hg.weightMatrix L.μ s t).smul _

end CommSemiring

/-- **Rational times algebraic**: over a commutative ring, the Hadamard product of a rational and an
algebraic series is algebraic. -/
theorem IsRational.isAlgebraicSeries_hadamard [CommRing R] {f g : WordSeries ι R}
    (hf : IsRational f) (hg : IsAlgebraicSeries g) : IsAlgebraicSeries (WordSeries.hadamard f g) :=
  hf.isRecognizable.isAlgebraicSeries_hadamard hg

end TauCeti.WordSeries
