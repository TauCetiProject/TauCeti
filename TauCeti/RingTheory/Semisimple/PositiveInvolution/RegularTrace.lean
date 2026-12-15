/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Discriminant.Regular
public import TauCeti.RingTheory.Trace.Regular.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Norm.Basic
import TauCeti.Algebra.Quaternion.Basic
import TauCeti.LinearAlgebra.BilinearForm.OrthonormalBasis
import TauCeti.LinearAlgebra.Matrix.Trace.FrobeniusForm
import TauCeti.RingTheory.Semisimple.Wedderburn.Real

/-!
# Semisimple real algebras have involutions positive for the regular trace

Let `A` be a finite-dimensional real algebra. An involution `x ↦ star x` of `A` is positive for
the regular trace when the regular trace star form `(x, y) ↦ Tr(x * star y)`
(`Algebra.regularTraceStarForm`) is symmetric and positive definite. In a basis orthonormal for
this form the regular discriminant has absolute value one
(`Algebra.abs_regularDiscr_eq_one_of_toMatrix₂_eq_one`).

On a matrix algebra over `ℝ`, `ℂ` or the quaternions, the conjugate transpose is positive for the
regular trace (`Matrix.isSymm_regularTraceStarForm`, `Matrix.posDef_regularTraceStarForm`): left
multiplication by `xᴴ` is adjoint to left multiplication by `x` for the positive definite
symmetrized Frobenius form (`Matrix.frobeniusForm`).

Every finite-dimensional semisimple real algebra is, by the Artin–Wedderburn theorem over `ℝ`, a
product of such matrix algebras, so it has an involution positive for the regular trace.
Transporting an orthonormal basis gives
`IsSemisimpleRing.exists_basis_abs_regularDiscr_eq_one_and_norm_sq_le`: a semisimple real algebra
has a basis of regular discriminant `±1` in which `N(x) ^ 2 ≤ (‖x‖² / m) ^ m` for the regular norm
`N`, the Euclidean norm `‖x‖` of the coordinates of `x` and `m = dim A`. This is the inequality
behind the lower bound for the norm-body invariant of a rational division algebra.

## References

* D. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math. IHÉS 81
  (1995), §3, Lemmas 3.1–3.3, where the norm-body bound is obtained from Hadamard's inequality.
* D. Mumford, *Abelian varieties*, §21, for positive involutions on real semisimple algebras.
-/

public section

open Module LinearMap
open scoped Quaternion

namespace Algebra

variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

/-- **Orthonormal bases have unimodular regular discriminant.** In a basis orthonormal for a
symmetric regular trace star form, the regular discriminant is `1` or `-1`. -/
theorem abs_regularDiscr_eq_one_of_toMatrix₂_eq_one (hs : (regularTraceStarForm ℝ A).IsSymm)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Basis ι ℝ A}
    (hf : LinearMap.toMatrix₂ f f (regularTraceStarForm ℝ A) = 1) :
    |regularDiscr ℝ f| = 1 := by
  -- The Gram matrix of the regular trace form in `f` is the matrix of the involution.
  let σ : A →ₗ[ℝ] A :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun c y ↦ by rw [star_smul, star_trivial, RingHom.id_apply] }
  have hgram : (Matrix.of fun i j ↦ regularTraceForm ℝ A (f i) (f j)) = toMatrix f f σ := by
    ext i j
    rw [Matrix.of_apply, LinearMap.toMatrix_apply, LinearMap.BilinForm.repr_apply_eq_apply_basis hf,
      hs.eq]
    simp [σ]
  have hσ : σ * σ = 1 := LinearMap.ext fun y ↦ star_star y
  have hdet : LinearMap.det σ ^ 2 = 1 := by
    rw [sq, ← map_mul, hσ, map_one]
  rw [regularDiscr_def, hgram, LinearMap.det_toMatrix]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, hdet])

end Algebra

/-! ### Matrix algebras -/

namespace Matrix

open Algebra

variable {n K : Type*} [Fintype n] [DecidableEq n] [Ring K] [StarRing K] [Algebra ℝ K]
  [StarModule ℝ K] {τ : K →ₗ[ℝ] ℝ}

/-- **The conjugate transpose is symmetric for the regular trace.** Let `τ` be a real linear
functional on a real algebra `K` with involution such that `τ (a * star a) > 0` for `a ≠ 0`, for
instance the real part on `ℝ`, `ℂ` or the quaternions. Then the regular trace star form of the
conjugate transpose on `Matrix n n K` is symmetric. -/
theorem isSymm_regularTraceStarForm (hτp : ∀ a, a ≠ 0 → 0 < τ (a * star a)) :
    (regularTraceStarForm ℝ (Matrix n n K)).IsSymm :=
  isSymm_regularTraceStarForm_of_isAdjointPair isSymm_frobeniusForm (posDef_frobeniusForm hτp)
    isAdjointPair_frobeniusForm

/-- **The conjugate transpose is positive for the regular trace.** For `τ` as in
`Matrix.isSymm_regularTraceStarForm` and `K` finite-dimensional, the regular trace star form of the
conjugate transpose on `Matrix n n K` is positive definite. -/
theorem posDef_regularTraceStarForm [FiniteDimensional ℝ K]
    (hτp : ∀ a, a ≠ 0 → 0 < τ (a * star a)) :
    (regularTraceStarForm ℝ (Matrix n n K)).toQuadraticMap.PosDef :=
  posDef_regularTraceStarForm_of_isAdjointPair isSymm_frobeniusForm (posDef_frobeniusForm hτp)
    isAdjointPair_frobeniusForm

end Matrix

/-! ### Semisimple real algebras -/

open Algebra in
/-- The conjugate transpose is positive for the regular trace on a product of real, complex and
quaternionic matrix algebras, the shape of a semisimple real algebra. -/
private theorem isSymm_and_posDef_regularTraceStarForm_prod_pi_matrix {nR nC nH : ℕ}
    (dR : Fin nR → ℕ) (dC : Fin nC → ℕ) (dH : Fin nH → ℕ) :
    let M := (∀ i, Matrix (Fin (dR i)) (Fin (dR i)) ℝ) ×
      (∀ i, Matrix (Fin (dC i)) (Fin (dC i)) ℂ) × (∀ i, Matrix (Fin (dH i)) (Fin (dH i)) ℍ[ℝ])
    (regularTraceStarForm ℝ M).IsSymm ∧ (regularTraceStarForm ℝ M).toQuadraticMap.PosDef := by
  -- The real part, on `ℝ`, `ℂ` and the quaternions, satisfies the hypothesis on `τ`.
  have hrep {K : Type} [RCLike K] (a : K) (ha : a ≠ 0) : 0 < RCLike.reLm (a * star a) := by
    rw [RCLike.reLm_coe, RCLike.star_def, RCLike.mul_conj]
    simpa using pow_pos (norm_pos_iff.2 ha) 2
  have hHp (a : ℍ[ℝ]) (ha : a ≠ 0) : 0 < QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1) (a * star a) := by
    simpa [Quaternion.self_mul_star] using
      Quaternion.normSq_nonneg.lt_of_ne' (Quaternion.normSq_ne_zero.2 ha)
  exact ⟨isSymm_regularTraceStarForm_prod
      (isSymm_regularTraceStarForm_pi fun _ ↦ Matrix.isSymm_regularTraceStarForm (hrep (K := ℝ)))
      (isSymm_regularTraceStarForm_prod
        (isSymm_regularTraceStarForm_pi fun _ ↦ Matrix.isSymm_regularTraceStarForm (hrep (K := ℂ)))
        (isSymm_regularTraceStarForm_pi fun _ ↦ Matrix.isSymm_regularTraceStarForm hHp)),
    posDef_regularTraceStarForm_prod
      (posDef_regularTraceStarForm_pi fun _ ↦ Matrix.posDef_regularTraceStarForm (hrep (K := ℝ)))
      (posDef_regularTraceStarForm_prod
        (posDef_regularTraceStarForm_pi fun _ ↦ Matrix.posDef_regularTraceStarForm (hrep (K := ℂ)))
        (posDef_regularTraceStarForm_pi fun _ ↦ Matrix.posDef_regularTraceStarForm hHp))⟩

open Algebra in
/-- **Semisimple real algebras have unimodular bases controlling the norm.** A
finite-dimensional semisimple real algebra `A` of dimension `m` has a basis of regular
discriminant `±1` in whose coordinates `N(x) ^ 2 ≤ (‖x‖² / m) ^ m`, where `N` is the regular norm
and `‖x‖` is the Euclidean norm of the coordinate vector of `x`.

The basis is orthonormal for the regular trace star form of an involution positive for the regular
trace; such an involution is the conjugate transpose on each factor of the Artin–Wedderburn
decomposition of `A`. -/
theorem IsSemisimpleRing.exists_basis_abs_regularDiscr_eq_one_and_norm_sq_le (A : Type*) [Ring A]
    [Algebra ℝ A] [FiniteDimensional ℝ A] [IsSemisimpleRing A] :
    ∃ f : Module.Basis (Fin (Module.finrank ℝ A)) ℝ A, |regularDiscr ℝ f| = 1 ∧
      ∀ x, Algebra.norm ℝ x ^ 2 ≤
        ((∑ i, f.repr x i ^ 2) / Module.finrank ℝ A) ^ Module.finrank ℝ A := by
  classical
  obtain ⟨nR, nC, nH, dR, dC, dH, -, -, -, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_prod_pi_matrix_real_complex_quaternion A
  -- The conjugate transpose of each Artin–Wedderburn block is positive for the regular trace.
  obtain ⟨hs, hp⟩ := isSymm_and_posDef_regularTraceStarForm_prod_pi_matrix dR dC dH
  -- Transport an orthonormal basis of the product of matrix algebras back to `A`.
  obtain ⟨g, hg⟩ := LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one hs hp
  have hrank := e.toLinearEquiv.finrank_eq
  let f := (g.map e.symm.toLinearEquiv).reindex (finCongr hrank.symm)
  have hrepr (x : A) (i : Fin (Module.finrank ℝ A)) :
      f.repr x i = g.repr (e x) (finCongr hrank i) := by
    simp [f]
  refine ⟨f, ?_, fun x ↦ ?_⟩
  · have hf : (f : Fin _ → A) = (e.symm ∘ g) ∘ (finCongr hrank.symm).symm := by
      ext i
      simp [f]
    have hg' : regularDiscr ℝ (e.symm ∘ g) = regularDiscr ℝ g := by
      rw [regularDiscr_def, regularDiscr_def]
      congr 1
      ext i j
      exact regularTraceForm_algHom_apply e.symm.toAlgHom e.symm.injective hrank.symm _ _
    rw [hf, regularDiscr_reindex, hg']
    exact abs_regularDiscr_eq_one_of_toMatrix₂_eq_one hs hg
  · have hsq : regularTraceStarForm ℝ _ (e x) (e x) = ∑ j, g.repr (e x) j ^ 2 := by
      nth_rewrite 2 [← g.sum_repr (e x)]
      simp [LinearMap.BilinForm.repr_apply_eq_apply_basis hg, sq]
    have key := norm_sq_le_regularTraceStarForm_div_finrank_pow hs hp (e x)
    rw [← hrank, Algebra.norm_eq_of_algEquiv, hsq] at key
    convert key using 3
    rw [← (finCongr hrank).sum_comp]
    simp [hrepr]
