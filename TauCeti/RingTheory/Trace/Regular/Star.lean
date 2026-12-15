/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.Discriminant.Regular
import Mathlib.Analysis.RCLike.Basic
import Mathlib.RingTheory.Norm.Basic
import TauCeti.Algebra.Quaternion.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.BilinearForm.OrthonormalBasis
import TauCeti.LinearAlgebra.Matrix.Trace.Positive
import TauCeti.RingTheory.Semisimple.Wedderburn.Real

/-!
# Involutions that are positive for the regular trace

Let `A` be a finite-dimensional real algebra with an involution `x ↦ star x`, and let
`Tr(x) = Tr_ℝ(L_x)` be its regular trace, the trace of left multiplication on all of `A`. The
*regular trace star form* is the bilinear form `(x, y) ↦ Tr(x * star y)`
(`Algebra.regularTraceStarForm`). The involution is positive for the regular trace when this form
is symmetric and positive definite; then `A` is a Euclidean space in which left multiplication by
`star x` is the adjoint of left multiplication by `x`.

For such an involution, Hadamard's inequality bounds the regular norm by the regular trace:
`N(x) ^ 2 ≤ (Tr(x * star x) / m) ^ m` with `m = dim A`
(`Algebra.norm_sq_le_regularTraceStarForm_div_finrank_pow`). In a basis orthonormal for the form
the regular discriminant has absolute value one
(`Algebra.abs_regularDiscr_eq_one_of_toMatrix₂_eq_one`).

Every finite-dimensional semisimple real algebra has such an involution: by the Artin–Wedderburn
theorem over `ℝ` it is a product of matrix algebras over `ℝ`, `ℂ` and the quaternions, and the
conjugate transpose is positive on each of them (`Matrix.isSymm_regularTraceStarForm`,
`Matrix.posDef_regularTraceStarForm`) and hence on their product. Transporting an orthonormal basis
gives `IsSemisimpleRing.exists_basis_abs_regularDiscr_eq_one_and_norm_sq_le`: a semisimple real
algebra has a basis of regular discriminant `±1` in which `N(x) ^ 2 ≤ (‖x‖² / m) ^ m` for the
Euclidean norm `‖x‖` of the coordinates of `x`. This is the inequality behind the lower bound for
the norm-body invariant of a rational division algebra.

## References

* D. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math. IHÉS 81
  (1995), §3, Lemmas 3.1–3.3, where the norm-body bound is obtained from Hadamard's inequality.
* D. Mumford, *Abelian varieties*, §21, for positive involutions on real semisimple algebras.
-/

public section

open Module LinearMap
open scoped Quaternion

namespace Algebra

/-! ### The regular trace star form -/

section StarForm

variable (R A : Type*) [CommRing R] [StarRing R] [TrivialStar R] [Ring A] [Algebra R A]
  [StarRing A] [StarModule R A]

/-- The regular trace star form `(x, y) ↦ Tr(x * star y)` of an involution, where `Tr` is the
trace of left multiplication. -/
noncomputable def regularTraceStarForm : LinearMap.BilinForm R A :=
  LinearMap.mk₂ R (fun x y ↦ regularTraceForm R A x (star y))
    (fun x x' y ↦ by rw [map_add, LinearMap.add_apply])
    (fun c x y ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun x y y' ↦ by rw [star_add, map_add])
    (fun c x y ↦ by rw [star_smul, star_trivial, map_smul, smul_eq_mul])

variable {R A}

@[simp]
theorem regularTraceStarForm_apply (x y : A) :
    regularTraceStarForm R A x y = regularTraceForm R A x (star y) :=
  (rfl)

/-- Left multiplication by `star x` is adjoint to left multiplication by `x` for the regular trace
star form. -/
theorem isAdjointPair_regularTraceStarForm (x : A) :
    IsAdjointPair (regularTraceStarForm R A) (regularTraceStarForm R A) (lmul R A x)
      (lmul R A (star x)) := by
  intro a b
  -- `Tr((x * a) * star b) = Tr(a * (star b * x))` by cyclicity of the trace.
  simp only [coe_lmul_eq_mul, LinearMap.mul_apply', regularTraceStarForm_apply, star_mul, star_star,
    regularTraceForm_apply, map_mul]
  rw [mul_assoc, trace_mul_comm, mul_assoc]

end StarForm

section Real

variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]

variable [StarModule ℝ A]

/-- In a basis orthonormal for a form `β` for which left multiplication by `star x` is adjoint to
left multiplication by `x`, the regular trace star form is the Frobenius pairing of the matrices of
left multiplication: the matrix of `star y` is the transpose of the matrix of `y`. -/
private theorem regularTraceStarForm_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : LinearMap.BilinForm ℝ A} {f : Basis ι ℝ A} (hf : LinearMap.toMatrix₂ f f β = 1)
    (hadj : ∀ x : A, IsAdjointPair β β (lmul ℝ A x) (lmul ℝ A (star x))) (x y : A) :
    regularTraceStarForm ℝ A x y =
      (toMatrix f f (lmul ℝ A x) * (toMatrix f f (lmul ℝ A y)).transpose).trace := by
  rw [regularTraceStarForm_apply, regularTraceForm_apply, (hadj y).transpose_toMatrix hf,
    ← LinearMap.toMatrix_mul, ← map_mul, LinearMap.trace_eq_matrix_trace ℝ f]

variable [FiniteDimensional ℝ A]

/-- **A positive form adapted to the involution makes it positive for the regular trace.** If
`β` is a symmetric positive definite form on `A` for which left multiplication by `star x` is
adjoint to left multiplication by `x`, then the regular trace star form is symmetric. -/
theorem isSymm_regularTraceStarForm_of_isAdjointPair {β : LinearMap.BilinForm ℝ A}
    (hβ : β.IsSymm) (hβpos : β.toQuadraticMap.PosDef)
    (hadj : ∀ x : A, IsAdjointPair β β (lmul ℝ A x) (lmul ℝ A (star x))) :
    (regularTraceStarForm ℝ A).IsSymm := by
  classical
  obtain ⟨f, hf⟩ := LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one hβ hβpos
  refine ⟨fun x y ↦ ?_⟩
  rw [regularTraceStarForm_eq_trace hf hadj, regularTraceStarForm_eq_trace hf hadj,
    ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- If `β` is a symmetric positive definite form on `A` for which left multiplication by `star x`
is adjoint to left multiplication by `x`, then the regular trace star form is positive definite. -/
theorem posDef_regularTraceStarForm_of_isAdjointPair {β : LinearMap.BilinForm ℝ A}
    (hβ : β.IsSymm) (hβpos : β.toQuadraticMap.PosDef)
    (hadj : ∀ x : A, IsAdjointPair β β (lmul ℝ A x) (lmul ℝ A (star x))) :
    (regularTraceStarForm ℝ A).toQuadraticMap.PosDef := by
  classical
  obtain ⟨f, hf⟩ := LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one hβ hβpos
  intro x hx
  rw [LinearMap.BilinMap.toQuadraticMap_apply, regularTraceStarForm_eq_trace hf hadj,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  have hM : toMatrix f f (lmul ℝ A x) ≠ 0 := fun h ↦ hx <| by
    simpa using congrArg (· 1) ((LinearMap.toMatrix f f).map_eq_zero_iff.1 h)
  simpa using Matrix.map_trace_mul_conjTranspose_self_pos (AddMonoidHom.id ℝ)
    (fun a ha ↦ by simpa [star_trivial] using mul_self_pos.2 ha) hM

/-- **Hadamard's inequality for an involution positive for the regular trace.** The square of the
regular norm is at most the `m`-th power of `Tr(x * star x) / m`, where `m = dim A`. -/
theorem norm_sq_le_regularTraceStarForm_div_finrank_pow
    (hs : (regularTraceStarForm ℝ A).IsSymm) (hp : (regularTraceStarForm ℝ A).toQuadraticMap.PosDef)
    (x : A) :
    Algebra.norm ℝ x ^ 2 ≤ (regularTraceStarForm ℝ A x x / finrank ℝ A) ^ finrank ℝ A := by
  classical
  obtain ⟨f, hf⟩ := LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one hs hp
  set M := toMatrix f f (lmul ℝ A x)
  have hpsd : (M * M.transpose).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using M.posSemidef_self_mul_conjTranspose
  calc Algebra.norm ℝ x ^ 2 = (M * M.transpose).det := by
        rw [Matrix.det_mul, Matrix.det_transpose, Algebra.norm_apply, ← LinearMap.det_toMatrix f,
          sq]
    _ ≤ ((M * M.transpose).trace / Fintype.card (Fin (finrank ℝ A))) ^
          Fintype.card (Fin (finrank ℝ A)) := hpsd.det_le_trace_div_card_pow
    _ = _ := by
        rw [← regularTraceStarForm_eq_trace hf isAdjointPair_regularTraceStarForm, Fintype.card_fin]

omit [FiniteDimensional ℝ A] in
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

end Real

/-! ### Products -/

section Product

variable {A B : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] [FiniteDimensional ℝ A]
  [Ring B] [Algebra ℝ B] [StarRing B] [StarModule ℝ B] [FiniteDimensional ℝ B]

/-- The regular trace star form of a product is the sum of those of the factors. -/
theorem regularTraceStarForm_prod_apply (x y : A × B) :
    regularTraceStarForm ℝ (A × B) x y =
      regularTraceStarForm ℝ A x.1 y.1 + regularTraceStarForm ℝ B x.2 y.2 := by
  simp only [regularTraceStarForm_apply, regularTraceForm_prod_apply, Prod.fst_star, Prod.snd_star]

/-- An involution symmetric for the regular trace on both factors is so on the product. -/
theorem isSymm_regularTraceStarForm_prod (hA : (regularTraceStarForm ℝ A).IsSymm)
    (hB : (regularTraceStarForm ℝ B).IsSymm) : (regularTraceStarForm ℝ (A × B)).IsSymm :=
  ⟨fun x y ↦ by simp only [regularTraceStarForm_prod_apply, hA.eq x.1, hB.eq x.2]⟩

/-- An involution positive for the regular trace on both factors is so on the product. -/
theorem posDef_regularTraceStarForm_prod (hA : (regularTraceStarForm ℝ A).toQuadraticMap.PosDef)
    (hB : (regularTraceStarForm ℝ B).toQuadraticMap.PosDef) :
    (regularTraceStarForm ℝ (A × B)).toQuadraticMap.PosDef := by
  intro x hx
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, regularTraceStarForm_prod_apply] at hA hB ⊢
  rcases eq_or_ne x.1 0 with h1 | h1
  · have h2 : x.2 ≠ 0 := fun h2 ↦ hx (Prod.ext h1 h2)
    simpa [h1] using hB _ h2
  · exact add_pos_of_pos_of_nonneg (hA _ h1) (hB.nonneg _)

variable {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra ℝ (A i)]
  [∀ i, StarRing (A i)] [∀ i, StarModule ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]

/-- The regular trace star form of a finite product is the sum of those of the factors. -/
theorem regularTraceStarForm_pi_apply [Fintype ι] (x y : ∀ i, A i) :
    regularTraceStarForm ℝ (∀ i, A i) x y = ∑ i, regularTraceStarForm ℝ (A i) (x i) (y i) := by
  simp only [regularTraceStarForm_apply, regularTraceForm_pi_apply, Pi.star_apply]

/-- An involution symmetric for the regular trace on every factor is so on a finite product. -/
theorem isSymm_regularTraceStarForm_pi [Finite ι]
    (h : ∀ i, (regularTraceStarForm ℝ (A i)).IsSymm) :
    (regularTraceStarForm ℝ (∀ i, A i)).IsSymm := by
  have := Fintype.ofFinite ι
  exact ⟨fun x y ↦ by simp only [regularTraceStarForm_pi_apply, (h _).eq (x _)]⟩

/-- An involution positive for the regular trace on every factor is so on a finite product. -/
theorem posDef_regularTraceStarForm_pi [Finite ι]
    (h : ∀ i, (regularTraceStarForm ℝ (A i)).toQuadraticMap.PosDef) :
    (regularTraceStarForm ℝ (∀ i, A i)).toQuadraticMap.PosDef := by
  have := Fintype.ofFinite ι
  intro x hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, regularTraceStarForm_pi_apply] at h ⊢
  exact Finset.sum_pos' (fun j _ ↦ (h j).nonneg (x j)) ⟨i, Finset.mem_univ _, h i _ hi⟩

end Product

end Algebra

/-! ### Matrix algebras -/

namespace Matrix

open Algebra

open scoped Matrix

variable {n K : Type*} [Fintype n] [Ring K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K]

/-- The symmetrized real Frobenius form `(y, z) ↦ τ (tr (yᴴ * z)) + τ (tr (zᴴ * y))` of a real
linear functional `τ`. -/
private noncomputable def realFrobeniusForm (τ : K →ₗ[ℝ] ℝ) :
    LinearMap.BilinForm ℝ (Matrix n n K) :=
  LinearMap.mk₂ ℝ (fun y z ↦ τ (yᴴ * z).trace + τ (zᴴ * y).trace)
    (fun y y' z ↦ by
      simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, map_add]
      abel)
    (fun c y z ↦ by
      simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        map_smul, smul_eq_mul, mul_add])
    (fun y z z' ↦ by
      simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, map_add]
      abel)
    (fun c y z ↦ by
      simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        map_smul, smul_eq_mul, mul_add])

variable {τ : K →ₗ[ℝ] ℝ}

private theorem realFrobeniusForm_apply (y z : Matrix n n K) :
    realFrobeniusForm τ y z = τ (yᴴ * z).trace + τ (zᴴ * y).trace :=
  (rfl)

private theorem isSymm_realFrobeniusForm : (realFrobeniusForm (n := n) τ).IsSymm :=
  ⟨fun y z ↦ by rw [realFrobeniusForm_apply, realFrobeniusForm_apply, add_comm]⟩

private theorem posDef_realFrobeniusForm (hτp : ∀ a, a ≠ 0 → 0 < τ (a * star a)) :
    (realFrobeniusForm (n := n) τ).toQuadraticMap.PosDef := by
  intro y hy
  have h := map_trace_mul_conjTranspose_self_pos τ hτp (x := yᴴ) (by simpa using hy)
  rw [conjTranspose_conjTranspose] at h
  simpa [realFrobeniusForm_apply] using add_pos h h

variable [DecidableEq n]

private theorem isAdjointPair_realFrobeniusForm (x : Matrix n n K) :
    LinearMap.IsAdjointPair (realFrobeniusForm τ) (realFrobeniusForm τ) (lmul ℝ _ x)
      (lmul ℝ _ (star x)) := by
  intro y z
  simp only [coe_lmul_eq_mul, LinearMap.mul_apply', realFrobeniusForm_apply, conjTranspose_mul,
    star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]

variable [FiniteDimensional ℝ K]

/-- **The conjugate transpose is symmetric for the regular trace.** Let `τ` be a real linear
functional on a finite-dimensional real algebra `K` with involution such that `τ (a * star a) > 0`
for `a ≠ 0`, for instance the real part on `ℝ`, `ℂ` or the quaternions. Then the regular trace
star form of the conjugate transpose on `Matrix n n K` is symmetric. -/
theorem isSymm_regularTraceStarForm (hτp : ∀ a, a ≠ 0 → 0 < τ (a * star a)) :
    (regularTraceStarForm ℝ (Matrix n n K)).IsSymm :=
  isSymm_regularTraceStarForm_of_isAdjointPair isSymm_realFrobeniusForm
    (posDef_realFrobeniusForm hτp) isAdjointPair_realFrobeniusForm

/-- **The conjugate transpose is positive for the regular trace.** For `τ` as in
`Matrix.isSymm_regularTraceStarForm`, the regular trace star form of the conjugate transpose on
`Matrix n n K` is positive definite. -/
theorem posDef_regularTraceStarForm (hτp : ∀ a, a ≠ 0 → 0 < τ (a * star a)) :
    (regularTraceStarForm ℝ (Matrix n n K)).toQuadraticMap.PosDef :=
  posDef_regularTraceStarForm_of_isAdjointPair isSymm_realFrobeniusForm
    (posDef_realFrobeniusForm hτp) isAdjointPair_realFrobeniusForm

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
    rw [RCLike.reLm_coe, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact pow_pos (norm_pos_iff.2 ha) 2
  have hHp (a : ℍ[ℝ]) (ha : a ≠ 0) : 0 < QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1) (a * star a) := by
    rw [QuaternionAlgebra.reₗ_apply, Quaternion.self_mul_star, Quaternion.re_coe]
    exact Quaternion.normSq_nonneg.lt_of_ne' (Quaternion.normSq_ne_zero.2 ha)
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
