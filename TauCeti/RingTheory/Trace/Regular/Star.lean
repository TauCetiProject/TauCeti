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
public import TauCeti.RingTheory.Trace.Regular
import Mathlib.RingTheory.Norm.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.BilinearForm.OrthonormalBasis
import TauCeti.LinearAlgebra.Matrix.Trace.Positive
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Involutions that are positive for the regular trace

Let `A` be a finite-dimensional real algebra with an involution `x ↦ star x`, and let
`Tr(x) = Tr_ℝ(L_x)` be its regular trace, the trace of left multiplication on all of `A`. The
*regular trace star form* is the bilinear form `(x, y) ↦ Tr(x * star y)`
(`Algebra.regularTraceStarForm`, defined over any commutative ring with trivial involution). On a
finite product it is the sum of the forms of the factors
(`Algebra.regularTraceStarForm_prod_apply`, `Algebra.regularTraceStarForm_pi_apply`). The
involution is positive for the regular trace when this form is symmetric and positive definite;
then `A` is a Euclidean space in which left multiplication by `star x` is the adjoint of left
multiplication by `x`.

An involution is positive for the regular trace as soon as some symmetric positive definite form
makes left multiplication by `star x` adjoint to left multiplication by `x`
(`Algebra.isSymm_regularTraceStarForm_of_isAdjointPair`,
`Algebra.posDef_regularTraceStarForm_of_isAdjointPair`), and positivity passes to finite products
(`Algebra.posDef_regularTraceStarForm_prod`, `Algebra.posDef_regularTraceStarForm_pi`). For such
an involution, Hadamard's inequality bounds the regular norm by the regular trace:
`N(x) ^ 2 ≤ (Tr(x * star x) / m) ^ m` with `m = dim A`
(`Algebra.norm_sq_le_regularTraceStarForm_div_finrank_pow`).

The conjugate transpose on matrix algebras over `ℝ`, `ℂ` and the quaternions is such an
involution; this, and the resulting bound for semisimple real algebras, is proved in
`TauCeti.RingTheory.Semisimple.PositiveInvolution.RegularTrace`.

## References

* D. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math. IHÉS 81
  (1995), §3, Lemmas 3.1–3.3, where the norm-body bound is obtained from Hadamard's inequality.
-/

public section

open Module LinearMap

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

/-- An involution can only be positive for the regular trace of a finite-dimensional algebra: in
infinite dimension the regular trace vanishes. -/
private theorem finiteDimensional_of_posDef_regularTraceStarForm
    (hp : (regularTraceStarForm ℝ A).toQuadraticMap.PosDef) : FiniteDimensional ℝ A := by
  by_contra hfin
  have : Nontrivial A := not_subsingleton_iff_nontrivial.1 fun _ ↦ hfin inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  simpa [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin] using hp x hx

/-- **A positive form adapted to the involution makes the regular trace star form symmetric.** If
`β` is a symmetric positive definite form on `A` for which left multiplication by `star x` is
adjoint to left multiplication by `x`, then the regular trace star form is symmetric. -/
theorem isSymm_regularTraceStarForm_of_isAdjointPair {β : LinearMap.BilinForm ℝ A}
    (hβ : β.IsSymm) (hβpos : β.toQuadraticMap.PosDef)
    (hadj : ∀ x : A, IsAdjointPair β β (lmul ℝ A x) (lmul ℝ A (star x))) :
    (regularTraceStarForm ℝ A).IsSymm := by
  classical
  by_cases hfin : FiniteDimensional ℝ A
  · obtain ⟨f, hf⟩ := LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one hβ hβpos
    refine ⟨fun x y ↦ ?_⟩
    rw [regularTraceStarForm_eq_trace hf hadj, regularTraceStarForm_eq_trace hf hadj,
      ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  · -- In infinite dimension the regular trace, hence the form, vanishes.
    exact ⟨fun x y ↦ by simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin]⟩

/-- If `β` is a symmetric positive definite form on a finite-dimensional real algebra `A` for which
left multiplication by `star x` is adjoint to left multiplication by `x`, then the regular trace
star form is positive definite. -/
theorem posDef_regularTraceStarForm_of_isAdjointPair [FiniteDimensional ℝ A]
    {β : LinearMap.BilinForm ℝ A} (hβ : β.IsSymm) (hβpos : β.toQuadraticMap.PosDef)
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
  have := finiteDimensional_of_posDef_regularTraceStarForm hp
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

end Real

/-! ### Products -/

section Product

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]

section General

variable {A B : Type*} [Ring A] [Algebra R A] [StarRing A] [StarModule R A] [Module.Free R A]
  [Module.Finite R A] [Ring B] [Algebra R B] [StarRing B] [StarModule R B] [Module.Free R B]
  [Module.Finite R B]

/-- The regular trace star form of a product is the sum of those of the factors. -/
theorem regularTraceStarForm_prod_apply (x y : A × B) :
    regularTraceStarForm R (A × B) x y =
      regularTraceStarForm R A x.1 y.1 + regularTraceStarForm R B x.2 y.2 := by
  simp only [regularTraceStarForm_apply, regularTraceForm_prod_apply, Prod.fst_star, Prod.snd_star]

/-- An involution symmetric for the regular trace on both factors is so on the product. -/
theorem isSymm_regularTraceStarForm_prod (hA : (regularTraceStarForm R A).IsSymm)
    (hB : (regularTraceStarForm R B).IsSymm) : (regularTraceStarForm R (A × B)).IsSymm :=
  ⟨fun x y ↦ by simp only [regularTraceStarForm_prod_apply, hA.eq x.1, hB.eq x.2]⟩

variable {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
  [∀ i, StarRing (A i)] [∀ i, StarModule R (A i)] [∀ i, Module.Free R (A i)]
  [∀ i, Module.Finite R (A i)]

/-- The regular trace star form of a finite product is the sum of those of the factors. -/
theorem regularTraceStarForm_pi_apply [Fintype ι] (x y : ∀ i, A i) :
    regularTraceStarForm R (∀ i, A i) x y = ∑ i, regularTraceStarForm R (A i) (x i) (y i) := by
  simp only [regularTraceStarForm_apply, regularTraceForm_pi_apply, Pi.star_apply]

/-- An involution symmetric for the regular trace on every factor is so on a finite product. -/
theorem isSymm_regularTraceStarForm_pi [Finite ι]
    (h : ∀ i, (regularTraceStarForm R (A i)).IsSymm) :
    (regularTraceStarForm R (∀ i, A i)).IsSymm := by
  have := Fintype.ofFinite ι
  exact ⟨fun x y ↦ by simp only [regularTraceStarForm_pi_apply, (h _).eq (x _)]⟩

end General

variable {A B : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]
  [Ring B] [Algebra ℝ B] [StarRing B] [StarModule ℝ B]

/-- An involution positive for the regular trace on both factors is so on the product. -/
theorem posDef_regularTraceStarForm_prod (hA : (regularTraceStarForm ℝ A).toQuadraticMap.PosDef)
    (hB : (regularTraceStarForm ℝ B).toQuadraticMap.PosDef) :
    (regularTraceStarForm ℝ (A × B)).toQuadraticMap.PosDef := by
  have := finiteDimensional_of_posDef_regularTraceStarForm hA
  have := finiteDimensional_of_posDef_regularTraceStarForm hB
  intro x hx
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, regularTraceStarForm_prod_apply] at hA hB ⊢
  rcases eq_or_ne x.1 0 with h1 | h1
  · have h2 : x.2 ≠ 0 := fun h2 ↦ hx (Prod.ext h1 h2)
    simpa [h1] using hB _ h2
  · exact add_pos_of_pos_of_nonneg (hA _ h1) (hB.nonneg _)

variable {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra ℝ (A i)]
  [∀ i, StarRing (A i)] [∀ i, StarModule ℝ (A i)]

/-- An involution positive for the regular trace on every factor is so on a finite product. -/
theorem posDef_regularTraceStarForm_pi [Finite ι]
    (h : ∀ i, (regularTraceStarForm ℝ (A i)).toQuadraticMap.PosDef) :
    (regularTraceStarForm ℝ (∀ i, A i)).toQuadraticMap.PosDef := by
  have := Fintype.ofFinite ι
  have := fun i ↦ finiteDimensional_of_posDef_regularTraceStarForm (h i)
  intro x hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, regularTraceStarForm_pi_apply] at h ⊢
  exact Finset.sum_pos' (fun j _ ↦ (h j).nonneg (x j)) ⟨i, Finset.mem_univ _, h i _ hi⟩

end Product

end Algebra
