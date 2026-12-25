/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Module
public import TauCeti.LinearAlgebra.Matrix.Triangular.Coordinates
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Topology.Discrete

/-!
# Continuous matrix actions and block maps over a topological module

A matrix `A : Matrix κ ι R` acts on vectors `x : ι → M` with entries in an additive monoid `M` on
which `R` acts additively by `k ↦ ∑ i, A k i • x i`. When `M` is a topological additive monoid on
which each scalar acts continuously, this is the continuous additive map
`Matrix.smulVecHom A M : (ι → M) →ₜ+ (κ → M)`. When `M` is an `R`-module it is functorial in the
matrix (`Matrix.smulVecHom_one`, `Matrix.smulVecHom_mul`), so the iterates of the map of a square
matrix are the maps of its powers (`Matrix.iterate_smulVecHom`), and pairing an image with a row
vector `w` is pairing with `w ᵥ* A` (`Matrix.sum_smul_smulVecHom_apply`). For `M = R` it is
`Matrix.mulVec` (`Matrix.smulVecHom_self_apply`); over a topological commutative semiring, bundling
linearity as well gives `Matrix.mulVecCLM : (ι → R) →L[R] (κ → R)`, which varies continuously with
the matrix entries over any normed field (`Matrix.continuous_mulVecCLM`,
`Matrix.continuousOn_mulVecCLM`). Similarly, over a topological commutative semiring, left
multiplication by `A : Matrix κ ι R` and right multiplication by `B : Matrix ι κ R` on rectangular
matrix spaces induce continuous linear maps `Matrix.mulLeftCLM` and `Matrix.mulRightCLM`,
preserving units (`Matrix.isUnit_mulLeftCLM`, `Matrix.isUnit_mulRightCLM`).

The motivating case for `Matrix.smulVecHom` is `R = ℤ` and `M = AddCircle p`, where an integer
matrix induces a map of tori `(ι → AddCircle p) → (κ → AddCircle p)`.
For the real matrix of an integer square matrix `A` with `det A ≠ 0`, the orbit of a nonzero
integer vector does not converge to `0`
(`Matrix.eq_zero_of_tendsto_pow_mulVecLin_map_intCast_apply`): the orbit consists of integer
vectors, which the discreteness of `ℤ^ι` in `ℝ^ι` makes eventually `0`, and the powers of `A` are
injective.

The upper-right block projection and the matching insertion are continuous linear maps over
any semiring and topological module, with arbitrary row and column index types. Their application
lemmas are `Matrix.toBlocks₁₂CLM_apply` and `Matrix.fromBlocks₁₂CLM_apply`.

The upper and strict lower entries of a square matrix also give a continuous linear
equivalence with the product of the two coordinate spaces.

## Main definitions

* `Matrix.smulVecHom`: the continuous additive action of a matrix on vectors in an additive monoid
  with a distributive scalar action.
* `Matrix.mulVecCLM`: `Matrix.mulVec` as a continuous linear map `(ι → R) →L[R] (κ → R)`, with
  continuity in families over a normed field (`Matrix.continuous_mulVecCLM`,
  `Matrix.continuousOn_mulVecCLM`).
* `Matrix.map_eval_mul`: evaluation of matrices of continuous functions at a point is
  multiplicative.
* `Matrix.mul_fromBlocks_one_zero_mul_mulVec`: the action of `A diag(1, 0) B` on a vector.
* `Matrix.rangeConjEquiv`: the first block of columns of an invertible matrix `A` identifies `Rⁿ`
  with the image of the projection `A diag(1, 0) A⁻¹`.
* `Matrix.mulLeftCLM` and `Matrix.mulRightCLM`: left and right matrix multiplication on function
  matrices as continuous linear maps, with unit preservation (`Matrix.isUnit_mulLeftCLM`,
  `Matrix.isUnit_mulRightCLM`).
* `TauCeti.schurMatrixCLE`: continuous linear assembly from upper and strict lower entries.
* `TauCeti.dotProductCLM`: the covector `v ↦ c ⬝ᵥ v` as a continuous linear functional on `ι → R`.
* `ContinuousLinearMap.mapMatrix f`: the continuous linear map applying `f` to every entry of a
  matrix, the continuous version of `LinearMap.mapMatrix`.
* `Matrix.toBlocks₁₂CLM`: projection onto the upper-right block as a continuous linear map.
* `Matrix.fromBlocks₁₂CLM`: insertion into the upper-right block as a continuous linear map.
* `Matrix.entryMask r`: the continuous linear map keeping the entries `(i, j)` of a matrix
  with `r i j` and putting `0` elsewhere.

## Provenance

`Matrix.entryMask` is adapted from `New.entryMask`
(`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalised
from square complex matrices to rectangular matrices with entries in any topological module
over a semiring: each entry of the output is the corresponding entry of the input or `0`, so the
map is continuous entrywise in the product topology.
-/

public section

namespace Matrix

variable {ι κ μ R : Type*} [Fintype ι]

section DistribSMul

variable (A : Matrix κ ι R) (M : Type*) [AddCommMonoid M] [DistribSMul R M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul R M]

/-- The continuous additive map `(ι → M) →ₜ+ (κ → M)` induced by a matrix `A` with entries in `R`,
sending `x` to `k ↦ ∑ i, A k i • x i`. -/
def smulVecHom : (ι → M) →ₜ+ (κ → M) where
  toFun x k := ∑ i, A k i • x i
  map_zero' := by ext k; simp
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  continuous_toFun := by fun_prop

@[simp]
theorem smulVecHom_apply (x : ι → M) (k : κ) : A.smulVecHom M x k = ∑ i, A k i • x i :=
  (rfl)

end DistribSMul

/-- For `M = R`, the induced map is `Matrix.mulVec`. -/
@[simp]
theorem smulVecHom_self_apply [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousConstSMul R R] (A : Matrix κ ι R) (x : ι → R) : A.smulVecHom R x = A *ᵥ x := by
  ext k
  simp [mulVec, dotProduct]

section Module

variable [Semiring R] (A : Matrix κ ι R) (M : Type*) [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]

/-- The identity matrix induces the identity map. -/
@[simp]
theorem smulVecHom_one [DecidableEq ι] :
    (1 : Matrix ι ι R).smulVecHom M = ContinuousAddMonoidHom.id _ := by
  ext x i
  simp [Matrix.one_apply, ite_smul]

/-- The map induced by a product of matrices is the composite of the maps they induce. -/
theorem smulVecHom_mul [Fintype κ] (B : Matrix μ κ R) :
    (B * A).smulVecHom M = (B.smulVecHom M).comp (A.smulVecHom M) := by
  ext x m
  simp only [smulVecHom_apply, ContinuousAddMonoidHom.comp_toFun, Matrix.sum_mul_apply_smul]

/-- Pairing the image of `x` under the map induced by `A` with a row vector `w` is pairing `x` with
`w ᵥ* A`. In particular, when `w ᵥ* A = 0`, the map `y ↦ ∑ k, w k • y k` vanishes on the image of
`A`. -/
theorem sum_smul_smulVecHom_apply [Fintype κ] (w : κ → R) (x : ι → M) :
    ∑ k, w k • A.smulVecHom M x k = ∑ i, (w ᵥ* A) i • x i := by
  simp only [smulVecHom_apply, Finset.smul_sum, smul_smul, vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

/-- The iterates of the map induced by a square matrix are the maps induced by its powers. -/
theorem iterate_smulVecHom [DecidableEq ι] (A : Matrix ι ι R) (n : ℕ) :
    (⇑(A.smulVecHom M))^[n] = ⇑((A ^ n).smulVecHom M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, ih, pow_succ, smulVecHom_mul, ContinuousAddMonoidHom.coe_comp]

end Module

/-- The map induced by a difference of matrices is the difference of the maps they induce. -/
theorem smulVecHom_sub_apply [Ring R] (A B : Matrix κ ι R) (M : Type*) [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M] (x : ι → M) :
    (A - B).smulVecHom M x = A.smulVecHom M x - B.smulVecHom M x := by
  ext k
  simp [sub_smul, Finset.sum_sub_distrib]

noncomputable section Blocks

variable {𝕜 R m n l o : Type*} [Semiring 𝕜]
  [AddCommMonoid R] [Module 𝕜 R] [TopologicalSpace R]
variable (𝕜)

/-- Projection onto the upper-right block as a continuous linear map. -/
def toBlocks₁₂CLM :
    Matrix (m ⊕ n) (l ⊕ o) R →L[𝕜] Matrix m o R where
  toLinearMap :=
    { toFun := toBlocks₁₂
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := continuous_matrix fun i j ↦ continuous_id.matrix_elem (Sum.inl i) (Sum.inr j)
/-- The block projection acts by taking the upper-right block. -/
@[simp] theorem toBlocks₁₂CLM_apply (A : Matrix (m ⊕ n) (l ⊕ o) R) :
    toBlocks₁₂CLM 𝕜 A = A.toBlocks₁₂ := by rfl

/-- Insertion into the upper-right block, with all other blocks zero, as a continuous linear map. -/
def fromBlocks₁₂CLM :
    Matrix m o R →L[𝕜] Matrix (m ⊕ n) (l ⊕ o) R where
  toLinearMap :=
    { toFun := fun X ↦ fromBlocks 0 X 0 0
      map_add' := fun X Y ↦ by simp only [fromBlocks_add, zero_add]
      map_smul' := fun c X ↦ by simp only [fromBlocks_smul, smul_zero, RingHom.id_apply] }
  cont := continuous_matrix fun i j ↦ by
    cases i <;> cases j
    · exact continuous_const
    · exact continuous_id.matrix_elem _ _
    · exact continuous_const
    · exact continuous_const
/-- The block insertion puts its argument in the upper-right block and zero elsewhere. -/
@[simp] theorem fromBlocks₁₂CLM_apply (A : Matrix m o R) :
    fromBlocks₁₂CLM 𝕜 (n := n) (l := l) A = fromBlocks 0 A 0 0 := by rfl

end Blocks

section MapMatrix

variable {m n R S M N : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module S N] [TopologicalSpace N]

/-- The continuous linear map between spaces of matrices that applies a continuous linear map to
every entry. This is `Matrix.map` as a continuous linear map. -/
def _root_.ContinuousLinearMap.mapMatrix (f : M →SL[σ] N) : Matrix m n M →SL[σ] Matrix m n N where
  toLinearMap := f.toLinearMap.mapMatrix
  cont := continuous_id.matrix_map f.continuous

/-- Applying `f.mapMatrix` maps every entry by `f`. -/
@[simp]
theorem _root_.ContinuousLinearMap.mapMatrix_apply (f : M →SL[σ] N) (A : Matrix m n M) :
    f.mapMatrix A = A.map f :=
  (rfl)

end MapMatrix

section EntryMask

variable {m n M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]

/-- The continuous linear map that keeps the entries `(i, j)` of a matrix satisfying
`r i j` and puts `0` elsewhere: entrywise, the identity or the zero map. -/
def entryMask (r : m → n → Prop) [DecidableRel r] : Matrix m n M →L[R] Matrix m n M :=
  ContinuousLinearMap.piMap fun i ↦ ContinuousLinearMap.piMap fun j ↦
    if r i j then ContinuousLinearMap.id R M else 0

/-- The entry mask keeps the entry `(i, j)` when `r i j` holds and puts `0` otherwise. -/
@[simp]
theorem entryMask_apply (r : m → n → Prop) [DecidableRel r] (Z : Matrix m n M) (i : m) (j : n) :
    entryMask (R := R) r Z i j = if r i j then Z i j else 0 := by
  -- `Matrix m n M` is not reducibly `m → n → M`, so `ContinuousLinearMap.coe_piMap'` does not
  -- fire under `rw`/`simp` on the matrix-typed coercion; apply it through `congrFun` instead.
  refine (congrFun (congrFun (congrFun (ContinuousLinearMap.coe_piMap' fun i : m ↦
    ContinuousLinearMap.piMap fun j : n ↦
      (if r i j then ContinuousLinearMap.id R M else 0 : M →L[R] M)) Z) i) j).trans ?_
  by_cases h : r i j <;> simp [Pi.map, h]

end EntryMask

section MulVecCLM

section TopologicalSemiring

variable [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]

/-- `Matrix.mulVec A` as a continuous `R`-linear map `(ι → R) →L[R] (κ → R)`. -/
def mulVecCLM (A : Matrix κ ι R) : (ι → R) →L[R] (κ → R) where
  toLinearMap := A.mulVecLin
  cont := continuous_const.matrix_mulVec continuous_id

/-- Applying `A.mulVecCLM` computes the matrix-vector product `A *ᵥ v`. -/
@[simp]
theorem mulVecCLM_apply (A : Matrix κ ι R) (v : ι → R) : A.mulVecCLM v = A *ᵥ v := (rfl)

/-- Coercing `A.mulVecCLM` to a linear map gives `A.mulVecLin`. -/
@[simp]
theorem toLinearMap_mulVecCLM (A : Matrix κ ι R) :
    (A.mulVecCLM : (ι → R) →ₗ[R] (κ → R)) = A.mulVecLin := (rfl)

/-- The zero matrix induces the zero continuous linear map. -/
@[simp]
theorem mulVecCLM_zero : (0 : Matrix κ ι R).mulVecCLM = 0 := by
  ext; simp

/-- Matrix addition corresponds to addition of continuous linear maps. -/
@[simp]
theorem mulVecCLM_add (A B : Matrix κ ι R) :
    (A + B).mulVecCLM = A.mulVecCLM + B.mulVecCLM := by
  ext; simp [add_mulVec]

/-- Scalar multiplication of a matrix scales the induced continuous linear map. -/
@[simp]
theorem mulVecCLM_smul (c : R) (A : Matrix κ ι R) :
    (c • A).mulVecCLM = c • A.mulVecCLM := by
  ext; simp [smul_mulVec]

/-- The identity matrix induces the identity continuous linear map. -/
@[simp]
theorem mulVecCLM_one [DecidableEq ι] :
    (1 : Matrix ι ι R).mulVecCLM = ContinuousLinearMap.id R (ι → R) := by
  ext; simp

/-- Matrix multiplication corresponds to composition of continuous linear maps. -/
@[simp]
theorem mulVecCLM_mul [Fintype κ] (A : Matrix μ κ R) (B : Matrix κ ι R) :
    (A * B).mulVecCLM = A.mulVecCLM.comp B.mulVecCLM := by
  ext; simp [mulVec_mulVec]

/-- Decomposition of `A.mulVecCLM` as a finite linear combination of rank-one coordinate maps. -/
theorem mulVecCLM_eq_sum [Fintype κ] [DecidableEq κ] (A : Matrix κ ι R) :
    A.mulVecCLM = ∑ i : κ, ∑ j : ι, A i j •
      (ContinuousLinearMap.single R (fun _ : κ ↦ R) i ∘L
        ContinuousLinearMap.proj (R := R) (φ := fun _ : ι ↦ R) j) := by
  ext v k
  simp [mulVec, dotProduct, Pi.single_apply]

end TopologicalSemiring

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [Finite κ]

/-- Over a normed field, `Matrix.mulVecCLM` depends continuously on the matrix. -/
@[fun_prop]
theorem continuous_mulVecCLM :
    Continuous (Matrix.mulVecCLM : Matrix κ ι 𝕜 → (ι → 𝕜) →L[𝕜] (κ → 𝕜)) := by
  classical
  cases nonempty_fintype κ
  have hEq : (Matrix.mulVecCLM : Matrix κ ι 𝕜 → (ι → 𝕜) →L[𝕜] (κ → 𝕜)) =
      fun A ↦ ∑ i : κ, ∑ j : ι, A i j •
        (ContinuousLinearMap.single 𝕜 (fun _ : κ ↦ 𝕜) i ∘L
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) j) :=
    funext mulVecCLM_eq_sum
  rw [hEq]
  fun_prop

/-- A matrix family whose entries are continuous on `s` induces a continuous-on-`s` family of
continuous linear maps via `Matrix.mulVecCLM`. -/
theorem continuousOn_mulVecCLM {X : Type*} [TopologicalSpace X] {s : Set X}
    {M : X → Matrix κ ι 𝕜} (hM : ∀ i j, ContinuousOn (fun x ↦ M x i j) s) :
    ContinuousOn (fun x ↦ (M x).mulVecCLM) s :=
  continuous_mulVecCLM.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hM i j)

end NormedField

end MulVecCLM

section Eval

variable [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  {Z l m n : Type*} [TopologicalSpace Z] [Fintype m]

/-- Evaluation of matrices of continuous functions at a point is multiplicative. -/
theorem map_eval_mul (A : Matrix l m C(Z, R)) (B : Matrix m n C(Z, R)) (z : Z) :
    (A * B).map (fun f ↦ f z) = A.map (fun f ↦ f z) * B.map fun f ↦ f z := by
  ext
  simp [Matrix.mul_apply]

end Eval

/-- The product `A diag(1, 0) B` applied to `w` keeps the first block of `B w`, discards the second
and applies `A`. For `B = A⁻¹` this is the projection onto the image of the first block of columns
of `A`. -/
theorem mul_fromBlocks_one_zero_mul_mulVec {R k l m n : Type*} [Semiring R] [Fintype l] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix k (n ⊕ m) R) (B : Matrix (n ⊕ m) l R) (w : l → R) :
    (A * fromBlocks 1 0 0 0 * B) *ᵥ w = A *ᵥ Sum.elim ((B *ᵥ w) ∘ Sum.inl) 0 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, fromBlocks_mulVec]
  simp

section RangeConj

variable [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] {n m : Type*}
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- For an invertible matrix `A` of size `n ⊕ m`, the first `n` columns of `A` are a basis of the
image of the projection `A diag(1, 0) A⁻¹`: the map `v ↦ A (v, 0)` is an isomorphism of `Rⁿ` onto
this image, with inverse `w ↦ (A⁻¹ w)|ₙ`. -/
def rangeConjEquiv (A : (Matrix (n ⊕ m) (n ⊕ m) R)ˣ) :
    (n → R) ≃L[R] (mulVecCLM (A.val * fromBlocks 1 0 0 0 * A⁻¹.val)).range where
  toFun v := ⟨A.val *ᵥ Sum.elim v 0, A.val *ᵥ Sum.elim v 0,
    (mul_fromBlocks_one_zero_mul_mulVec A.val _ _).trans (by simp [mulVec_mulVec])⟩
  invFun w := (A⁻¹.val *ᵥ w.val) ∘ Sum.inl
  map_add' v w := Subtype.ext <| by
    simp [← mulVec_add, ← Sum.elim_add_add]
  map_smul' c v := Subtype.ext <| by
    ext k; simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  left_inv v := by simp [mulVec_mulVec]
  right_inv w := by
    obtain ⟨_, w, rfl⟩ := w
    have hw := mul_fromBlocks_one_zero_mul_mulVec A.val A⁻¹.val w
    refine Subtype.ext (.trans ?_ hw.symm)
    simp only [ContinuousLinearMap.coe_coe, mulVecCLM_apply, hw]
    simp [mulVec_mulVec]
  continuous_toFun := (continuous_const.matrix_mulVec
    (continuous_pi (Sum.rec continuous_apply fun _ ↦ continuous_const))).subtype_mk _
  continuous_invFun := by fun_prop

/-- `Matrix.rangeConjEquiv A` sends `v` to `A (v, 0)`. -/
@[simp]
theorem coe_rangeConjEquiv_apply (A : (Matrix (n ⊕ m) (n ⊕ m) R)ˣ) (v : n → R) :
    (rangeConjEquiv A v : n ⊕ m → R) = A.val *ᵥ Sum.elim v 0 :=
  (rfl)

/-- The inverse of `Matrix.rangeConjEquiv A` reads off the first block of `A⁻¹ w`. -/
@[simp]
theorem rangeConjEquiv_symm_apply (A : (Matrix (n ⊕ m) (n ⊕ m) R)ˣ)
    (w : (mulVecCLM (A.val * fromBlocks 1 0 0 0 * A⁻¹.val)).range) :
    (rangeConjEquiv A).symm w = (A⁻¹.val *ᵥ w.val) ∘ Sum.inl :=
  (rfl)

end RangeConj

section MulLeftCLM

variable [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]

/-- Left multiplication by `A : Matrix κ ι R` as a continuous `R`-linear map
`(ι → n → R) →L[R] (κ → n → R)`. -/
def mulLeftCLM (A : Matrix κ ι R) (n : Type*) : (ι → n → R) →L[R] (κ → n → R) where
  toLinearMap :=
    (ofLinearEquiv R).symm.toLinearMap ∘ₗ mulLeftLinearMap n R A ∘ₗ
      (ofLinearEquiv R).toLinearMap
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [LinearMap.toFun_eq_coe, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_toLinearMap, coe_ofLinearEquiv, coe_ofLinearEquiv_symm,
      mulLeftLinearMap_apply, of_symm_apply, Matrix.mul_apply, of_apply]
    fun_prop

/-- Applying `A.mulLeftCLM n` to `X` computes left multiplication `of.symm (A * of X)`. -/
@[simp]
theorem mulLeftCLM_apply (A : Matrix κ ι R) (n : Type*) (X : ι → n → R) :
    A.mulLeftCLM n X = of.symm (A * of X) :=
  (rfl)

/-- The identity matrix acts as the identity continuous linear map under `Matrix.mulLeftCLM`. -/
@[simp]
theorem mulLeftCLM_one [DecidableEq ι] (n : Type*) :
    (1 : Matrix ι ι R).mulLeftCLM n = ContinuousLinearMap.id R (ι → n → R) := by
  apply ContinuousLinearMap.coe_injective
  simp [mulLeftCLM, mulLeftLinearMap_one]

/-- Left multiplication by a product of matrices is the composition of the induced continuous
linear maps. -/
@[simp]
theorem mulLeftCLM_mul [Fintype κ] (A : Matrix μ κ R) (B : Matrix κ ι R) (n : Type*) :
    (A * B).mulLeftCLM n = (A.mulLeftCLM n).comp (B.mulLeftCLM n) := by
  apply ContinuousLinearMap.coe_injective
  simp [mulLeftCLM, mulLeftLinearMap_mul, LinearMap.comp_assoc]

/-- Left multiplication by a unit matrix is a unit in the endomorphism ring of continuous linear
maps. -/
theorem isUnit_mulLeftCLM [DecidableEq ι] {A : Matrix ι ι R} (hA : IsUnit A) (n : Type*) :
    IsUnit (A.mulLeftCLM n) :=
  isUnit_iff_exists.mpr ⟨((hA.unit⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R).mulLeftCLM n,
    by rw [ContinuousLinearMap.mul_def, ← mulLeftCLM_mul, hA.mul_val_inv, mulLeftCLM_one,
      ContinuousLinearMap.one_def],
    by rw [ContinuousLinearMap.mul_def, ← mulLeftCLM_mul, hA.val_inv_mul, mulLeftCLM_one,
      ContinuousLinearMap.one_def]⟩

end MulLeftCLM

section MulRightCLM

variable [Semiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]

/-- Right multiplication by `B : Matrix ι κ R` as a continuous `R`-linear map
`(l → ι → R) →L[R] (l → κ → R)`. -/
def mulRightCLM (B : Matrix ι κ R) (l : Type*) : (l → ι → R) →L[R] (l → κ → R) where
  toLinearMap :=
    (ofLinearEquiv R).symm.toLinearMap ∘ₗ mulRightLinearMap l R B ∘ₗ
      (ofLinearEquiv R).toLinearMap
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [LinearMap.toFun_eq_coe, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_toLinearMap, coe_ofLinearEquiv, coe_ofLinearEquiv_symm,
      mulRightLinearMap_apply, of_symm_apply, Matrix.mul_apply, of_apply]
    fun_prop

/-- Applying `B.mulRightCLM l` to `X` computes right multiplication `of.symm (of X * B)`. -/
@[simp]
theorem mulRightCLM_apply (B : Matrix ι κ R) (l : Type*) (X : l → ι → R) :
    B.mulRightCLM l X = of.symm (of X * B) :=
  (rfl)

/-- The identity matrix acts as the identity continuous linear map under `Matrix.mulRightCLM`. -/
@[simp]
theorem mulRightCLM_one [DecidableEq ι] (l : Type*) :
    (1 : Matrix ι ι R).mulRightCLM l = ContinuousLinearMap.id R (l → ι → R) := by
  apply ContinuousLinearMap.coe_injective
  simp [mulRightCLM, mulRightLinearMap_one]

/-- Right multiplication by a product of matrices is the reverse composition of the induced
continuous linear maps. -/
@[simp]
theorem mulRightCLM_mul [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ μ R) (l : Type*) :
    (A * B).mulRightCLM l = (B.mulRightCLM l).comp (A.mulRightCLM l) := by
  apply ContinuousLinearMap.coe_injective
  simp [mulRightCLM, mulRightLinearMap_mul, LinearMap.comp_assoc]

/-- Right multiplication by a unit matrix is a unit in the endomorphism ring of continuous linear
maps. -/
theorem isUnit_mulRightCLM [DecidableEq ι] {B : Matrix ι ι R} (hB : IsUnit B) (l : Type*) :
    IsUnit (B.mulRightCLM l) :=
  isUnit_iff_exists.mpr ⟨((hB.unit⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R).mulRightCLM l,
    by rw [ContinuousLinearMap.mul_def, ← mulRightCLM_mul, hB.val_inv_mul, mulRightCLM_one,
      ContinuousLinearMap.one_def],
    by rw [ContinuousLinearMap.mul_def, ← mulRightCLM_mul, hB.mul_val_inv, mulRightCLM_one,
      ContinuousLinearMap.one_def]⟩

end MulRightCLM

section IntCast

open Filter Topology

/-- An integer vector whose orbit under the real matrix of an integer matrix `A` converges to `0`
is `0`, when `det A ≠ 0`. -/
theorem eq_zero_of_tendsto_pow_mulVecLin_map_intCast_apply [DecidableEq ι] {A : Matrix ι ι ℤ}
    (hA : A.det ≠ 0) {m : ι → ℤ}
    (h : Tendsto (fun k ↦ ((A.map ((↑) : ℤ → ℝ)).mulVecLin ^ k) fun i ↦ (m i : ℝ)) atTop (𝓝 0)) :
    m = 0 := by
  simp_rw [pow_mulVecLin_map_intCast_apply] at h
  obtain ⟨k, hk⟩ := h.eventually_eq_zero_of_intCast.exists
  exact eq_zero_of_mulVec_eq_zero (by rw [det_pow]; exact pow_ne_zero _ hA) hk

end IntCast

end Matrix

namespace TauCeti

section DotProductCLM

variable {ι R : Type*} [Fintype ι] [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R]
  [ContinuousMul R]

/-- The covector `v ↦ c ⬝ᵥ v` on `ι → R` as a continuous `R`-linear map: Mathlib's
`dotProductBilin R R c` together with its continuity. -/
def dotProductCLM (c : ι → R) : (ι → R) →L[R] R where
  toLinearMap := dotProductBilin R R c
  cont := continuous_const.dotProduct continuous_id

/-- Applying `dotProductCLM c` computes the dot product with `c`. -/
@[simp]
theorem dotProductCLM_apply (c v : ι → R) : dotProductCLM c v = c ⬝ᵥ v :=
  dotProductBilin_apply_apply R R c v

/-- Coercing `dotProductCLM c` to a linear map gives `dotProductBilin R R c`. -/
@[simp]
theorem toLinearMap_dotProductCLM (c : ι → R) :
    (dotProductCLM c : (ι → R) →ₗ[R] R) = dotProductBilin R R c := (rfl)

end DotProductCLM

section SchurCoordinates

variable {𝕜 ι R : Type*} [CommSemiring 𝕜] [LinearOrder ι] [Semiring R]
  [Algebra 𝕜 R] [TopologicalSpace R]

/-- Assemble a matrix from its upper and strict lower coordinates, as a continuous linear
equivalence for the product topologies. -/
noncomputable def schurMatrixCLE : SchurCoordinates ι R ≃L[𝕜] Matrix ι ι R where
  toLinearEquiv := schurMatrixEquiv.restrictScalars 𝕜
  continuous_toFun := by
    refine continuous_matrix fun i j ↦ ?_
    -- Scalar restriction keeps the underlying assembly function.
    change Continuous (fun x : SchurCoordinates ι R ↦ schurMatrixEquiv x i j)
    rcases le_or_gt i j with h | h
    · simp only [schurMatrixEquiv_apply_of_le _ h]
      exact (continuous_apply _).comp continuous_fst
    · simp only [schurMatrixEquiv_apply_of_gt _ h]
      exact (continuous_apply _).comp continuous_snd
  continuous_invFun := by
    -- The inverse of the restricted map also has the same underlying function.
    change Continuous (fun A : Matrix ι ι R ↦ schurMatrixEquiv.symm A)
    have hUpper (ij : {ij : ι × ι // ij.1 ≤ ij.2}) :
        Continuous (fun A : Matrix ι ι R ↦ (schurMatrixEquiv.symm A).1 ij) := by
      simp only [Matrix.schurMatrixEquiv_symm_fst]
      exact continuous_id.matrix_elem _ _
    have hLower (ij : SchurLowerIndex ι) :
        Continuous (fun A : Matrix ι ι R ↦ (schurMatrixEquiv.symm A).2 ij) := by
      simp only [Matrix.schurMatrixEquiv_symm_snd]
      exact continuous_id.matrix_elem _ _
    exact (continuous_pi hUpper).prodMk (continuous_pi hLower)

/-- Continuous linear assembly agrees with the algebraic entry assembly. -/
@[simp] theorem schurMatrixCLE_apply (x : SchurCoordinates ι R) :
    schurMatrixCLE (𝕜 := 𝕜) x = schurMatrixEquiv x :=
  (rfl)

/-- Reading coordinates with the continuous linear split agrees with the algebraic split. -/
@[simp] theorem _root_.Matrix.schurMatrixCLE_symm_apply (A : Matrix ι ι R) :
    (schurMatrixCLE (𝕜 := 𝕜)).symm A = schurMatrixEquiv.symm A :=
  (rfl)

end SchurCoordinates

end TauCeti
