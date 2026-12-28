/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Bases of scalar extensions

Let `R → S → T` be a tower of commutative semirings, `U` a commutative `R`-algebra and
`u : U →ₐ[R] T` an `R`-algebra map. The `S`-algebra map `S ⊗[R] U → T`, `x ⊗ y ↦ x * u y`, is
bijective as soon as `u` carries a basis of `U` over `R` to a basis of `T` over `S`: it carries the
basis `1 ⊗ bᵢ` of `S ⊗[R] U` over `S` (Mathlib's `Algebra.TensorProduct.basis`) to that basis of
`T`.

The coordinates in these bases are natural in the algebra: for `φ : A →ₐ[R] A'`, the coordinates
of `(φ ⊗ id) x` in the basis `1 ⊗ bᵢ` of `A' ⊗[R] M` are `φ` applied to those of `x`.

When `includeLeft : B →ₐ[R] B ⊗[R] K` is injective for a division semiring `K`, rescaling a
`B`-basis `b` of a `B`-module `M` by any family of nonzero scalars `c j : K` yields a `B`-linearly
independent family `b j ⊗ₜ[R] c j` in `M ⊗[R] K`.

## Main definitions

* `Algebra.TensorProduct.basisRight`: a basis `bᵢ` of an `R`-algebra `A` gives the basis `bᵢ ⊗ 1`
  of `A ⊗[R] B` over `B`, acting on the right factor.

## Main results

* `Algebra.TensorProduct.free_right`, `Algebra.TensorProduct.finrank_right`: for a free
  `R`-algebra `A`, the algebra `A ⊗[R] B` is free over the right factor `B`, of the rank of `A`
  over `R`.
* `Algebra.TensorProduct.lift_bijective_of_basis`: the lift `S ⊗[R] U → T` of `S → T` and `u` is
  bijective if `u` carries a basis of `U` over `R` to a basis of `T` over `S`.
* `Algebra.TensorProduct.basis_repr_rTensor`, `Algebra.TensorProduct.basis_repr_map`: the
  coordinates of `(φ ⊗ id) x` are `φ` applied to the coordinates of `x`.
* `Algebra.TensorProduct.rTensor_toLin_basis`, `Algebra.TensorProduct.map_toLin_basis`: the linear
  map with a given matrix in these bases is natural in the algebra.
* `TauCeti.Algebra.leftMulMatrix_rTensor`: the matrix of multiplication by `x` in these bases is
  natural in the algebra.
* `Algebra.TensorProduct.basis_toMatrix_basis`: the change-of-basis matrix between two
  base-changed bases is the image of the change-of-basis matrix.
* `Algebra.TensorProduct.linearIndependent_basis_tmul`: rescaling a `B`-basis `b` of `M` by
  nonzero scalars `c j : K` preserves `B`-linear independence in `M ⊗[R] K` when
  `includeLeft : B →ₐ[R] B ⊗[R] K` is injective.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

/-- **A lift of tensor products carrying a basis to a basis is bijective.** If `u : U →ₐ[R] T`
carries a basis `bᵢ` of `U` over `R` to a basis of `T` over `S`, then the `S`-algebra map
`S ⊗[R] U → T`, `x ⊗ y ↦ x * u y`, is bijective. -/
theorem lift_bijective_of_basis {R S U T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring U] [CommSemiring T] [Algebra R S] [Algebra R U] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (u : U →ₐ[R] T) {ι : Type*}
    (bU : Module.Basis ι R U) (bT : Module.Basis ι S T) (hb : ∀ i, bT i = u (bU i)) :
    Function.Bijective (lift (Algebra.ofId S T) u fun _ _ ↦ .all _ _) := by
  let b := basis S bU
  have hψ : (lift (Algebra.ofId S T) u fun _ _ ↦ .all _ _).toLinearMap =
      (b.equiv bT (Equiv.refl ι)).toLinearMap :=
    b.ext fun i ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
      simp [b, hb]
  rw [← AlgHom.coe_toLinearMap, hψ]
  exact (b.equiv bT (Equiv.refl ι)).bijective

/-- The basis `bᵢ ⊗ 1` of `A ⊗[R] B` over `B`, acting on the right factor through
`Algebra.TensorProduct.rightAlgebra`, for a basis `bᵢ` of the `R`-algebra `A`. It is the mirror
image of `Algebra.TensorProduct.basis`. -/
noncomputable def basisRight {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (B : Type*) [CommSemiring B] [Algebra R B] (b : Module.Basis ι R A) :
    letI := rightAlgebra (R := R) (A := A) (B := B)
    Module.Basis ι B (A ⊗[R] B) :=
  letI := rightAlgebra (R := R) (A := A) (B := B)
  (basis B b).map (commRight R B A).toLinearEquiv

/-- The `i`-th vector of the basis of `A ⊗[R] B` over `B` induced by `bᵢ` is `bᵢ ⊗ 1`. -/
@[simp]
theorem basisRight_apply {R A B ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] (b : Module.Basis ι R A) (i : ι) :
    letI := rightAlgebra (R := R) (A := A) (B := B)
    basisRight B b i = b i ⊗ₜ[R] 1 := by
  simp [basisRight]

/-- The coordinates of `a ⊗ x` in the basis `bᵢ ⊗ 1` are the coordinates of `a` times `x`. -/
@[simp]
theorem basisRight_repr_tmul {R A B ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] (b : Module.Basis ι R A) (a : A) (x : B) (i : ι) :
    letI := rightAlgebra (R := R) (A := A) (B := B)
    (basisRight B b).repr (a ⊗ₜ[R] x) i = b.repr a i • x := by
  simp [basisRight, basis_repr_tmul, Algebra.smul_def, mul_comm]

/-- For a free `R`-algebra `A`, the algebra `A ⊗[R] B` is free over `B`, acting on the right
factor. -/
theorem free_right {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] [Module.Free R A] :
    letI : Module B (A ⊗[R] B) := rightAlgebra.toModule
    Module.Free B (A ⊗[R] B) :=
  letI : Module B (A ⊗[R] B) := rightAlgebra.toModule
  .of_basis (basisRight B (Module.Free.chooseBasis R A))

/-- For a free `R`-algebra `A`, the rank of `A ⊗[R] B` over `B`, acting on the right factor, is
the rank of `A` over `R`. -/
theorem finrank_right {R A B : Type*} [CommSemiring R] [StrongRankCondition R] [Semiring A]
    [Algebra R A] [CommSemiring B] [StrongRankCondition B] [Algebra R B] [Module.Free R A] :
    letI : Module B (A ⊗[R] B) := rightAlgebra.toModule
    Module.finrank B (A ⊗[R] B) = Module.finrank R A :=
  letI := rightAlgebra (R := R) (A := A) (B := B)
  (commRight R B A).toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange

/-- The coordinates of `(φ ⊗ id) x` in the basis `1 ⊗ bᵢ` of `A' ⊗[R] M` are `φ` applied to the
coordinates of `x` in the basis `1 ⊗ bᵢ` of `A ⊗[R] M`. -/
@[simp]
theorem basis_repr_rTensor {R A A' M ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring A'] [Algebra R A'] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M)
    (φ : A →ₐ[R] A') (x : A ⊗[R] M) (i : ι) :
    (basis A' b).repr (φ.toLinearMap.rTensor M x) i = φ ((basis A b).repr x i) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy => simp_all

/-- The coordinates of `(φ ⊗ id) x` in the basis `1 ⊗ bᵢ` of `A' ⊗[R] C` are `φ` applied to the
coordinates of `x`: `Algebra.TensorProduct.basis_repr_rTensor` for the algebra map `φ ⊗ id`. -/
@[simp]
theorem basis_repr_map {R A A' C ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [CommSemiring A'] [Algebra R A'] [Semiring C] [Algebra R C] (b : Module.Basis ι R C)
    (φ : A →ₐ[R] A') (x : A ⊗[R] C) (i : ι) :
    (basis A' b).repr (map φ (AlgHom.id R C) x) i = φ ((basis A b).repr x i) := by
  simpa only [AlgHom.rTensor_toLinearMap_apply] using basis_repr_rTensor b φ x i

/-- The linear map `A ⊗[R] M → A ⊗[R] N` with matrix `X` in the bases `1 ⊗ bᵢ` and `1 ⊗ cⱼ` is
natural in `A`: after `φ ⊗ id` it is the linear map `A' ⊗[R] M → A' ⊗[R] N` with matrix
`X.map φ`. -/
theorem rTensor_toLin_basis {R A A' M N ι κ : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [CommSemiring A'] [Algebra R A'] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]
    (b : Module.Basis ι R M) (c : Module.Basis κ R N) (φ : A →ₐ[R] A') (X : Matrix κ ι A)
    (y : A ⊗[R] M) :
    φ.toLinearMap.rTensor N (Matrix.toLin (basis A b) (basis A c) X y) =
      Matrix.toLin (basis A' b) (basis A' c) (X.map φ) (φ.toLinearMap.rTensor M y) := by
  refine (basis A' c).ext_elem fun i ↦ ?_
  rw [basis_repr_rTensor, Matrix.repr_toLin, Matrix.repr_toLin]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, basis_repr_rTensor]

/-- The endomorphism of `A ⊗[R] C` with matrix `M` in the basis `1 ⊗ bᵢ` is natural in `A`:
`Algebra.TensorProduct.rTensor_toLin_basis` for the algebra map `φ ⊗ id`. -/
theorem map_toLin_basis {R A A' C ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [CommSemiring A'] [Algebra R A'] [Semiring C] [Algebra R C] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R C) (φ : A →ₐ[R] A') (M : Matrix ι ι A) (y : A ⊗[R] C) :
    map φ (AlgHom.id R C) (Matrix.toLin (basis A b) (basis A b) M y) =
      Matrix.toLin (basis A' b) (basis A' b) (M.map φ) (map φ (AlgHom.id R C) y) := by
  simpa only [AlgHom.rTensor_toLinearMap_apply] using rTensor_toLin_basis b b φ M y

/-- The change-of-basis matrix between the base-changed bases `1 ⊗ bᵢ` and `1 ⊗ b'ⱼ` of
`A ⊗[R] M` is the image in `A` of the change-of-basis matrix between `b` and `b'`. -/
@[simp]
theorem basis_toMatrix_basis {R A M ι κ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (b' : Module.Basis κ R M) :
    (basis A b').toMatrix (basis A b) = (b'.toMatrix b).map (algebraMap R A) := by
  ext i j
  simp [Module.Basis.toMatrix_apply, basis_repr_tmul]

/-- If `b` is a `B`-basis of `M`, `includeLeft : B →ₐ[R] B ⊗[R] K` is injective, and `c j ≠ 0`
for all `j`, then the elements `b j ⊗ₜ[R] c j` are `B`-linearly independent in `M ⊗[R] K`. -/
theorem linearIndependent_basis_tmul {R B M K κ : Type*}
    [CommSemiring R] [CommRing B] [AddCommGroup M] [DivisionSemiring K]
    [Algebra R B] [Module B M] [Module R M] [IsScalarTower R B M] [Algebra R K]
    (hinj : Function.Injective (includeLeft : B →ₐ[R] B ⊗[R] K))
    (b : Module.Basis κ B M) (c : κ → K) (hc : ∀ j, c j ≠ 0) :
    LinearIndependent B (fun j : κ => b j ⊗ₜ[R] c j) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  apply hinj
  let f : M ⊗[R] K →ₗ[R] B ⊗[R] K :=
    _root_.TensorProduct.map ((b.coord i).restrictScalars R) LinearMap.id
  have hcoord := congrArg (fun e : M ⊗[R] K => ((1 : B) ⊗ₜ[R] (c i)⁻¹) * f e) hg
  have hsingle : ∀ j ∈ s, f (g j • (b j ⊗ₜ[R] c j)) =
      if j = i then g j ⊗ₜ[R] c j else 0 := by
    intro j _
    rw [TensorProduct.smul_tmul']
    refine (_root_.TensorProduct.map_tmul ((b.coord i).restrictScalars R)
      (LinearMap.id (R := R) (M := K)) (g j • b j) (c j)).trans ?_
    by_cases hji : j = i <;> simp [hji]
  rw [map_sum, Finset.sum_congr rfl hsingle] at hcoord
  simp only [Finset.sum_ite_eq', hi, ↓reduceIte, map_zero, mul_zero] at hcoord
  simpa [includeLeft_apply, tmul_mul_tmul, inv_mul_cancel₀ (hc i)] using hcoord

end Algebra.TensorProduct

namespace TauCeti

/-- The matrix of multiplication on `P ⊗[K] B`, in the basis induced by a basis of `B`, maps
entrywise along a `K`-algebra map `φ : P →ₐ[K] T` to that of the corresponding element of
`T ⊗[K] B`. -/
theorem Algebra.leftMulMatrix_rTensor {K B P T ι : Type*} [CommSemiring K] [Semiring B]
    [Algebra K B] [CommSemiring P] [Algebra K P] [CommSemiring T] [Algebra K T] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K B) (φ : P →ₐ[K] T) (x : P ⊗[K] B) :
    Algebra.leftMulMatrix (Algebra.TensorProduct.basis T b)
        (Algebra.TensorProduct.rTensor B φ x) =
      φ.mapMatrix (Algebra.leftMulMatrix (Algebra.TensorProduct.basis P b) x) := by
  ext i j
  have hj : Algebra.TensorProduct.rTensor B φ (Algebra.TensorProduct.basis P b j) =
      Algebra.TensorProduct.basis T b j := by simp
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, ← hj, ← map_mul]
  exact Algebra.TensorProduct.basis_repr_rTensor b φ _ i

end TauCeti
