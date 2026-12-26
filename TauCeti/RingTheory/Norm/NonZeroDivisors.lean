/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.RingTheory.Norm.Defs

/-!
# Norms of non-zero-divisors and units in finite free algebras

Let `S` be a commutative `R`-algebra that is free of finite rank as an `R`-module. The norm
`Algebra.norm R x` is the determinant of multiplication by `x` in a basis. By the theorem of
McCoy, as proved in Mathlib (`Matrix.isLeftRegular_iff_nonsingular`,
`Matrix.nonsingular_iff_det_mem_nonZeroDivisors`), a square matrix over a commutative ring is
injective exactly when its determinant is a non-zero-divisor. Hence `x` is a non-zero-divisor of
`S` exactly when its norm is a non-zero-divisor of `R` (`Algebra.norm_mem_nonZeroDivisors_iff`),
with no domain hypothesis on `R` or `S`.

By the Cayley–Hamilton theorem `x` divides the image of its norm in `S`
(`Algebra.dvd_algebraMap_norm`). The first two results together say that every non-zero-divisor of
`S` divides the image of a non-zero-divisor of `R`, which identifies the total ring of fractions
of `S` with a localization of `S` at non-zero-divisors of `R`
(`TauCeti.RingTheory.Localization.FiniteFree`).

The determinant criterion for units (`Algebra.isUnit_norm_iff`) also holds for associative
algebras, since left multiplication by an element is invertible exactly when the element is.

## Main results

* `Algebra.isLeftRegular_leftMulMatrix_iff`: the matrix of left multiplication by `x` in a basis
  is left regular exactly when `x` is.
* `Algebra.norm_mem_nonZeroDivisors_iff`: `x` is a non-zero-divisor exactly when its norm is.
* `Algebra.dvd_algebraMap_norm`: `x` divides the image of its norm.
* `Algebra.isUnit_norm_iff`: `x` is a unit exactly when its norm is.
* `Module.IsTorsion.restrictScalars`: a torsion module over a finite free algebra `S` over `R`
  is torsion over `R`.
-/

public section

open scoped nonZeroDivisors

namespace Algebra

section Commutative

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Left multiplication by `x` is injective exactly when its matrix in a basis is left regular,
since the coordinates of `x * y` are that matrix applied to the coordinates of `y`. -/
theorem isLeftRegular_leftMulMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R S) (x : S) : IsLeftRegular (leftMulMatrix b x) ↔ IsLeftRegular x := by
  have hcomp : (leftMulMatrix b x).mulVec ∘ b.equivFun = b.equivFun ∘ (x * ·) := by
    ext y : 1
    simp [b.equivFun_apply, ← leftMulMatrix_mulVec_repr b x y]
  rw [Matrix.isLeftRegular_iff_mulVec_injective, ← EquivLike.injective_comp b.equivFun, hcomp,
    EquivLike.comp_injective]
  -- `IsLeftRegular x` is defined as the injectivity of `(x * ·)`.
  rfl

variable [Module.Free R S] [Module.Finite R S]

/-- In a commutative algebra that is free of finite rank, an element is a non-zero-divisor exactly
when its norm is a non-zero-divisor of the base ring. -/
@[simp]
theorem norm_mem_nonZeroDivisors_iff {x : S} : norm R x ∈ R⁰ ↔ x ∈ S⁰ := by
  classical
  let b := Module.Free.chooseBasis R S
  rw [norm_eq_matrix_det b, ← Matrix.nonsingular_iff_det_mem_nonZeroDivisors,
    ← Matrix.isLeftRegular_iff_nonsingular, isLeftRegular_leftMulMatrix_iff,
    isLeftRegular_iff_isRegular, isRegular_iff_mem_nonZeroDivisors]

/-- In a commutative algebra that is free of finite rank, an element divides the image of its
norm. -/
theorem dvd_algebraMap_norm (x : S) : x ∣ algebraMap R S (norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  let p := (leftMulMatrix b x).charpoly
  -- By Cayley–Hamilton `x` is a root of `p`, so it divides `p.coeff 0 = ± norm R x`.
  have hp : (p.map (algebraMap R S)).IsRoot x := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, aeval_charpoly_leftMulMatrix]
  have hdvd : x ∣ algebraMap R S (p.coeff 0) := by
    simpa only [Polynomial.coeff_map] using hp.dvd_coeff_zero
  rw [norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff, map_mul]
  exact Dvd.dvd.mul_left hdvd _

end Commutative

/-- An element of a finite free associative algebra is a unit precisely when the
determinant of its left multiplication is a unit in the base ring. -/
@[simp]
theorem isUnit_norm_iff {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] {x : S} : IsUnit (norm R x) ↔ IsUnit x := by
  rw [norm_apply, ← LinearMap.isUnit_iff_isUnit_det, lmul_isUnit_iff]

end Algebra

/-- A torsion module over a finite free commutative `R`-algebra `S` is torsion over `R`. -/
theorem Module.IsTorsion.restrictScalars (R : Type*) {S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] [AddCommMonoid M] [Module R M]
    [Module S M] [IsScalarTower R S M] (hM : Module.IsTorsion S M) :
    Module.IsTorsion R M := by
  -- Every non-zero-divisor of `S` divides the image of its norm, which is a non-zero-divisor of
  -- `R`.
  intro m
  obtain ⟨⟨s, hs⟩, hsm⟩ := hM (x := m)
  obtain ⟨c, hc⟩ := Algebra.dvd_algebraMap_norm (R := R) s
  refine ⟨⟨Algebra.norm R s, Algebra.norm_mem_nonZeroDivisors_iff.mpr hs⟩, ?_⟩
  rw [Submonoid.mk_smul, ← algebraMap_smul S, hc, mul_comm, mul_smul]
  simpa only [Submonoid.mk_smul, smul_zero] using congrArg (c • ·) hsm
