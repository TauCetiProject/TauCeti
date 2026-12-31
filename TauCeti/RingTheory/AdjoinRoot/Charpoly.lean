/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import TauCeti.RingTheory.PowerBasis

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.Minpoly

/-!
# The characteristic polynomial of multiplication by an adjoined root

For a monic polynomial `f` of degree `d` over a commutative ring `R`, the algebra `AdjoinRoot f` is
free over `R` with power basis `1, α, …, α ^ (d - 1)`, where `α = root f`. In this basis the matrix
of multiplication by `α` is the companion matrix of `f`, and its characteristic polynomial is `f`.
This holds for every monic `f`, including `f = 1`, where `AdjoinRoot f` is the zero module and the
characteristic polynomial is `1`.

Both this identity and its transport to a quotient of a power series ring along a Weierstrass
factorization (`PowerSeries.IsWeierstrassFactorizationAt.charpoly_lmul_mk_X`) are instances of
`PowerBasis.charpoly_lmul_gen`.

In the other direction, the adjoined root of the characteristic polynomial of an invertible matrix
is a unit, since the constant coefficient of the characteristic polynomial is `± det`.

## Main results

* `AdjoinRoot.charpoly_lmul_root`: multiplication by the adjoined root of a monic `f` has
  characteristic polynomial `f`.
* `AdjoinRoot.norm_algebraMap_sub_mul_root`: the norm of `u - vα` is the value at `u` of the
  polynomial `f.scaleRoots v`, the homogenization of `f` with second variable `v`.
* `AdjoinRoot.isUnit_root_charpoly`: the adjoined root of the characteristic polynomial of an
  invertible matrix is a unit.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {f : R[X]}

/-- Multiplication by the adjoined root of a monic polynomial `f` has characteristic polynomial
`f`. The freeness and finiteness of `AdjoinRoot f` over `R` follow from monicity
(`Polynomial.Monic.free_adjoinRoot`, `Polynomial.Monic.finite_adjoinRoot`). -/
theorem charpoly_lmul_root [Module.Free R (AdjoinRoot f)] [Module.Finite R (AdjoinRoot f)]
    (hf : f.Monic) : (Algebra.lmul R (AdjoinRoot f) (root f)).charpoly = f := by
  rw [← powerBasis'_gen hf, PowerBasis.charpoly_lmul_gen, powerBasis'_gen,
    minpoly_root_of_monic hf]

/-- For a monic polynomial `f` with adjoined root `α`, the norm of a linear element `u - vα` of
`AdjoinRoot f` is the value at `u` of the polynomial `f.scaleRoots v`, that is, `f` homogenized to
its degree and evaluated at `(u, v)`. For `v = 1` this is `AdjoinRoot.norm_algebraMap_sub_root`. -/
theorem norm_algebraMap_sub_mul_root (hf : f.Monic) (u v : R) :
    Algebra.norm R (algebraMap R (AdjoinRoot f) u - algebraMap R (AdjoinRoot f) v * root f) =
      (f.scaleRoots v).eval u := by
  have := hf.free_adjoinRoot
  have := hf.finite_adjoinRoot
  conv_rhs => rw [← charpoly_lmul_root hf]
  rw [← LinearMap.charpoly_smul_eq_scaleRoots, LinearMap.eval_charpoly, Algebra.norm_apply]
  refine congrArg _ (LinearMap.ext fun a ↦ ?_)
  simp [Algebra.smul_def, mul_assoc]

/-- The root of the characteristic polynomial of an invertible matrix `h` is a unit of
`AdjoinRoot h.charpoly`: its constant coefficient is `± det h`. -/
theorem isUnit_root_charpoly {n : Type*} [Fintype n] [DecidableEq n] {h : Matrix n n R}
    (hh : IsUnit h) : IsUnit (root h.charpoly) := by
  refine isUnit_root_of_isUnit_coeff_zero
    (isUnit_of_mul_isUnit_right (x := (-1 : R) ^ Fintype.card n) ?_)
  rw [← Matrix.det_eq_sign_charpoly_coeff]
  exact (Matrix.isUnit_iff_isUnit_det h).mp hh

end AdjoinRoot
