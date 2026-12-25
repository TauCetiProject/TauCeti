/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.PowerBasis

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.LinearAlgebra.Pi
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
* `Module.AEval'.charpoly_eq_prod_of_linearEquiv`: if the `R[X]`-module defined by an endomorphism
  is the product of the modules `R[X] ⧸ (q j)` with `q j` monic, then its characteristic polynomial
  is the product of the `q j`.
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

/-- The root of the characteristic polynomial of an invertible matrix `h` is a unit of
`AdjoinRoot h.charpoly`: its constant coefficient is `± det h`. -/
theorem isUnit_root_charpoly {n : Type*} [Fintype n] [DecidableEq n] {h : Matrix n n R}
    (hh : IsUnit h) : IsUnit (root h.charpoly) := by
  refine isUnit_root_of_isUnit_coeff_zero
    (isUnit_of_mul_isUnit_right (x := (-1 : R) ^ Fintype.card n) ?_)
  rw [← Matrix.det_eq_sign_charpoly_coeff]
  exact (Matrix.isUnit_iff_isUnit_det h).mp hh

end AdjoinRoot

/-- If `M`, as an `R[X]`-module through its endomorphism `g`, is the product of the modules
`R[X] ⧸ (q j)` with `q j` monic, then the characteristic polynomial of `g` is the product of the
`q j`. -/
theorem Module.AEval'.charpoly_eq_prod_of_linearEquiv {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] [Fintype ι]
    {g : Module.End R M} {q : ι → R[X]} (hq : ∀ j, (q j).Monic)
    (φ : Module.AEval' g ≃ₗ[R[X]] ∀ j, R[X] ⧸ Ideal.span {q j}) : g.charpoly = ∏ j, q j := by
  have hfree (j : ι) := (hq j).free_adjoinRoot
  have hfin (j : ι) := (hq j).finite_adjoinRoot
  -- `AdjoinRoot (q j)` is by definition `R[X] ⧸ (q j)`.
  have (j : ι) : Module.Free R (R[X] ⧸ Ideal.span {q j}) := hfree j
  have (j : ι) : Module.Finite R (R[X] ⧸ Ideal.span {q j}) := hfin j
  have : Module.Free R (Module.AEval' g) := .of_equiv (Module.AEval'.of g)
  have : Module.Finite R (Module.AEval' g) := .equiv (Module.AEval'.of g)
  -- Conjugating by `AEval'.of g` turns `g` into the action of `X`, which `φ` makes coordinatewise.
  have hg : (Module.AEval'.of g).conj g = Algebra.lsmul R R (Module.AEval' g) (X : R[X]) := by
    ext x
    rw [LinearEquiv.conj_apply_apply, ← Module.AEval'.X_smul_of, LinearEquiv.apply_symm_apply,
      Algebra.lsmul_coe]
  rw [← LinearEquiv.charpoly_conj (Module.AEval'.of g), hg,
    ← LinearEquiv.charpoly_conj (φ.restrictScalars R), φ.conj_lsmul_eq_piMap,
    LinearMap.charpoly_piMap]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  -- The action of `X` on `R[X] ⧸ (q j)` is multiplication by the class of `X`, which is by
  -- definition the root of `AdjoinRoot (q j)`.
  have hX : Algebra.lsmul R R (R[X] ⧸ Ideal.span {q j}) (X : R[X]) =
      Algebra.lmul R (AdjoinRoot (q j)) (AdjoinRoot.root (q j)) :=
    LinearMap.ext fun x ↦ Algebra.smul_def (X : R[X]) x
  exact (congrArg LinearMap.charpoly hX).trans (AdjoinRoot.charpoly_lmul_root (hq j))
