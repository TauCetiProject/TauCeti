/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# A transcendental constant and the variable of a polynomial ring

If `w ∈ E` is transcendental over `K`, then in the polynomial ring `E[X]` the variable `X` and the
constant `C w` are algebraically independent over `K`. Equivalently, the evaluation
`K[x, y] → E[X]`, `x ↦ X`, `y ↦ w`, is injective; this lets an identity in `K[x, y]` be checked
after substituting the transcendental `w` for `y`.

## Main results

* `Transcendental.algebraicIndependent_X_C`: `X` and `C w` are algebraically independent.

The proof is adapted from `POLY/Composition/DicksonFactor.lean` in B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>.
-/

public section

open Polynomial

/-- If `w` is transcendental over `K`, then `X` and `C w` are algebraically independent over `K`
in `E[X]`. -/
theorem Transcendental.algebraicIndependent_X_C {K E : Type*} [CommRing K] [CommRing E]
    [Algebra K E] {w : E} (hw : Transcendental K w) :
    AlgebraicIndependent K ![(X : E[X]), C w] := by
  have hinj : Function.Injective (MvPolynomial.aeval (R := K) fun _ : Fin 1 ↦ w) :=
    algebraicIndependent_iff_injective_aeval.1 (algebraicIndependent_unique_type_iff.2 hw)
  -- The evaluation factors as `K[x, y] ≃ K[y][x] → E[X]`.
  have key : MvPolynomial.aeval (R := K) ![(X : E[X]), C w] =
      (Polynomial.mapAlgHom (MvPolynomial.aeval (R := K) fun _ : Fin 1 ↦ w)).comp
        (MvPolynomial.finSuccEquiv K 1).toAlgHom := by
    refine MvPolynomial.algHom_ext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]
  rw [algebraicIndependent_iff_injective_aeval, key]
  exact (Polynomial.map_injective _ hinj).comp (MvPolynomial.finSuccEquiv K 1).injective
