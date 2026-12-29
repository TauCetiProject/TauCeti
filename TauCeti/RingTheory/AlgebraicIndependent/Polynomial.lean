/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.Algebra.Polynomial.Bivariate.AlgebraicIndependent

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
  have h := (Bivariate.algebraicIndependent_C_X_X K).map'
    (f := Polynomial.mapAlgHom (Polynomial.aeval w : K[X] →ₐ[K] E))
    (Polynomial.map_injective _ (transcendental_iff_injective.mp hw))
  convert h.comp (Equiv.swap 0 1) (Equiv.swap 0 1).injective using 1
  ext i : 1
  fin_cases i <;> simp
