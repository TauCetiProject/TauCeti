/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot

/-!
# Polynomials with coefficients in `AdjoinRoot P`

For a commutative ring `R` and `P ∈ R[y]`, a polynomial in `x` with coefficients in
`R[y]/(P)` is the same as an element of `R[x][y]/(P)`. This file records the isomorphism
`(AdjoinRoot P)[X] ≃+* AdjoinRoot (P.map C)`. No hypothesis on `P` is needed. For monic `P` the
right-hand side is a finite free `R[x]`-algebra, so it has a norm down to `R[x]`.

## Main definitions

* `AdjoinRoot.polynomialEquiv P`: the ring isomorphism
  `(AdjoinRoot P)[X] ≃+* AdjoinRoot (P.map C)`.

## Main results

* `AdjoinRoot.polynomialEquiv_C`, `AdjoinRoot.polynomialEquiv_X`,
  `AdjoinRoot.polynomialEquiv_map_of`: the isomorphism acts on constants by the map induced by `C`,
  sends the variable `X` to the class of `X`, and the image of `g ∈ R[X]` to the class of `g`.
* `AdjoinRoot.polynomialEquiv_symm_mk`, `AdjoinRoot.polynomialEquiv_symm_root`,
  `AdjoinRoot.polynomialEquiv_symm_of`: its inverse evaluates a representative in `R[X][Y]` at
  `Y = root P`; in particular it sends the root to the constant `root P` and the class of
  `g ∈ R[X]` to the image of `g`.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] (P : R[X])

/-- Polynomials in `x` over `R[y]/(P)` are the elements of `R[x][y]/(P)`: the ring isomorphism
`(AdjoinRoot P)[X] ≃+* AdjoinRoot (P.map C)` that sends `C (root P)` to the root and `X` to the
class of `X`. -/
noncomputable def polynomialEquiv : (AdjoinRoot P)[X] ≃+* AdjoinRoot (P.map C) :=
  .ofRingHom
    (eval₂RingHom (AdjoinRoot.map C P (P.map C) dvd_rfl) (of (P.map C) X))
    (lift (mapRingHom (of P)) (C (root P)) (by
      rw [eval₂_map, mapRingHom_comp_C, ← hom_eval₂, eval₂_root, map_zero]))
    (by ext <;> simp) (by ext <;> simp)

/-- The isomorphism acts on constants by the map `AdjoinRoot P → AdjoinRoot (P.map C)` induced by
`C`. -/
@[simp]
theorem polynomialEquiv_C (a : AdjoinRoot P) :
    polynomialEquiv P (C a) = AdjoinRoot.map C P (P.map C) dvd_rfl a := by
  simp [polynomialEquiv]

/-- The variable goes to the class of the variable of `R[X]`. -/
@[simp]
theorem polynomialEquiv_X : polynomialEquiv P X = of (P.map C) X := by
  simp [polynomialEquiv]

/-- A polynomial with coefficients in `R` goes to its class. -/
@[simp]
theorem polynomialEquiv_map_of (g : R[X]) :
    polynomialEquiv P (g.map (of P)) = of (P.map C) g := by
  have h : ((polynomialEquiv P : (AdjoinRoot P)[X] →+* _).comp (mapRingHom (of P))) =
      of (P.map C) := by
    ext <;> simp
  exact congr($h g)

/-- The inverse isomorphism evaluates a representative in `R[X][Y]` at `Y = root P`. -/
@[simp]
theorem polynomialEquiv_symm_mk (F : R[X][X]) :
    (polynomialEquiv P).symm (mk (P.map C) F) =
      (F.map (mapRingHom (of P))).eval (C (root P)) := by
  simp [polynomialEquiv, eval_map]

/-- The inverse isomorphism sends the root to the constant `root P`. -/
@[simp]
theorem polynomialEquiv_symm_root : (polynomialEquiv P).symm (root _) = C (root P) := by
  rw [← mk_X, polynomialEquiv_symm_mk, Polynomial.map_X, eval_X]

/-- The inverse isomorphism sends the class of `g ∈ R[X]` to the image of `g`. -/
@[simp]
theorem polynomialEquiv_symm_of (g : R[X]) :
    (polynomialEquiv P).symm (of (P.map C) g) = g.map (of P) := by
  rw [RingEquiv.symm_apply_eq, polynomialEquiv_map_of]

end AdjoinRoot
