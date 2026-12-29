/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# `AdjoinRoot` as a pushout

Let `R'` be an algebra over a commutative ring `R`, let `f : R[X]` and let `g : R'[X]` be the image
of `f`. The map `R[X] ⧸ (f) → R'[X] ⧸ (g)` exhibits `R'[X] ⧸ (g)` as the base change of
`R[X] ⧸ (f)` to `R'`. This file states this as `Algebra.IsPushout`, the form in which base change
results for algebras are usually applied; the corresponding isomorphism is
`AdjoinRoot.algebraTensorAlgEquiv`.

The polynomial `g` is a variable with a proof of `f.map (algebraMap R R') = g`, so that the results
apply when the image of `f` is given by another expression.

## Main declarations

* `AdjoinRoot.algebraOfMapEq`: the algebra structure of `R'[X] ⧸ (g)` over `R[X] ⧸ (f)`.
* `AdjoinRoot.isPushout_of_map_eq`: `R'[X] ⧸ (g)` is the pushout of `R[X] ⧸ (f)` and `R'` over `R`.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] {f : R[X]} {g : R'[X]}
  (h : f.map (algebraMap R R') = g)

/-- If `g` is the image of `f` over `R'`, then `R'[X] ⧸ (g)` is an algebra over `R[X] ⧸ (f)`,
through the map `AdjoinRoot.map` that sends the class of a polynomial to the class of its image. -/
@[instance_reducible]
noncomputable def algebraOfMapEq : Algebra (AdjoinRoot f) (AdjoinRoot g) :=
  (map (algebraMap R R') f g h.symm.dvd).toAlgebra

/-- The structure map of `AdjoinRoot.algebraOfMapEq` sends the class of a polynomial to the class of
its image. -/
@[simp]
theorem algebraMap_mk_of_map_eq (p : R[X]) :
    letI := algebraOfMapEq h
    algebraMap (AdjoinRoot f) (AdjoinRoot g) (mk f p) = mk g (p.map (algebraMap R R')) :=
  map_mk _ p

/-- The structure map of `AdjoinRoot.algebraOfMapEq` is `R`-linear. -/
theorem isScalarTower_of_map_eq :
    letI := algebraOfMapEq h
    IsScalarTower R (AdjoinRoot f) (AdjoinRoot g) :=
  letI := algebraOfMapEq h
  .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R R' (AdjoinRoot g), algebraMap_eq, algebraMap_eq, ← mk_C,
      ← mk_C, algebraMap_mk_of_map_eq h, Polynomial.map_C]

/-- **`AdjoinRoot` commutes with base change.** If `g` is the image of `f` over `R'`, then
`R'[X] ⧸ (g)` is the base change of `R[X] ⧸ (f)` to `R'`. -/
theorem isPushout_of_map_eq :
    letI := algebraOfMapEq h
    haveI := isScalarTower_of_map_eq h
    Algebra.IsPushout R (AdjoinRoot f) R' (AdjoinRoot g) := by
  let := algebraOfMapEq h
  have := isScalarTower_of_map_eq h
  refine .symm ⟨.of_equiv ((algebraTensorAlgEquiv R' f).trans
    (algEquivOfEq R' _ _ h)).toLinearEquiv fun x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := mk_surjective x
  simp only [AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply, algebraTensorAlgEquiv_one_tmul_mk,
    coe_algEquivOfEq, algHomOfDvd_mk, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
    algebraMap_mk_of_map_eq h]

end AdjoinRoot
