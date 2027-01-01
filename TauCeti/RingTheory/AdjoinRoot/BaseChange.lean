/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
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
* `IntermediateField.AdjoinSimple.algebraAdjoinRoot`: for `a` integral over a field `F`, with
  minimal polynomial `f`, the algebra structure of `R'[X] ⧸ (f)` over `F⟮a⟯`.
* `IntermediateField.AdjoinSimple.isPushout_adjoinRoot`: `R'[X] ⧸ (f)` is the pushout of `F⟮a⟯` and
  `R'` over `F`.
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

namespace IntermediateField.AdjoinSimple

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {a : E} (R' : Type*) [CommRing R']
  [Algebra F R'] (ha : IsIntegral F a)

/-- Let `a` be integral over `F` with minimal polynomial `π`. Over an `F`-algebra `R'`, the ring
`R'[X] ⧸ (π)` is an algebra over `F⟮a⟯`, through the isomorphism of `F⟮a⟯` with `F[X] ⧸ (π)` and
`AdjoinRoot.map`; the generator `a` acts as the root. -/
@[instance_reducible]
noncomputable def algebraAdjoinRoot :
    Algebra F⟮a⟯ (AdjoinRoot ((minpoly F a).map (algebraMap F R'))) :=
  ((AdjoinRoot.map (algebraMap F R') (minpoly F a) _ dvd_rfl).comp
    (adjoinRootEquivAdjoin F ha).symm.toRingHom).toAlgebra

/-- The structure map of `IntermediateField.AdjoinSimple.algebraAdjoinRoot` sends the generator of
`F⟮a⟯` to the root. -/
@[simp]
theorem algebraMap_adjoinRoot_gen :
    letI := algebraAdjoinRoot R' ha
    algebraMap F⟮a⟯ (AdjoinRoot ((minpoly F a).map (algebraMap F R'))) (gen F a) =
      AdjoinRoot.root _ := by
  let := algebraAdjoinRoot R' ha
  simp [RingHom.algebraMap_toAlgebra]

/-- The structure map of `IntermediateField.AdjoinSimple.algebraAdjoinRoot` is `F`-linear. -/
theorem isScalarTower_adjoinRoot :
    letI := algebraAdjoinRoot R' ha
    IsScalarTower F F⟮a⟯ (AdjoinRoot ((minpoly F a).map (algebraMap F R'))) := by
  let := algebraAdjoinRoot R' ha
  refine .of_algebraMap_eq fun r ↦ ?_
  rw [IsScalarTower.algebraMap_apply F R' (AdjoinRoot _)]
  simp [RingHom.algebraMap_toAlgebra]

/-- **The base change of a simple extension.** Let `a` be integral over `F` with minimal polynomial
`π`. For every `F`-algebra `R'`, the ring `R'[X] ⧸ (π)` is the base change of `F⟮a⟯` to `R'`. -/
theorem isPushout_adjoinRoot :
    letI := algebraAdjoinRoot R' ha
    haveI := isScalarTower_adjoinRoot R' ha
    Algebra.IsPushout F R' F⟮a⟯ (AdjoinRoot ((minpoly F a).map (algebraMap F R'))) := by
  let := AdjoinRoot.algebraOfMapEq (f := minpoly F a) (R' := R') rfl
  have := AdjoinRoot.isScalarTower_of_map_eq (f := minpoly F a) (R' := R') rfl
  have hp := AdjoinRoot.isPushout_of_map_eq (f := minpoly F a) (R' := R') rfl
  let := algebraAdjoinRoot R' ha
  have := isScalarTower_adjoinRoot R' ha
  -- Transport along `F[X] ⧸ (π) ≃ F⟮a⟯`.
  exact ⟨.comp_equiv (adjoinRootEquivAdjoin F ha).symm.toLinearEquiv
    (IsScalarTower.toAlgHom F (AdjoinRoot (minpoly F a)) _).toLinearMap hp.symm.out⟩

end IntermediateField.AdjoinSimple
