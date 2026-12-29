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
* `IntermediateField.exists_isPushout_adjoinRoot_map_minpoly`: for `a` integral over a field `F`,
  with minimal polynomial `f`, the pushout of `F⟮a⟯` and an `F`-algebra `R'` is `R'[X] ⧸ (f)`.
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

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {a : E}

/-- **The base change of a simple extension.** Let `a` be integral over `F` with minimal polynomial
`π`. Over an `F`-algebra `R'`, the ring `R'[X] ⧸ (π)` is an algebra over `F⟮a⟯`, with `a` acting as
the root, and it is the base change of `F⟮a⟯` to `R'`. -/
theorem exists_isPushout_adjoinRoot_map_minpoly (R' : Type*) [CommRing R'] [Algebra F R']
    (ha : IsIntegral F a) :
    ∃ (_ : Algebra F⟮a⟯ (AdjoinRoot ((minpoly F a).map (algebraMap F R'))))
      (_ : IsScalarTower F F⟮a⟯ (AdjoinRoot ((minpoly F a).map (algebraMap F R')))),
      Algebra.IsPushout F R' F⟮a⟯ (AdjoinRoot ((minpoly F a).map (algebraMap F R'))) ∧
        algebraMap F⟮a⟯ (AdjoinRoot ((minpoly F a).map (algebraMap F R')))
          (AdjoinSimple.gen F a) = AdjoinRoot.root _ := by
  let := AdjoinRoot.algebraOfMapEq (f := minpoly F a) (R' := R') rfl
  have := AdjoinRoot.isScalarTower_of_map_eq (f := minpoly F a) (R' := R') rfl
  have hp := AdjoinRoot.isPushout_of_map_eq (f := minpoly F a) (R' := R') rfl
  -- Transport the algebra structure of `F[X] ⧸ (π)` along `F[X] ⧸ (π) ≃ F⟮a⟯`.
  let e := adjoinRootEquivAdjoin F ha
  let φ : F⟮a⟯ →ₐ[F] AdjoinRoot ((minpoly F a).map (algebraMap F R')) :=
    (IsScalarTower.toAlgHom F (AdjoinRoot (minpoly F a)) _).comp e.symm.toAlgHom
  let := φ.toRingHom.toAlgebra
  have h : IsScalarTower F F⟮a⟯ (AdjoinRoot ((minpoly F a).map (algebraMap F R'))) :=
    .of_algebraMap_eq' φ.comp_algebraMap.symm
  refine ⟨_, h, ⟨.comp_equiv e.symm.toLinearEquiv
    (IsScalarTower.toAlgHom F (AdjoinRoot (minpoly F a)) _).toLinearMap hp.symm.out⟩, ?_⟩
  refine (congrArg (algebraMap (AdjoinRoot (minpoly F a)) _)
    (adjoinRootEquivAdjoin_symm_apply_gen F ha)).trans ?_
  simpa using AdjoinRoot.algebraMap_mk_of_map_eq (f := minpoly F a) (R' := R') rfl X

end IntermediateField
