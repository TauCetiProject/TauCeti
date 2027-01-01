/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Points
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Power
import TauCeti.CategoryTheory.Monoidal.Cartesian.Hom
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# First-order power cancellation for points of group schemes

Let `A` be a group scheme over `Spec k`, `R` a commutative `k`-algebra, and `M` an `R`-module.
A `(TrivSqZeroExt R M)`-point of `A` that reduces to the identity modulo `M` and has trivial `n`-th
power is itself the identity whenever `(n : R)` is a unit
(`TauCeti.SchemePointTopology.eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one`, and its natural
power form `TauCeti.SchemePointTopology.eq_one_of_mapAlgHom_fstHom_eq_one_of_pow_eq_one`).

This is proved by base-changing `A` to `Spec R` and applying the scaling law for powers on split
square-zero thickenings
(`TauCeti.GroupScheme.eq_one_of_zpow_eq_one_of_tangentTestReduction_comp_eq_one`), with no
smoothness or commutativity assumption on `A`.

## Main definitions

* `TauCeti.SchemePointTopology.tangentTestBaseChangePointsMulEquiv`: multiplicative equivalence
  between `tangentTest R M`-points of the base change of a monoid scheme `A` to `Spec R` and
  `(TrivSqZeroExt R M)`-points of `A`.

## Main results

* `TauCeti.SchemePointTopology.tangentTestBaseChangePointsMulEquiv_apply_val`: evaluating
  `tangentTestBaseChangePointsMulEquiv` projects along the first pullback projection.
* `TauCeti.SchemePointTopology.mapAlgHom_fstHom_tangentTestBaseChangePointsMulEquiv`: reducing a
  `tangentTest R M`-point of the base change along `tangentTestReduction R M` matches reducing its
  image along `fstHom k R M`.
* `TauCeti.SchemePointTopology.eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one`: a first-order
  point at the identity of a group scheme over `Spec k` with trivial `n`-th integer power is `1`
  when `IsUnit (n : R)`.
* `TauCeti.SchemePointTopology.eq_one_of_mapAlgHom_fstHom_eq_one_of_pow_eq_one`: natural-power
  form of the same cancellation theorem.

## References

* [Stacks Project, Tag 0BF5](https://stacks.math.columbia.edu/tag/0BF5) identifies tangent
  addition for a group scheme by restricting multiplication to the two unit axes.
* `TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Power` proves the split square-zero addition
  formula for monoid schemes and the integer-power formula for group schemes.
-/

public section

open scoped CategoryTheory.Obj

open CategoryTheory AlgebraicGeometry Limits MonObj TrivSqZeroExt
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme

universe u

namespace TauCeti.SchemePointTopology

variable {k R M : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [Module k M] [IsScalarTower k R M]

variable (R M) in
/-- Identification of `tangentTest R M`-points of the base change of a monoid scheme `A` over
`Spec k` to `Spec R` with `(TrivSqZeroExt R M)`-points of `A`, as a monoid isomorphism. -/
noncomputable def tangentTestBaseChangePointsMulEquiv (A : Over (Spec (.of k))) [MonObj A] :
    (tangentTest R M ⟶ (Over.pullback (Spec.algebraMap k R)).obj A) ≃*
      Points (R := TrivSqZeroExt R M) A.hom :=
  let e := ((Over.mapPullbackAdj (Spec.algebraMap k R)).homMulEquivOfMonObj
    (tangentTest R M) A).symm
  let e' := Hom.mulEquivCongrLeft (overMapObjOverMkIsoOverMk k R (TrivSqZeroExt R M)) A
  (e.trans e').trans (overHomMulEquiv (TrivSqZeroExt R M) A)

/-- Evaluating `tangentTestBaseChangePointsMulEquiv` gives the underlying scheme morphism
projected along the first pullback projection. -/
@[simp]
theorem tangentTestBaseChangePointsMulEquiv_apply_val (A : Over (Spec (.of k))) [MonObj A]
    (y : tangentTest R M ⟶ (Over.pullback (Spec.algebraMap k R)).obj A) :
    (tangentTestBaseChangePointsMulEquiv R M A y).val =
      y.left ≫ pullback.fst A.hom (Spec.algebraMap k R) := by
  simp only [tangentTestBaseChangePointsMulEquiv, MulEquiv.trans_apply, coe_overHomMulEquiv,
    overHomEquiv_apply_val, Hom.mulEquivCongrLeft_apply, Over.comp_left,
    overMapObjOverMkIsoOverMk_inv_left, Adjunction.homMulEquivOfMonObj_symm_apply,
    Over.mapPullbackAdj_homEquiv_symm_left]
  -- The remaining factor is the identity of `Spec (TrivSqZeroExt R M)`. Its target is the source of
  -- `y.left` only after unfolding `tangentTest`, so `simp` does not apply `Category.id_comp`.
  exact Category.id_comp _

/-- Reducing a `tangentTest R M`-point of the base change of `A` along `tangentTestReduction R M`
corresponds, under `Over.sectionsMulEquivPullback` and `overHomMulEquiv`, to reducing the
corresponding `(TrivSqZeroExt R M)`-point of `A` along `fstHom k R M`. -/
theorem mapAlgHom_fstHom_tangentTestBaseChangePointsMulEquiv (A : Over (Spec (.of k))) [MonObj A]
    (y : tangentTest R M ⟶ (Over.pullback (Spec.algebraMap k R)).obj A) :
    mapAlgHom (fstHom k R M) (tangentTestBaseChangePointsMulEquiv R M A y) =
      overHomMulEquiv R A (Over.sectionsMulEquivPullback (Spec.algebraMap k R) A
        (tangentTestReduction R M ≫ y)) := by
  have hfst : (fstHom R R M).toRingHom = (fstHom k R M).toRingHom := by
    ext x
    simp
  apply Subtype.ext
  simp only [mapAlgHom_val, tangentTestBaseChangePointsMulEquiv_apply_val, coe_overHomMulEquiv,
    overHomEquiv_apply_val, Over.sectionsMulEquivPullback,
    Over.sectionsMulEquivOfIsPullback_apply_left, Over.comp_left, tangentTestReduction_left, hfst,
    Category.assoc]

/-- **First-order power cancellation for points of a group scheme.** Let `A` be a group scheme over
`Spec k`, `R` a commutative `k`-algebra and `M` an `R`-module. Any `(TrivSqZeroExt R M)`-point `x`
of `A` that reduces to `1` along `fstHom k R M` and satisfies `x ^ n = 1` is itself `1`, whenever
`(n : R)` is a unit. No smoothness or commutativity assumption on `A` is required. -/
theorem eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one
    {A : Over (Spec (.of k))} [GrpObj A] {x : Points (R := TrivSqZeroExt R M) A.hom}
    (hx : mapAlgHom (fstHom k R M) x = 1) {n : ℤ} (hn : IsUnit (n : R)) (hxn : x ^ n = 1) :
    x = 1 := by
  let s : Spec (.of R) ⟶ Spec (.of k) := Spec.algebraMap k R
  let Φ := tangentTestBaseChangePointsMulEquiv R M A
  set y : tangentTest R M ⟶ (Over.pullback s).obj A := Φ.symm x
  have hred : tangentTestReduction R M ≫ y = 1 := by
    apply ((Over.sectionsMulEquivPullback s A).trans (overHomMulEquiv R A)).injective
    rw [MulEquiv.trans_apply, ← mapAlgHom_fstHom_tangentTestBaseChangePointsMulEquiv,
      Φ.apply_symm_apply, hx, map_one]
  have hyn : y ^ n = 1 := Φ.injective (by rw [map_zpow, Φ.apply_symm_apply, hxn, map_one])
  have hy1 : y = 1 :=
    eq_one_of_zpow_eq_one_of_tangentTestReduction_comp_eq_one y hred hn hyn
  calc
    x = Φ y := (Φ.apply_symm_apply x).symm
    _ = 1 := by rw [hy1, map_one]

/-- Natural-power form of `eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one`. -/
theorem eq_one_of_mapAlgHom_fstHom_eq_one_of_pow_eq_one
    {A : Over (Spec (.of k))} [GrpObj A] {x : Points (R := TrivSqZeroExt R M) A.hom}
    (hx : mapAlgHom (fstHom k R M) x = 1) {n : ℕ} (hn : IsUnit (n : R)) (hxn : x ^ n = 1) :
    x = 1 :=
  eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one hx (n := (n : ℤ))
    (by simpa using hn) (by simpa using hxn)

end TauCeti.SchemePointTopology
