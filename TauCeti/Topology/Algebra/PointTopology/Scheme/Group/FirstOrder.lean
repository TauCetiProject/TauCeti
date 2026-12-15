/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Power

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
  between `tangentTest R M`-points of the base change of a group scheme `A` to `Spec R` and
  `(TrivSqZeroExt R M)`-points of `A`.

## Main results

* `TauCeti.SchemePointTopology.tangentTestBaseChangePointsMulEquiv_apply_val`: evaluating
  `tangentTestBaseChangePointsMulEquiv` projects along the first pullback projection.
* `TauCeti.SchemePointTopology.eq_one_of_mapAlgHom_fstHom_eq_one_of_zpow_eq_one`: a first-order
  point at the identity of a group scheme over `Spec k` with trivial `n`-th integer power is `1`
  when `IsUnit (n : R)`.
* `TauCeti.SchemePointTopology.eq_one_of_mapAlgHom_fstHom_eq_one_of_pow_eq_one`: natural-power
  form of the same cancellation theorem.

## References

* [Stacks Project, Tag 0BF5](https://stacks.math.columbia.edu/tag/0BF5), for the action of powers
  on first-order infinitesimal points of a group scheme without smoothness.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonObj TrivSqZeroExt
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme

universe u

namespace TauCeti.SchemePointTopology

variable {k R M : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [Module k M] [IsScalarTower k R M]

variable (R M) in
/-- Identification of `tangentTest R M`-points of the base change of a group scheme `A` over
`Spec k` to `Spec R` with `(TrivSqZeroExt R M)`-points of `A`, as a group isomorphism. -/
noncomputable def tangentTestBaseChangePointsMulEquiv (A : Over (Spec (.of k))) [GrpObj A] :
    (tangentTest R M ⟶ ((Over.pullback (Spec.algebraMap k R)).mapGrp.obj (Grp.mk A)).X) ≃*
      Points (R := TrivSqZeroExt R M) A.hom :=
  let s : Spec (.of R) ⟶ Spec (.of k) := Spec.algebraMap k R
  let e : (Over.map s).obj (tangentTest R M) ≅
      Over.mk (Spec.algebraMap k (TrivSqZeroExt R M)) :=
    Over.isoMk (Iso.refl _) (by
      simp only [Over.map_obj_hom, tangentTest, Over.mk_hom, Iso.refl_hom, Category.id_comp, s,
        Spec.algebraMap, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext
        (IsScalarTower.algebraMap_eq k R (TrivSqZeroExt R M)).symm))
  ((baseChangePointMulEquiv s (Grp.mk A) (tangentTest R M)).trans
    (((yonedaGrpObj A).mapIso e.symm.op).groupIsoToMulEquiv)).trans
    (overHomMulEquiv (TrivSqZeroExt R M) A)

/-- Evaluating `tangentTestBaseChangePointsMulEquiv` gives the underlying scheme morphism
projected along the first pullback projection. -/
theorem tangentTestBaseChangePointsMulEquiv_apply_val (A : Over (Spec (.of k))) [GrpObj A]
    (y : tangentTest R M ⟶ ((Over.pullback (Spec.algebraMap k R)).mapGrp.obj (Grp.mk A)).X) :
    (tangentTestBaseChangePointsMulEquiv R M A y).val =
      y.left ≫ pullback.fst A.hom (Spec.algebraMap k R) := by
  let s : Spec (.of R) ⟶ Spec (.of k) := Spec.algebraMap k R
  let e : (Over.map s).obj (tangentTest R M) ≅
      Over.mk (Spec.algebraMap k (TrivSqZeroExt R M)) :=
    Over.isoMk (Iso.refl _) (by
      simp only [Over.map_obj_hom, tangentTest, Over.mk_hom, Iso.refl_hom, Category.id_comp, s,
        Spec.algebraMap, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext
        (IsScalarTower.algebraMap_eq k R (TrivSqZeroExt R M)).symm))
  let p := baseChangePointMulEquiv s (Grp.mk A) (tangentTest R M) y
  have h : ((yonedaGrpObj A).mapIso e.symm.op).groupIsoToMulEquiv p = e.inv ≫ p := by
    simp only [Iso.groupIsoToMulEquiv, MonoidHom.toMulEquiv_apply, Functor.mapIso_hom]
    -- The Yoneda group functor acts by precomposition.
    rfl
  have h1 : tangentTestBaseChangePointsMulEquiv R M A y =
      overHomMulEquiv (TrivSqZeroExt R M) A (e.inv ≫ p) := by
    refine (MulEquiv.trans_apply _ (overHomMulEquiv (TrivSqZeroExt R M) A) y).trans ?_
    exact congrArg (overHomMulEquiv (TrivSqZeroExt R M) A)
      ((MulEquiv.trans_apply (baseChangePointMulEquiv s (Grp.mk A) (tangentTest R M))
        (((yonedaGrpObj A).mapIso e.symm.op).groupIsoToMulEquiv) y).trans h)
  rw [h1, coe_overHomMulEquiv, overHomEquiv_apply_val, Over.comp_left]
  simp only [e, Over.isoMk_inv_left, Iso.refl_inv]
  exact (Category.id_comp p.left).trans
    (baseChangePointMulEquiv_apply_left s (Grp.mk A) (tangentTest R M) y)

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
  set y : tangentTest R M ⟶ ((Over.pullback s).mapGrp.obj (Grp.mk A)).X := Φ.symm x
  have hred : tangentTestReduction R M ≫ y = 1 := by
    apply (baseChangePointMulEquiv s (Grp.mk A) (Over.mk (𝟙 (Spec (.of R))))).injective
    rw [map_one]
    apply Over.OverMorphism.ext
    have hfst := congrArg Subtype.val ((Φ.apply_symm_apply x).symm ▸ hx)
    rw [mapAlgHom_val, one_val] at hfst
    have h1 : (baseChangePointMulEquiv s (Grp.mk A) (Over.mk (𝟙 (Spec (.of R))))
        (tangentTestReduction R M ≫ y)).left =
        (tangentTestReduction R M).left ≫ (Φ y).val := by
      rw [baseChangePointMulEquiv_apply_left, Over.comp_left]
      exact (Category.assoc (tangentTestReduction R M).left y.left (pullback.fst A.hom s)).trans
        (congrArg ((tangentTestReduction R M).left ≫ ·)
          (tangentTestBaseChangePointsMulEquiv_apply_val A y).symm)
    have hfstHom : (fstHom R R M).toRingHom = (fstHom k R M).toRingHom := RingHom.ext fun _ ↦ rfl
    rw [h1, tangentTestReduction_left, hfstHom, hfst]
    simp [Hom.one_def, s, Over.map_obj_hom]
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
