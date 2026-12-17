/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FDRep.Projective
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.GreenRing

import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal

/-!
# The diagonal tensor `G₀(k[G])`-module on `K₀(proj k[G])` and the Cartan ideal

For a field `k` and finite group `G`, let `G₀(k[G]) = ExactK0 (finiteModulesExactStructure k[G])`
be the exact Grothendieck ring of finitely generated `k[G]`-modules under the diagonal tensor
product, and `K₀(proj k[G]) = ExactK0 (finiteProjectiveModulesExactStructure k[G])` the
Grothendieck group of finitely generated projective `k[G]`-modules, linked by the Cartan
homomorphism `TauCeti.cartanMap k[G] : K₀(proj k[G]) →+ G₀(k[G])`.

For a finite-dimensional representation `V` and a finitely generated projective `k[G]`-module
`P`, the diagonal tensor product `V ⊗[k] P` is again finitely generated projective. This module
uses that to put a `G₀(k[G])`-module structure, and by restriction a `repRing k G`-module
structure, on `K₀(proj k[G])`. It proves that `cartanMap k[G]` is `G₀(k[G])`-linear
(`TauCeti.cartanMap_smul`), so that its range is an ideal, the *Cartan ideal*
`TauCeti.cartanIdealK0 k G` of `G₀(k[G])`.

The object-level constructions `projObjToFDRep` and `FDRep.tensorProjObj`, and their
functorial forms `TauCeti.projToFDRepFunctor` and `TauCeti.fdRepTensor{Left,Right}ProjFunctor`,
live in `TauCeti.RepresentationTheory.FDRep.Projective`, which this module imports; this
module keeps the Grothendieck-group API built on them.

This file is ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/ProjectiveIdeal/Basic.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license.

## Main declarations

- `CategoryTheory.ObjectProperty.FullSubcategory.cartanMap_of_eq_fdRepK0RingEquiv_projObjToFDRep`
- `TauCeti.groupAlgebraProjSMulHom`,
  `TauCeti.instSMulGroupAlgebraK0ProjK0`, `TauCeti.instModuleGroupAlgebraK0ProjK0`,
  `TauCeti.instModuleRepRingProjK0`
- `TauCeti.cartanMap_smul`, `TauCeti.cartanLinearMapK0`, `TauCeti.cartanIdealK0`,
  `TauCeti.mem_cartanIdealK0_iff`
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidAlgebra TensorProduct

namespace CategoryTheory.ObjectProperty.FullSubcategory

open TauCeti

universe u

variable {k G : Type u} [Field k] [Monoid G] [Finite G]

/-- Under `TauCeti.fdRepK0RingEquiv`, `cartanMap k[G] [P]` corresponds to `[P.projObjToFDRep]`. -/
theorem cartanMap_of_eq_fdRepK0RingEquiv_projObjToFDRep
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    cartanMap k[G] (ExactK0.of.{u} P) =
      fdRepK0RingEquiv k G (ExactK0.of.{u} P.projObjToFDRep) := by
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  let VP := P.projObjToFDRep
  have : Module.Finite k[G] (_root_.Representation.asModule VP.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let eAs : _root_.Representation.asModule VP.ρ ≃ₗ[k[G]] P.obj :=
    P.projObjToFDRepAsModuleEquiv
  have hIso : (⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
      (finiteProjectiveModules_iff.mp P.property).1⟩ : FGModuleCat.{u} k[G]) ≅
      FGModuleCat.of k[G] (_root_.Representation.asModule VP.ρ) := eAs.symm.toFGModuleCatIso
  rw [cartanMap_of, fdRepK0RingEquiv_of VP, ExactK0.of_congr hIso]

end CategoryTheory.ObjectProperty.FullSubcategory

namespace TauCeti

universe u

section DiagonalTensorModule

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- Tensoring with a fixed representation on the right and then passing along
`TauCeti.fdRepEquivalence` preserves conflations: this is the monoidal exactness of the
abelian structure on representations composed with the exactness of the equivalence. -/
private theorem isConflationExact_tensorRight_fdRepEquivalence
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (ExactStructure.abelian (FDRep k G)).IsConflationExact
      (finiteModulesExactStructure k[G])
      ((tensorRight P.projObjToFDRep) ⋙ (fdRepEquivalence k G).functor) :=
  (ExactStructure.IsMonoidal.isConflationExact_tensorRight P.projObjToFDRep).comp
    (isConflationExact_fdRepEquivalence_functor k G)

/-- Tensoring with a fixed finitely generated projective module on the representation
side preserves conflations: a conflation of representations stays a conflation after
tensoring with `P.projObjToFDRep`, and the equivalence to finitely generated modules
carries it to a conflation of finitely generated projective modules. -/
theorem isConflationExact_fdRepTensorRightProjFunctor
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (ExactStructure.abelian (FDRep k G)).IsConflationExact
      (finiteProjectiveModulesExactStructure k[G]) (fdRepTensorRightProjFunctor P) :=
  ⟨fun {S} hS ↦ by
    rw [finiteProjectiveModulesExactStructure_conflation_iff, ← ShortComplex.map_comp]
    have h2 := (isConflationExact_tensorRight_fdRepEquivalence P).map_conflation hS
    rw [finiteModulesExactStructure_conflation_iff, ← ShortComplex.map_comp] at h2
    exact ShortComplex.shortExact_of_iso
      (((S.map (tensorRight P.projObjToFDRep)).mapNatIso
        (eqToIso (fdRepEquivalence_functor_comp_ι k G))).trans
        (S.mapNatIso (fdRepTensorRightProjFunctorCompιIso P).symm)) h2⟩

/-- Tensoring with a fixed finite-dimensional representation preserves conflations of
finitely generated projective modules: every conflation of projective modules splits,
and every additive functor preserves split conflations. -/
theorem isConflationExact_fdRepTensorLeftProjFunctor (V : FDRep k G) :
    (finiteProjectiveModulesExactStructure k[G]).IsConflationExact
      (finiteProjectiveModulesExactStructure k[G]) (fdRepTensorLeftProjFunctor V) := by
  rw [finiteProjectiveModulesExactStructure_eq_split]
  exact ExactStructure.isConflationExact_split _

private noncomputable def fdRepProjBiadditiveInvariant :
    ExactK0.BiadditiveInvariant (ExactStructure.abelian (FDRep k G))
      (finiteProjectiveModulesExactStructure k[G])
      (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) where
  obj V P := ExactK0.of.{u} (V.tensorProjObj P)
  map_iso₁ {V V'} e P :=
    (ExactK0.of_congr.{u} (fdRepTensorRightProjFunctorObjIso P V).symm).trans
      ((ExactK0.of_congr.{u} ((fdRepTensorRightProjFunctor P).mapIso e)).trans
        (ExactK0.of_congr.{u} (fdRepTensorRightProjFunctorObjIso P V')))
  map_conflation₂ V {S} hS := by
    have h := ExactK0.of_conflation.{u}
      ((isConflationExact_fdRepTensorLeftProjFunctor V).map_conflation hS)
    rw [ShortComplex.map_X₂, ShortComplex.map_X₁, ShortComplex.map_X₃] at h
    rw [ExactK0.of_congr.{u} (fdRepTensorLeftProjFunctorObjIso V S.X₂),
      ExactK0.of_congr.{u} (fdRepTensorLeftProjFunctorObjIso V S.X₁),
      ExactK0.of_congr.{u} (fdRepTensorLeftProjFunctorObjIso V S.X₃)] at h
    exact h
  map_conflation₁ {S} hS P := by
    have h := ExactK0.of_conflation.{u}
      ((isConflationExact_fdRepTensorRightProjFunctor P).map_conflation hS)
    rw [ShortComplex.map_X₂, ShortComplex.map_X₁, ShortComplex.map_X₃] at h
    rw [ExactK0.of_congr.{u} (fdRepTensorRightProjFunctorObjIso P S.X₂),
      ExactK0.of_congr.{u} (fdRepTensorRightProjFunctorObjIso P S.X₁),
      ExactK0.of_congr.{u} (fdRepTensorRightProjFunctorObjIso P S.X₃)] at h
    exact h

variable (k G) in
/-- Biadditive action homomorphism `G₀(k[G]) →+ K₀(proj k[G]) →+ K₀(proj k[G])` induced by
diagonal tensoring of representations with finitely generated projective `k[G]`-modules. -/
noncomputable def groupAlgebraProjSMulHom :
    ExactK0.{u} (finiteModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) →+
        ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) :=
  (ExactK0.BiadditiveInvariant.bilift.{u, u}
    (fdRepProjBiadditiveInvariant (k := k) (G := G))).comp
      (fdRepK0RingEquiv k G).symm.toAddMonoidHom

/-- On generator classes `[V]` and `[P]`, `groupAlgebraProjSMulHom` sends `([V], [P])` to
`[V ⊗_k P]`. -/
theorem _root_.FDRep.groupAlgebraProjSMulHom_fdRepK0RingEquiv_of_of (V : FDRep k G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    groupAlgebraProjSMulHom k G (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) (ExactK0.of.{u} P) =
      ExactK0.of.{u} (V.tensorProjObj P) := by
  have h : (fdRepK0RingEquiv k G).symm.toAddMonoidHom
      (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) = ExactK0.of.{u} V :=
    (fdRepK0RingEquiv k G).symm_apply_apply (ExactK0.of.{u} V)
  rw [groupAlgebraProjSMulHom, AddMonoidHom.comp_apply, h,
    ExactK0.BiadditiveInvariant.bilift_of_of]
  rfl

/-- Unitality of `groupAlgebraProjSMulHom`: `1` in `G₀(k[G])` acts as the identity on
`K₀(proj k[G])`. -/
theorem groupAlgebraProjSMulHom_one
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    groupAlgebraProjSMulHom k G 1 u = u := by
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := groupAlgebraProjSMulHom k G 1) (g := AddMonoidHom.id _) fun P ↦ ?_) u
  rw [← map_one (fdRepK0RingEquiv k G), ExactK0.one_def,
    FDRep.groupAlgebraProjSMulHom_fdRepK0RingEquiv_of_of, AddMonoidHom.id_apply]
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  let ρP := P.projObjToFDRep.ρ
  let U : FDRep k G := 𝟙_ (FDRep k G)
  let eUnit : _root_.Representation.Equiv U.ρ (_root_.Representation.trivial k G k) :=
    _root_.Representation.Equiv.mk (LinearEquiv.refl k _)
      fun g ↦ by
        have hU : U.ρ g = LinearMap.id := FDRep.tensorUnit_ρ g
        rw [hU]
        rfl
  let e2 : (_root_.Representation.tprod U.ρ ρP).asModule ≃ₗ[k[G]] P.obj :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv
      ((_root_.Representation.Equiv.tprod eUnit (.refl ρP)).trans
        (_root_.Representation.TensorProduct.lid k ρP))).trans
      P.projObjToFDRepAsModuleEquiv
  exact ExactK0.of_congr.{u} (ObjectProperty.isoMk _
    (eqToIso (FDRep.tensorProjObj_obj U P) ≪≫ e2.toModuleIso))

/-- Multiplicativity of `groupAlgebraProjSMulHom` in the `G₀(k[G])` variable. -/
theorem groupAlgebraProjSMulHom_mul
    (x y : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    groupAlgebraProjSMulHom k G (x * y) u =
      groupAlgebraProjSMulHom k G x (groupAlgebraProjSMulHom k G y u) := by
  refine DFunLike.congr_fun (AddMonoidHom.ext_iff₂.1
    (fdRepK0RingEquiv_hom_ext₂
      (f := AddMonoidHom.mul.compr₂ (groupAlgebraProjSMulHom k G))
      (g := ((AddMonoidHom.compHom (M := ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]))
        ).comp (groupAlgebraProjSMulHom k G)).compl₂ (groupAlgebraProjSMulHom k G))
      fun V W ↦ ExactK0.hom_ext fun P ↦ ?_) x y) u
  simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.mul_apply, AddMonoidHom.compHom_apply_apply, ← map_mul, ExactK0.of_mul_of,
    FDRep.groupAlgebraProjSMulHom_fdRepK0RingEquiv_of_of]
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  let : Module k (W.tensorProjObj P).obj :=
    Module.restrictScalars k k[G] (W.tensorProjObj P).obj
  have : IsScalarTower k k[G] (W.tensorProjObj P).obj :=
    IsScalarTower.restrictScalars k k[G] (W.tensorProjObj P).obj
  let ρP := P.projObjToFDRep.ρ
  let ρWP := (W.tensorProjObj P).projObjToFDRep.ρ
  let eWP : _root_.Representation.Equiv ρWP (_root_.Representation.tprod W.ρ ρP) :=
    TauCeti.Representation.equivOfAsModuleLinearEquiv
      ((W.tensorProjObj P).projObjToFDRepAsModuleEquiv.trans
        (eqToIso (FDRep.tensorProjObj_obj W P)).toLinearEquiv)
  let VW : FDRep k G := V ⊗ W
  let eAssoc : (_root_.Representation.tprod VW.ρ ρP).Equiv
      (_root_.Representation.tprod V.ρ ρWP) :=
    ((_root_.Representation.Equiv.tprod (FDRep.tprodEquiv V W) (.refl ρP)).trans
      ((_root_.Representation.TensorProduct.assoc V.ρ W.ρ ρP).trans
        (_root_.Representation.Equiv.tprod (.refl V.ρ) eWP.symm)))
  exact ExactK0.of_congr.{u} (ObjectProperty.isoMk _
    (eqToIso (FDRep.tensorProjObj_obj VW P) ≪≫
      (TauCeti.Representation.asModuleLinearEquivOfEquiv eAssoc).toModuleIso ≪≫
      eqToIso (FDRep.tensorProjObj_obj V (W.tensorProjObj P)).symm))

/-- Diagonal tensor scalar multiplication of `G₀(k[G])` on `K₀(proj k[G])`. -/
noncomputable instance instSMulGroupAlgebraK0ProjK0 :
    SMul (ExactK0.{u} (finiteModulesExactStructure k[G]))
      (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) where
  smul x u := groupAlgebraProjSMulHom k G x u

/-- Definitional unfolding of scalar multiplication of `G₀(k[G])` on `K₀(proj k[G])`. -/
theorem smul_projK0_def (x : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    x • u = groupAlgebraProjSMulHom k G x u := (rfl)

/-- Canonical `G₀(k[G])`-module structure on `K₀(proj k[G])` given by the diagonal tensor product
of finite-dimensional representations with finitely generated projective `k[G]`-modules. -/
noncomputable instance instModuleGroupAlgebraK0ProjK0 :
    Module (ExactK0.{u} (finiteModulesExactStructure k[G]))
      (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) where
  one_smul := groupAlgebraProjSMulHom_one
  mul_smul := groupAlgebraProjSMulHom_mul
  smul_zero x := map_zero (groupAlgebraProjSMulHom k G x)
  smul_add x := map_add (groupAlgebraProjSMulHom k G x)
  add_smul x y u := by
    rw [smul_projK0_def, smul_projK0_def, smul_projK0_def, map_add, AddMonoidHom.add_apply]
  zero_smul u := by rw [smul_projK0_def, map_zero, AddMonoidHom.zero_apply]

/-- Scalar action of `fdRepK0RingEquiv k G [V]` on `[P]` in `K₀(proj k[G])` equals `[V ⊗_k P]`. -/
theorem _root_.FDRep.fdRepK0RingEquiv_of_smul_of (V : FDRep k G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    fdRepK0RingEquiv k G (ExactK0.of.{u} V) •
        (ExactK0.of.{u} P : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) =
      ExactK0.of.{u} (V.tensorProjObj P) :=
  FDRep.groupAlgebraProjSMulHom_fdRepK0RingEquiv_of_of V P

/-- Diagonal tensor evaluation on the group-algebra module class of a representation `V` and a
finitely generated projective `k[G]`-module `P`. -/
@[simp]
theorem _root_.FDRep.of_asModule_smul_of (V : FDRep k G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    letI : Module.Finite k[G] (_root_.Representation.asModule V.ρ) :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    (ExactK0.of.{u} (FGModuleCat.of k[G] (_root_.Representation.asModule V.ρ)) :
        ExactK0.{u} (finiteModulesExactStructure k[G])) •
        (ExactK0.of.{u} P : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) =
      ExactK0.of.{u} (V.tensorProjObj P) := by
  rw [← fdRepK0RingEquiv_of, FDRep.fdRepK0RingEquiv_of_smul_of]

/-- Canonical `repRing k G`-module structure on `K₀(proj k[G])` obtained by pulling back the
`G₀(k[G])`-action along `repRingToGroupAlgebraK0 k G`. -/
noncomputable instance instModuleRepRingProjK0 :
    Module (repRing k G) (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :=
  Module.compHom (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]))
    (repRingToGroupAlgebraK0 k G)

/-- Definitional unfolding of scalar multiplication of `repRing k G` on `K₀(proj k[G])`. -/
theorem repRing_smul_projK0_def (r : repRing k G)
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    r • u = repRingToGroupAlgebraK0 k G r • u := (rfl)

/-- Action of a representation-ring generator `[V]` on a projective class `[P]` in `K₀(proj k[G])`.
-/
@[simp, grind =]
theorem _root_.FDRep.splitK0_of_smul_projK0_of (V : FDRep k G)
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (SplitK0.of V : repRing k G) •
        (ExactK0.of.{u} P : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) =
      ExactK0.of.{u} (V.tensorProjObj P) := by
  rw [repRing_smul_projK0_def, repRingToGroupAlgebraK0_of, FDRep.of_asModule_smul_of]

/-- **The Cartan map is `G₀(k[G])`-linear**: `cartanMap k[G] (x • u) = x * cartanMap k[G] u`. -/
@[simp, grind =]
theorem cartanMap_smul (x : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanMap k[G] (x • u) = x * cartanMap k[G] u := by
  refine AddMonoidHom.ext_iff₂.1 (hom_ext_fdRep
    (F := (groupAlgebraProjSMulHom k G).compr₂ (cartanMap k[G]))
    (F' := AddMonoidHom.mul.compl₂ (cartanMap k[G]))
    fun V ↦ ExactK0.hom_ext fun P ↦ ?_) x u
  simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.mul_apply]
  rw [← smul_projK0_def, FDRep.of_asModule_smul_of, cartanMap_of,
    ObjectProperty.FullSubcategory.cartanMap_of_eq_fdRepK0RingEquiv_projObjToFDRep,
    ← fdRepK0RingEquiv_of V, ← map_mul,
    ExactK0.of_mul_of, fdRepK0RingEquiv_of]
  exact ExactK0.of_congr (ObjectProperty.isoMk _
    (eqToIso (FDRep.tensorProjObj_obj V P) ≪≫
      (TauCeti.Representation.asModuleLinearEquivOfEquiv
        (FDRep.tprodEquiv V P.projObjToFDRep)).symm.toModuleIso))

variable (k G) in
/-- `cartanMap k[G]` bundled as a `G₀(k[G])`-linear map `K₀(proj k[G]) →ₗ[G₀(k[G])] G₀(k[G])`. -/
noncomputable def cartanLinearMapK0 :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) →ₗ[
      ExactK0.{u} (finiteModulesExactStructure k[G])]
      ExactK0.{u} (finiteModulesExactStructure k[G]) where
  toFun := cartanMap k[G]
  map_add' := map_add (cartanMap k[G])
  map_smul' x u := by simp [cartanMap_smul]

variable (k G) in
/-- Definitional unfolding of `TauCeti.cartanLinearMapK0`. -/
theorem cartanLinearMapK0_apply (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanLinearMapK0 k G u = cartanMap k[G] u := (rfl)

/-- The underlying function of `TauCeti.cartanLinearMapK0` is `TauCeti.cartanMap`. -/
@[simp, grind =]
theorem coe_cartanLinearMapK0 : ⇑(cartanLinearMapK0 k G) = cartanMap k[G] := (rfl)

/-- The underlying additive homomorphism of `TauCeti.cartanLinearMapK0` is `TauCeti.cartanMap`. -/
@[simp, grind =]
theorem toAddMonoidHom_cartanLinearMapK0 :
    (cartanLinearMapK0 k G).toAddMonoidHom = cartanMap k[G] := (rfl)

variable (k G) in
/-- **The Cartan ideal** `cartanIdealK0 k G` of `G₀(k[G])`, defined as the `G₀(k[G])`-linear range
of `cartanLinearMapK0 k G`. -/
noncomputable def cartanIdealK0 : Ideal (ExactK0.{u} (finiteModulesExactStructure k[G])) :=
  LinearMap.range (cartanLinearMapK0 k G)

variable (k G) in
/-- Definitional unfolding of `TauCeti.cartanIdealK0` as `LinearMap.range (cartanLinearMapK0 k G)`.
-/
theorem cartanIdealK0_def : cartanIdealK0 k G = LinearMap.range (cartanLinearMapK0 k G) := (rfl)

/-- Membership in `TauCeti.cartanIdealK0 k G` coincides with membership in the range of
`TauCeti.cartanMap k[G]`. -/
@[simp, grind =]
theorem mem_cartanIdealK0_iff {x : ExactK0.{u} (finiteModulesExactStructure k[G])} :
    x ∈ cartanIdealK0 k G ↔ x ∈ (cartanMap k[G]).range := by
  simp only [cartanIdealK0_def, LinearMap.mem_range, AddMonoidHom.mem_range,
    coe_cartanLinearMapK0]

end DiagonalTensorModule

end TauCeti
