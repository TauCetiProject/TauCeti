/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Finrank

import TauCeti.LinearAlgebra.Exact
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal

/-!
# Contragredient duality on the Grothendieck ring of a group algebra

For a field `k` and a finite group `G`, taking the contragredient representation `V ↦ V^*` is
exact on finite-dimensional representations: over a field, transposing a short exact sequence of
vector spaces gives a short exact sequence. It therefore descends to the exact Grothendieck group
`G₀(k[G])` of finitely generated `k[G]`-modules. Since `(V ⊗ W)^* ≅ V^* ⊗ W^*` and `V^{**} ≅ V`
for finite-dimensional `V`, the descended map is an involutive ring automorphism
`TauCeti.groupAlgebraDualK0` sending `[V]` to `[V^*]`.

The duality preserves the virtual dimension `TauCeti.finrankK0` and commutes with restriction
`TauCeti.resK0` to a subgroup.

This file is support for §3.1 of the `ModularCharactersAndBlocks` roadmap: it supplies the
dual-`K₀` input to the pairing machinery around `projectiveModuleCharacter`. It is not itself a
roadmap headline.

This file is ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/FrobeniusReciprocity.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license.

## Main declarations

* `TauCeti.groupAlgebraDualK0`: contragredient duality on `G₀(k[G])`, as an involutive ring
  automorphism.
* `TauCeti.groupAlgebraDualK0_fdRepK0RingEquiv_of` and `TauCeti.groupAlgebraDualK0_of_asModule`:
  the class of `V` goes to the class of `V^*`.
* `TauCeti.groupAlgebraDualK0_involutive`, `TauCeti.groupAlgebraDualK0_apply_apply` and
  `TauCeti.groupAlgebraDualK0_symm`: the duality is self-inverse.
* `TauCeti.finrankK0_groupAlgebraDualK0`: the duality preserves virtual dimension.
* `TauCeti.resK0_groupAlgebraDualK0`: restriction to a subgroup commutes with the duality.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

section Duality

variable {k G : Type u} [Field k] [Group G] [Finite G]

private theorem hom_ext_fdRep_of {H : Type u} [Group H] [Finite H] {A : Type*} [AddCommGroup A]
    {f g : ExactK0.{u} (finiteModulesExactStructure k[H]) →+ A}
    (h : ∀ V : FDRep k H,
      f (fdRepK0RingEquiv k H (ExactK0.of.{u} V)) = g (fdRepK0RingEquiv k H (ExactK0.of.{u} V))) :
    f = g :=
  hom_ext_fdRep fun V ↦ by simpa only [← fdRepK0RingEquiv_of] using h V

private noncomputable def fdRepDualObj (V : FDRep k G) : FDRep k G :=
  FDRep.of (_root_.Representation.dual V.ρ)

private noncomputable def reprEvalEquiv {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : _root_.Representation k G V) : ρ.Equiv ρ.dual.dual :=
  .mk (Module.evalEquiv k V) fun g ↦ LinearMap.ext fun v ↦ LinearMap.ext fun f ↦ by
    simp [_root_.Representation.dual_apply, Module.Dual.transpose_apply]

omit [Finite G] in
private theorem shortExact_fdRepDual {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    ∃ T : ShortComplex (FDRep k G),
      T.X₁ = fdRepDualObj S.X₃ ∧ T.X₂ = fdRepDualObj S.X₂ ∧ T.X₃ = fdRepDualObj S.X₁ ∧
        T.ShortExact := by
  let F : FDRep k G ⥤ ModuleCat k :=
    Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  have hfg_ex : Function.Exact S.f.hom.hom.hom S.g.hom.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSF.exact
  let mkDual {A B : FDRep k G} (h : A ⟶ B) : fdRepDualObj B ⟶ fdRepDualObj A :=
    FDRep.forget₂HomLinearEquiv _ _ <| Rep.ofHom
      ({ toLinearMap := h.hom.hom.hom.dualMap
         isIntertwining' := fun x ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by
           simpa [_root_.Representation.dual_apply, Module.Dual.transpose_apply] using
             (congrArg φ (LinearMap.congr_fun (FDRep.hom_hom_hom_comm h x⁻¹) v)).symm } :
        (_root_.Representation.dual B.ρ).IntertwiningMap (_root_.Representation.dual A.ρ))
  let fDual := mkDual S.g
  let gDual := mkDual S.f
  have hzero : fDual ≫ gDual = 0 := by
    apply (FDRep.forget₂HomLinearEquiv _ _).symm.injective
    refine Rep.hom_ext (_root_.Representation.IntertwiningMap.ext
      (LinearMap.ext fun (φ : Module.Dual k S.X₃) ↦ LinearMap.ext fun (v : S.X₁) ↦ ?_))
    change φ (S.g.hom.hom.hom (S.f.hom.hom.hom v)) = 0
    rw [hfg_ex.apply_apply_eq_zero v, map_zero]
  exact ⟨ShortComplex.mk fDual gDual hzero, rfl, rfl, rfl,
    ShortExact.reflects_shortExact_of_faithful F
      (ModuleCat.shortComplex_shortExact _ hfg_ex.dualMap
        (LinearMap.dualMap_injective_of_surjective hSF.moduleCat_surjective_g)
        (LinearMap.dualMap_surjective_of_injective hSF.moduleCat_injective_f))⟩

variable (k G) in
private noncomputable def groupAlgebraDualAddHom :
    ExactK0.{u} (finiteModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteModulesExactStructure k[G]) :=
  liftFDRepK0 (fun V ↦ fdRepK0RingEquiv k G (ExactK0.of.{u} (fdRepDualObj V)))
    fun {S} hS ↦ by
      obtain ⟨T, hX₁, hX₂, hX₃, hT⟩ := shortExact_fdRepDual hS
      have heq := congrArg (fdRepK0RingEquiv k G)
        (ExactK0.of_conflation.{u} ((ExactStructure.abelian_conflation T).mpr hT))
      rwa [map_add, hX₁, hX₂, hX₃, add_comm] at heq

private theorem groupAlgebraDualAddHom_fdRepK0RingEquiv_of (V : FDRep k G) :
    groupAlgebraDualAddHom k G (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) =
      fdRepK0RingEquiv k G (ExactK0.of.{u} (fdRepDualObj V)) := by
  rw [fdRepK0RingEquiv_of]; exact liftFDRepK0_of _ _ V

private theorem groupAlgebraDualAddHom_involutive :
    Function.Involutive (groupAlgebraDualAddHom k G) := fun x ↦
  DFunLike.congr_fun (hom_ext_fdRep_of
    (f := (groupAlgebraDualAddHom k G).comp (groupAlgebraDualAddHom k G))
    (g := AddMonoidHom.id _) fun V ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
        groupAlgebraDualAddHom_fdRepK0RingEquiv_of]
      let e := (reprEvalEquiv V.ρ).symm
      exact congrArg (fdRepK0RingEquiv k G) (ExactK0.of_congr.{u}
        (e.toLinearEquiv.toFDRepIso fun g x ↦
          _root_.Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x))) x

omit [Finite G] in
private noncomputable def dualDistribReprEquiv (V W : FDRep k G) :
    _root_.Representation.Equiv (fdRepDualObj V ⊗ fdRepDualObj W : FDRep k G).ρ
      (_root_.Representation.dual (V ⊗ W : FDRep k G).ρ) :=
  let ρV : _root_.Representation k G V := V.ρ
  let ρW : _root_.Representation k G W := W.ρ
  (_root_.Representation.TensorProduct.comm ρV.dual ρW.dual).trans
    ((_root_.Representation.dualTprodEquivDualDualTprod ρV.dual ρW).trans
      (_root_.Representation.Equiv.tprod (reprEvalEquiv ρV).symm (.refl ρW)).dual)

private theorem groupAlgebraDualAddHom_mul
    (x y : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    groupAlgebraDualAddHom k G (x * y) =
      groupAlgebraDualAddHom k G x * groupAlgebraDualAddHom k G y := by
  refine (AddMonoidHom.map_mul_iff (groupAlgebraDualAddHom k G)).2
    (fdRepK0RingEquiv_hom_ext₂ fun V W ↦ ?_) x y
  simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, AddMonoidHom.mul_apply, ← map_mul, ExactK0.of_mul_of,
    groupAlgebraDualAddHom_fdRepK0RingEquiv_of]
  let e := (dualDistribReprEquiv V W).symm
  exact congrArg (fdRepK0RingEquiv k G) (ExactK0.of_congr.{u}
    (e.toLinearEquiv.toFDRepIso fun g x ↦
      _root_.Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x))

variable (k G) in
/-- **Contragredient duality on `G₀(k[G])`**, bundled as an involutive ring automorphism sending
`[V]` to `[V^*]`. -/
noncomputable def groupAlgebraDualK0 :
    ExactK0.{u} (finiteModulesExactStructure k[G]) ≃+*
      ExactK0.{u} (finiteModulesExactStructure k[G]) where
  __ := AddEquiv.ofBijective (groupAlgebraDualAddHom k G)
    groupAlgebraDualAddHom_involutive.bijective
  map_mul' := groupAlgebraDualAddHom_mul

/-- Contragredient duality on `G₀(k[G])` sends `fdRepK0RingEquiv k G [V]` to the class of `V^*`. -/
theorem groupAlgebraDualK0_fdRepK0RingEquiv_of (V : FDRep k G) :
    groupAlgebraDualK0 k G (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) =
      fdRepK0RingEquiv k G (ExactK0.of.{u} (FDRep.of (_root_.Representation.dual V.ρ))) :=
  groupAlgebraDualAddHom_fdRepK0RingEquiv_of V

/-- Evaluation of `groupAlgebraDualK0` on the group-algebra module class of a representation. -/
@[simp, grind =]
theorem groupAlgebraDualK0_of_asModule (V : FDRep k G)
    [Module.Finite k[G] (_root_.Representation.asModule V.ρ)]
    [Module.Finite k[G] (_root_.Representation.asModule (_root_.Representation.dual V.ρ))] :
    groupAlgebraDualK0 k G (ExactK0.of.{u} (FGModuleCat.of k[G]
        (_root_.Representation.asModule V.ρ))) =
      ExactK0.of.{u} (FGModuleCat.of k[G]
        (_root_.Representation.asModule (_root_.Representation.dual V.ρ))) := by
  rw [← fdRepK0RingEquiv_of, groupAlgebraDualK0_fdRepK0RingEquiv_of, fdRepK0RingEquiv_of]; rfl

/-- Contragredient duality on `G₀(k[G])` is an involution. -/
theorem groupAlgebraDualK0_involutive : Function.Involutive (groupAlgebraDualK0 k G) :=
  groupAlgebraDualAddHom_involutive

/-- Double contragredient duality on `G₀(k[G])` is the identity. -/
@[simp, grind =]
theorem groupAlgebraDualK0_apply_apply (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    groupAlgebraDualK0 k G (groupAlgebraDualK0 k G x) = x :=
  groupAlgebraDualK0_involutive x

/-- `TauCeti.groupAlgebraDualK0` is self-inverse as a ring equivalence. -/
@[simp, grind =]
theorem groupAlgebraDualK0_symm : (groupAlgebraDualK0 k G).symm = groupAlgebraDualK0 k G :=
  RingEquiv.ext fun x ↦ (groupAlgebraDualK0 k G).injective
    (by rw [RingEquiv.apply_symm_apply, groupAlgebraDualK0_apply_apply])

/-- **Contragredient duality preserves virtual dimension on `G₀(k[G])`.** -/
@[simp, grind =]
theorem finrankK0_groupAlgebraDualK0 (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    finrankK0 k k[G] (groupAlgebraDualK0 k G x) = finrankK0 k k[G] x := by
  refine DFunLike.congr_fun (hom_ext_fdRep_of
    (f := (finrankK0 k k[G]).comp (groupAlgebraDualK0 k G).toAddMonoidHom)
    (g := finrankK0 k k[G]) fun V ↦ ?_) x
  change finrankK0 k k[G] (groupAlgebraDualK0 k G _) = finrankK0 k k[G] _
  rw [groupAlgebraDualK0_fdRepK0RingEquiv_of, finrankK0_fdRepK0RingEquiv_of,
    finrankK0_fdRepK0RingEquiv_of]
  exact congrArg Nat.cast (Subspace.dual_finrank_eq (K := k) (V := V))

/-- **Restriction commutes with contragredient duality on `G₀`.** -/
@[simp, grind =]
theorem resK0_groupAlgebraDualK0 (H : Subgroup G)
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    resK0 k H.subtype (groupAlgebraDualK0 k G x) =
      groupAlgebraDualK0 k H (resK0 k H.subtype x) := by
  refine DFunLike.congr_fun (hom_ext_fdRep_of
    (f := (resK0 k H.subtype).comp (groupAlgebraDualK0 k G).toAddMonoidHom)
    (g := (groupAlgebraDualK0 k H).toAddMonoidHom.comp (resK0 k H.subtype)) fun V ↦ ?_) x
  change resK0 k H.subtype (groupAlgebraDualK0 k G _) =
    groupAlgebraDualK0 k H (resK0 k H.subtype _)
  rw [groupAlgebraDualK0_fdRepK0RingEquiv_of, resK0_fdRepK0RingEquiv_of,
    resK0_fdRepK0RingEquiv_of, groupAlgebraDualK0_fdRepK0RingEquiv_of]
  let Vres : FDRep k H := (Action.res (FGModuleCat k) H.subtype).obj V
  let W1 : FDRep k H :=
    (Action.res (FGModuleCat k) H.subtype).obj (FDRep.of (_root_.Representation.dual V.ρ))
  let W2 : FDRep k H := FDRep.of (_root_.Representation.dual Vres.ρ)
  let eDual : _root_.Representation.Equiv W1.ρ W2.ρ :=
    .mk (LinearEquiv.refl k (Module.Dual k V)) fun _ ↦
      LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  exact congrArg (fdRepK0RingEquiv k H) (ExactK0.of_congr.{u}
    (eDual.toLinearEquiv.toFDRepIso fun g x ↦
      _root_.Representation.IntertwiningMap.isIntertwining _ _ eDual.toIntertwiningMap g x))

end Duality

end TauCeti
