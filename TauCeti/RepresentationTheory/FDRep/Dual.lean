/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Rep.Dual

import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.LinearAlgebra.Exact
import TauCeti.RepresentationTheory.Dual

/-!
# Duals of finite-dimensional representations

For a field `k` and a group `G`, the contragredient (dual) representation `V ↦ V^*` on
finite-dimensional representations is exact: over a field, transposing a short exact sequence
of vector spaces gives a short exact sequence. It also distributes over tensor products,
`(V ⊗ W)^* ≅ V^* ⊗ W^*`. This file records that representation-level duality API for objects
of `FDRep k G`: the dual object, exactness of dualisation on short complexes, and the
tensor-distribution equivalence.

The declarations in this file are ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/FrobeniusReciprocity.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license.

## Main declarations

* `TauCeti.fdRepDualObj`: the dual representation `V^*` of `V : FDRep k G`, as an object of
  `FDRep k G`.
* `TauCeti.shortExact_fdRepDual`: dualising a short exact sequence of finite-dimensional
  representations gives a short exact sequence, in reverse order.
* `TauCeti.dualDistribReprEquiv`: the dual of a tensor product is the tensor product of the
  duals.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

section Dual

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- The dual (contragredient) representation of a finite-dimensional representation, as an
object of `FDRep k G`. -/
@[expose]
noncomputable def fdRepDualObj (V : FDRep k G) : FDRep k G :=
  FDRep.of (_root_.Representation.dual V.ρ)

/-- The transpose of a morphism of finite-dimensional representations, as a morphism of the
dual representations in the reverse direction. This is `Rep.dualMap` transported along the
forgetful Hom equivalence. -/
private noncomputable def fdRepDualMap {A B : FDRep k G} (h : A ⟶ B) :
    FDRep.of (_root_.Representation.dual B.ρ) ⟶
      FDRep.of (_root_.Representation.dual A.ρ) :=
  FDRep.forget₂HomLinearEquiv _ _
    (Rep.dualMap ((FDRep.forget₂HomLinearEquiv _ _).symm h))

omit [Finite G] in
private theorem forget₂RepMapHom_apply {X Y : FDRep k G} (h : X ⟶ Y) (v : X) :
    ((forget₂ (FDRep k G) (Rep k G)).map h).hom v = h.hom.hom.hom v :=
  rfl

omit [Finite G] in
private theorem equivDualMapHomHom {A B : FDRep k G}
    (y : ((forget₂ (FDRep k G) (Rep k G)).obj B).dual ⟶
      ((forget₂ (FDRep k G) (Rep k G)).obj A).dual) :
    (FDRep.forget₂HomLinearEquiv (FDRep.of (_root_.Representation.dual B.ρ))
      (FDRep.of (_root_.Representation.dual A.ρ)) y).hom.hom =
      ModuleCat.ofHom y.hom.toLinearMap :=
  rfl

omit [Finite G] in
/-- The transpose morphism `TauCeti.fdRepDualMap` evaluates as the algebraic transpose:
`fdRepDualMap h φ v = φ (h v)`. -/
private theorem fdRepDualMap_apply {A B : FDRep k G} (h : A ⟶ B)
    (φ : Module.Dual k B) (v : A) :
    (fdRepDualMap h).hom.hom.hom φ v = φ (h.hom.hom.hom v) := by
  erw [fdRepDualMap, equivDualMapHomHom, ModuleCat.hom_ofHom, Rep.dualMap_hom_apply,
    FDRep.forget₂HomLinearEquiv_symm_apply, forget₂RepMapHom_apply]
  rfl

omit [Finite G] in
private theorem hom_hom_hom_comp {A B C : FDRep k G} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.hom.hom = g.hom.hom.hom.comp f.hom.hom.hom :=
  rfl

omit [Finite G] in
/-- Dualising a short exact sequence of finite-dimensional representations gives a short
exact sequence, in reverse order: if `0 → X₁ → X₂ → X₃ → 0` is short exact, so is
`0 → X₃^* → X₂^* → X₁^* → 0`. -/
theorem shortExact_fdRepDual {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    ∃ T : ShortComplex (FDRep k G),
      T.X₁ = FDRep.of (_root_.Representation.dual S.X₃.ρ) ∧
      T.X₂ = FDRep.of (_root_.Representation.dual S.X₂.ρ) ∧
      T.X₃ = FDRep.of (_root_.Representation.dual S.X₁.ρ) ∧
        T.ShortExact := by
  let F : FDRep k G ⥤ ModuleCat k :=
    Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  have hfg_ex : Function.Exact S.f.hom.hom.hom S.g.hom.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSF.exact
  have hzero : fdRepDualMap S.g ≫ fdRepDualMap S.f = 0 := by
    ext φ v
    erw [hom_hom_hom_comp, LinearMap.comp_apply, fdRepDualMap_apply, fdRepDualMap_apply]
    rw [hfg_ex.apply_apply_eq_zero v, map_zero]
    rfl
  have hFmap {A B : FDRep k G} (h : A ⟶ B) : (F.map h).hom = h.hom.hom.hom := rfl
  have hFf : ((ShortComplex.mk (fdRepDualMap S.g) (fdRepDualMap S.f) hzero).map F).f =
      ModuleCat.ofHom S.g.hom.hom.hom.dualMap := by
    ext φ
    refine LinearMap.ext fun v ↦ ?_
    erw [ShortComplex.map_f, hFmap, fdRepDualMap_apply, ModuleCat.ofHom_apply,
      LinearMap.dualMap_apply]
  have hFg : ((ShortComplex.mk (fdRepDualMap S.g) (fdRepDualMap S.f) hzero).map F).g =
      ModuleCat.ofHom S.f.hom.hom.hom.dualMap := by
    ext φ
    refine LinearMap.ext fun v ↦ ?_
    erw [ShortComplex.map_g, hFmap, fdRepDualMap_apply, ModuleCat.ofHom_apply,
      LinearMap.dualMap_apply]
  refine ⟨ShortComplex.mk (fdRepDualMap S.g) (fdRepDualMap S.f) hzero, rfl, rfl, rfl,
    ShortExact.reflects_shortExact_of_faithful F
      (ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_)⟩
  · rw [hFf, hFg]
    exact hfg_ex.dualMap
  · rw [hFf]
    exact LinearMap.dualMap_injective_of_surjective hSF.moduleCat_surjective_g
  · rw [hFg]
    exact LinearMap.dualMap_surjective_of_injective hSF.moduleCat_injective_f

omit [Finite G] in
/-- The dual of a tensor product of finite-dimensional representations is the tensor product
of the duals, as representations. -/
noncomputable def dualDistribReprEquiv (V W : FDRep k G) :
    _root_.Representation.Equiv
      ((FDRep.of (_root_.Representation.dual V.ρ) ⊗
        FDRep.of (_root_.Representation.dual W.ρ) : FDRep k G).ρ)
      (_root_.Representation.dual (V ⊗ W : FDRep k G).ρ) :=
  let ρV : _root_.Representation k G V := V.ρ
  let ρW : _root_.Representation k G W := W.ρ
  (_root_.Representation.TensorProduct.comm ρV.dual ρW.dual).trans
    ((_root_.Representation.dualTprodEquivDualDualTprod ρV.dual ρW).trans
      (_root_.Representation.Equiv.tprod
        (_root_.Representation.equivOfIso (Rep.doubleDualIso (Rep.of ρV))).symm
        (.refl ρW)).dual)

end Dual

end TauCeti
