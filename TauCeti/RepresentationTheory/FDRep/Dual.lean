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
of `FDRep k G`: the transpose morphism `TauCeti.fdRepDualMap`, exactness of dualisation on
short complexes, and the tensor-distribution equivalence.

The declarations in this file are ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/FrobeniusReciprocity.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license.

## Main declarations

* `TauCeti.fdRepDualMap`: the transpose of a morphism of finite-dimensional representations,
  as a morphism of the dual representations in the reverse direction.
* `TauCeti.shortExact_fdRepDual`: dualising a short exact sequence of finite-dimensional
  representations gives a short exact sequence, in reverse order: the explicit complex
  `ShortComplex.mk (fdRepDualMap S.g) (fdRepDualMap S.f) _` is short exact.
* `TauCeti.dualDistribReprEquiv`: the dual of a tensor product is the tensor product of the
  duals.
* `TauCeti.dualDistribReprEquiv_apply_tmul`: the tensor-distribution equivalence evaluates
  on pure tensors by `(φ ⊗ₜ ψ) (v ⊗ₜ w) = φ v * ψ w`.
* `TauCeti.fdRepDualMap_id`, `TauCeti.fdRepDualMap_comp` and `TauCeti.fdRepDualMap_zero`:
  dualisation is functorial on morphisms of finite-dimensional representations.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

section Dual

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- The transpose of a morphism of finite-dimensional representations, as a morphism of the
dual representations in the reverse direction. This is `Rep.dualMap` transported along the
forgetful Hom equivalence. -/
noncomputable def fdRepDualMap {A B : FDRep k G} (h : A ⟶ B) :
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
@[simp]
theorem fdRepDualMap_apply {A B : FDRep k G} (h : A ⟶ B)
    (φ : Module.Dual k B) (v : A) :
    (fdRepDualMap h).hom.hom.hom φ v = φ (h.hom.hom.hom v) := by
  -- The `forget₂` instances in TauCeti's `forget₂HomLinearEquiv` lemma family and in
  -- Mathlib's differ, so these rewrites need `erw` (default transparency) rather than
  -- `simp`/`rw`; the same mismatch is why the proofs below use `erw` at the dual-map
  -- evaluation sites.
  erw [fdRepDualMap, equivDualMapHomHom, ModuleCat.hom_ofHom, Rep.dualMap_hom_apply,
    FDRep.forget₂HomLinearEquiv_symm_apply, forget₂RepMapHom_apply]
  rfl

omit [Finite G] in
/-- Dualising the identity morphism gives the identity: `TauCeti.fdRepDualMap` preserves
identities. -/
@[simp]
theorem fdRepDualMap_id {A : FDRep k G} :
    fdRepDualMap (𝟙 A) = 𝟙 (FDRep.of (_root_.Representation.dual A.ρ)) := by
  ext φ v
  erw [fdRepDualMap_apply]
  simp

omit [Finite G] in
/-- Dualising a composite reverses its order: `TauCeti.fdRepDualMap` is contravariantly
functorial. -/
@[simp]
theorem fdRepDualMap_comp {A B C : FDRep k G} (f : A ⟶ B) (g : B ⟶ C) :
    fdRepDualMap (f ≫ g) = fdRepDualMap g ≫ fdRepDualMap f := by
  ext φ v
  erw [fdRepDualMap_apply, FDRep.comp_hom_hom_hom_apply, fdRepDualMap_apply,
    fdRepDualMap_apply]

omit [Finite G] in
/-- Dualising the zero morphism gives the zero morphism. -/
@[simp]
theorem fdRepDualMap_zero {A B : FDRep k G} :
    fdRepDualMap (0 : A ⟶ B) = 0 := by
  ext φ v
  erw [fdRepDualMap_apply]
  simp

omit [Finite G] in
/-- The composite of two transposed morphisms is zero whenever the composite of the
original morphisms is: transposing a composite `f ≫ g = 0` gives
`fdRepDualMap g ≫ fdRepDualMap f = 0`. This is the zero-composition witness of the
explicit dual complex in `TauCeti.shortExact_fdRepDual`. -/
theorem fdRepDualMap_comp_fdRepDualMap {A B C : FDRep k G} {f : A ⟶ B} {g : B ⟶ C}
    (w : f ≫ g = 0) :
    fdRepDualMap g ≫ fdRepDualMap f = 0 := by
  rw [← fdRepDualMap_comp, w, fdRepDualMap_zero]

omit [Finite G] in
/-- Dualising a short exact sequence of finite-dimensional representations gives a short
exact sequence, in reverse order: if `0 → X₁ → X₂ → X₃ → 0` is short exact, so is the
explicit complex `ShortComplex.mk (fdRepDualMap S.g) (fdRepDualMap S.f) _`, that is
`0 → X₃^* → X₂^* → X₁^* → 0`, whose maps are the transposes `TauCeti.fdRepDualMap`. -/
theorem shortExact_fdRepDual {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    (ShortComplex.mk (fdRepDualMap S.g) (fdRepDualMap S.f)
      (fdRepDualMap_comp_fdRepDualMap S.zero)).ShortExact := by
  let F : FDRep k G ⥤ ModuleCat k :=
    Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  have hfg_ex : Function.Exact S.f.hom.hom.hom S.g.hom.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSF.exact
  have hFmap {A B : FDRep k G} (h : A ⟶ B) : (F.map h).hom = h.hom.hom.hom := rfl
  -- `F` sends a transposed morphism to the algebraic dual map; this one fact computes
  -- both maps of the dualised complex (see `hFf` and `hFg` below).
  have hFmapDual : ∀ {A B : FDRep k G} (h : A ⟶ B),
      F.map (fdRepDualMap h) = ModuleCat.ofHom h.hom.hom.hom.dualMap := by
    intro A B h
    ext φ
    refine LinearMap.ext fun v ↦ ?_
    erw [hFmap, fdRepDualMap_apply, ModuleCat.ofHom_apply, LinearMap.dualMap_apply]
  have hFf : ((ShortComplex.mk (fdRepDualMap S.g) (fdRepDualMap S.f)
      (fdRepDualMap_comp_fdRepDualMap S.zero)).map F).f =
      ModuleCat.ofHom S.g.hom.hom.hom.dualMap := by
    rw [ShortComplex.map_f]; exact hFmapDual _
  have hFg : ((ShortComplex.mk (fdRepDualMap S.g) (fdRepDualMap S.f)
      (fdRepDualMap_comp_fdRepDualMap S.zero)).map F).g =
      ModuleCat.ofHom S.f.hom.hom.hom.dualMap := by
    rw [ShortComplex.map_g]; exact hFmapDual _
  refine ShortExact.reflects_shortExact_of_faithful F
    (ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_)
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

omit [Finite G] in
/-- The tensor-distribution equivalence `TauCeti.dualDistribReprEquiv` evaluates on pure
tensors by `(φ ⊗ₜ ψ) (v ⊗ₜ w) = φ v * ψ w`. -/
@[simp]
-- The coercions in the statement are spelled out with the carriers taken at the
-- tensor of the underlying module objects, the `simp` normal form for
-- `Action.tensorObj_V`: `simp` rewrites the plain application to this form.
theorem dualDistribReprEquiv_apply_tmul (V W : FDRep k G)
    (φ : Module.Dual k V) (ψ : Module.Dual k W) (v : V) (w : W) :
    DFunLike.coe (F := Module.Dual k ↑(V.V ⊗ W.V)) (α := ↑(V.V ⊗ W.V))
      (@DFunLike.coe
        (_root_.Representation.Equiv
          ((FDRep.of (_root_.Representation.dual V.ρ) ⊗
            FDRep.of (_root_.Representation.dual W.ρ) : FDRep k G).ρ)
          (_root_.Representation.dual (V ⊗ W : FDRep k G).ρ))
        (↑((FDRep.of (_root_.Representation.dual V.ρ)).V ⊗
          (FDRep.of (_root_.Representation.dual W.ρ)).V))
        (fun _ => Module.Dual k ↑(V.V ⊗ W.V)) _
        (dualDistribReprEquiv V W) (φ ⊗ₜ ψ))
      ((v ⊗ₜ[k] w : ↑V.V ⊗[k] ↑W.V)) = φ v * ψ w := by
  -- The `change` is necessary: the statement spells the application through the
  -- `DFunLike` coercion at the tensor carrier (the `simp` normal form above), while
  -- the computation below runs on the definition of `dualDistribReprEquiv` as the
  -- composite of the tensor-commutativity, dual-tensor and double-dual equivalences.
  -- The `change` unfolds that definition definitionally so the evaluation lemmas
  -- for the composite apply; no `rw`/`simp` lemma states this unfolding.
  change ((_root_.Representation.TensorProduct.comm (_root_.Representation.dual V.ρ)
      (_root_.Representation.dual W.ρ)).trans
    ((_root_.Representation.dualTprodEquivDualDualTprod (_root_.Representation.dual V.ρ)
        W.ρ).trans
      (_root_.Representation.Equiv.tprod
        (_root_.Representation.equivOfIso (Rep.doubleDualIso (Rep.of V.ρ))).symm
        (.refl W.ρ)).dual)) (φ ⊗ₜ ψ) (v ⊗ₜ w) = φ v * ψ w
  rw [Representation.Equiv.trans_apply, Representation.TensorProduct.comm_apply,
    Representation.Equiv.trans_apply]
  rw [Representation.Equiv.dual_apply_apply]
  have h2 : (_root_.Representation.Equiv.tprod
        (_root_.Representation.equivOfIso (Rep.doubleDualIso (Rep.of V.ρ))).symm
        (.refl W.ρ)) ((Module.evalEquiv k V v) ⊗ₜ w) = v ⊗ₜ w := by
    rw [Representation.Equiv.tprod_tmul]
    have hA : (_root_.Representation.equivOfIso (Rep.doubleDualIso (Rep.of V.ρ))) v =
        Module.evalEquiv k V v := by
      ext φ
      exact Rep.doubleDualIso_hom_apply _ _ _
    have hA' : (_root_.Representation.equivOfIso
        (Rep.doubleDualIso (Rep.of V.ρ))).symm (Module.evalEquiv k V v) = v := by
      rw [← hA]; exact Representation.Equiv.symm_apply_apply _ _
    rw [hA', Representation.Equiv.refl_apply]
  have hE : (_root_.Representation.Equiv.tprod
        (_root_.Representation.equivOfIso (Rep.doubleDualIso (Rep.of V.ρ))).symm
        (.refl W.ρ)).symm (v ⊗ₜ w) = (Module.evalEquiv k V v) ⊗ₜ w := by
    rw [← h2]; exact Representation.Equiv.symm_apply_apply _ _
  rw [hE, _root_.Representation.dualTprodEquivDualDualTprod_tmul_apply,
    Module.evalEquiv_apply, Module.Dual.eval_apply]

end Dual

end TauCeti
