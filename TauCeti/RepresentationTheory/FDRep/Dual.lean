/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Rep.Dual

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.LinearAlgebra.Exact

/-!
# Duals of finite-dimensional representations

For a commutative ring `k` and a group `G`, the contragredient (dual) representation
`V ↦ V^*` on finite-dimensional representations has a transpose morphism `FDRep.dualMap`
whenever the duals of the objects involved are module-finite over `k`. Over a field,
dualisation is moreover exact: transposing a short exact sequence of vector spaces gives a
short exact sequence. This file records that representation-level duality API for objects of
`FDRep k G`: the transpose morphism `FDRep.dualMap` and exactness of dualisation on short
complexes. (The tensor-distribution equivalence `(V ⊗ W)^* ≅ V^* ⊗ W^*` lives at the
representation level, as `Representation.tprodDual`.)

The declarations in this file are ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/FrobeniusReciprocity.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license.

## Main declarations

* `FDRep.dualMap`: the transpose of a morphism of finite-dimensional representations,
  as a morphism of the dual representations in the reverse direction.
* `FDRep.shortExact_dualMap`: dualising a short exact sequence of finite-dimensional
  representations gives a short exact sequence, in reverse order: the explicit complex
  `ShortComplex.mk (dualMap S.g) (dualMap S.f) _` is short exact.
* `FDRep.dualMap_id`, `FDRep.dualMap_comp` and `FDRep.dualMap_zero`:
  dualisation is functorial on morphisms of finite-dimensional representations.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u v

section Dual

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

private theorem equivDualMapHomHom {A B : FDRep k G}
    [Module.Finite k (Module.Dual k A)] [Module.Finite k (Module.Dual k B)]
    (y : ((forget₂ (FDRep k G) (Rep k G)).obj B).dual ⟶
      ((forget₂ (FDRep k G) (Rep k G)).obj A).dual) :
    (FDRep.forget₂HomLinearEquiv (FDRep.of (_root_.Representation.dual B.ρ))
      (FDRep.of (_root_.Representation.dual A.ρ)) y).hom.hom =
      ModuleCat.ofHom y.hom.toLinearMap :=
  rfl

end Dual

end TauCeti

namespace FDRep

universe u v

section Dual

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- The transpose of a morphism of finite-dimensional representations, as a morphism of the
dual representations in the reverse direction. This is `Rep.dualMap` transported along the
forgetful Hom equivalence. The duals of the two objects are required to be module-finite, so
that they are again objects of `FDRep k G`; over a field this is automatic. -/
noncomputable def dualMap {A B : FDRep k G}
    [Module.Finite k (Module.Dual k A)] [Module.Finite k (Module.Dual k B)] (h : A ⟶ B) :
    FDRep.of (_root_.Representation.dual B.ρ) ⟶
      FDRep.of (_root_.Representation.dual A.ρ) :=
  FDRep.forget₂HomLinearEquiv _ _
    (Rep.dualMap ((FDRep.forget₂HomLinearEquiv _ _).symm h))

/-- The transpose morphism `FDRep.dualMap` evaluates as the algebraic transpose:
`dualMap h φ v = φ (h v)`. -/
@[simp]
theorem dualMap_apply {A B : FDRep k G}
    [Module.Finite k (Module.Dual k A)] [Module.Finite k (Module.Dual k B)] (h : A ⟶ B)
    (φ : Module.Dual k B) (v : A) :
    (dualMap h).hom.hom.hom φ v = φ (h.hom.hom.hom v) := by
  -- The `forget₂` instances in TauCeti's `forget₂HomLinearEquiv` lemma family and in
  -- Mathlib's differ, so these rewrites need `erw` (default transparency) rather than
  -- `simp`/`rw`; the same mismatch is why the proofs below use `erw` at the dual-map
  -- evaluation sites.
  erw [dualMap, TauCeti.equivDualMapHomHom, ModuleCat.hom_ofHom, Rep.dualMap_hom_apply,
    FDRep.forget₂HomLinearEquiv_symm_apply, FDRep.forget₂_map_hom_apply]
  rfl

/-- Dualising the identity morphism gives the identity: `FDRep.dualMap` preserves
identities. -/
@[simp]
theorem dualMap_id {A : FDRep k G} [Module.Finite k (Module.Dual k A)] :
    dualMap (𝟙 A) = 𝟙 (FDRep.of (_root_.Representation.dual A.ρ)) := by
  ext φ v
  erw [dualMap_apply]
  simp

/-- Dualising a composite reverses its order: `FDRep.dualMap` is contravariantly
functorial. -/
@[simp]
theorem dualMap_comp {A B C : FDRep k G}
    [Module.Finite k (Module.Dual k A)] [Module.Finite k (Module.Dual k B)]
    [Module.Finite k (Module.Dual k C)] (f : A ⟶ B) (g : B ⟶ C) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  ext φ v
  erw [dualMap_apply, FDRep.comp_hom_hom_hom_apply, dualMap_apply,
    dualMap_apply]

/-- Dualising the zero morphism gives the zero morphism. -/
@[simp]
theorem dualMap_zero {A B : FDRep k G}
    [Module.Finite k (Module.Dual k A)] [Module.Finite k (Module.Dual k B)] :
    dualMap (0 : A ⟶ B) = 0 := by
  ext φ v
  erw [dualMap_apply]
  simp

/-- The composite of two transposed morphisms is zero whenever the composite of the
original morphisms is: transposing a composite `f ≫ g = 0` gives
`dualMap g ≫ dualMap f = 0`. This is the zero-composition witness of the
explicit dual complex in `FDRep.shortExact_dualMap`. -/
theorem dualMap_comp_dualMap {A B C : FDRep k G}
    [Module.Finite k (Module.Dual k A)] [Module.Finite k (Module.Dual k B)]
    [Module.Finite k (Module.Dual k C)] {f : A ⟶ B} {g : B ⟶ C}
    (w : f ≫ g = 0) :
    dualMap g ≫ dualMap f = 0 := by
  rw [← dualMap_comp, w, dualMap_zero]

end Dual

section ShortExactDual

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

omit [Finite G] in
/-- Dualising a short exact sequence of finite-dimensional representations gives a short
exact sequence, in reverse order: if `0 → X₁ → X₂ → X₃ → 0` is short exact, so is the
explicit complex `ShortComplex.mk (dualMap S.g) (dualMap S.f) _`, that is
`0 → X₃^* → X₂^* → X₁^* → 0`, whose maps are the transposes `FDRep.dualMap`. -/
theorem shortExact_dualMap {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    (ShortComplex.mk (dualMap S.g) (dualMap S.f)
      (dualMap_comp_dualMap S.zero)).ShortExact := by
  let F : FDRep k G ⥤ ModuleCat k :=
    Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  have hfg_ex : Function.Exact S.f.hom.hom.hom S.g.hom.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSF.exact
  have hFmap {A B : FDRep k G} (h : A ⟶ B) : (F.map h).hom = h.hom.hom.hom := rfl
  -- `F` sends a transposed morphism to the algebraic dual map; this one fact computes
  -- both maps of the dualised complex (see `hFf` and `hFg` below).
  have hFmapDual : ∀ {A B : FDRep k G} (h : A ⟶ B),
      F.map (dualMap h) = ModuleCat.ofHom h.hom.hom.hom.dualMap := by
    intro A B h
    ext φ
    refine LinearMap.ext fun v ↦ ?_
    erw [hFmap, dualMap_apply, ModuleCat.ofHom_apply, LinearMap.dualMap_apply]
  have hFf : ((ShortComplex.mk (dualMap S.g) (dualMap S.f)
      (dualMap_comp_dualMap S.zero)).map F).f =
      ModuleCat.ofHom S.g.hom.hom.hom.dualMap := by
    rw [ShortComplex.map_f]; exact hFmapDual _
  have hFg : ((ShortComplex.mk (dualMap S.g) (dualMap S.f)
      (dualMap_comp_dualMap S.zero)).map F).g =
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

end ShortExactDual

end FDRep
