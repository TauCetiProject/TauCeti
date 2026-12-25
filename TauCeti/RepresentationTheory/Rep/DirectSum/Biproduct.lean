/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Intertwining.DirectSum

/-!
# Biproducts and direct sums of representations

The inclusions into the concrete direct sum identify it with the categorical biproduct
whenever the latter exists. This lets decompositions given on underlying modules be used
with the universal property of a biproduct in `Rep`. Finite biproducts exist in `Rep k G`, since
it is preadditive and has finite products (`Rep.hasFiniteBiproducts`).
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

namespace Rep

universe u

/-- Representations over a ring have finite biproducts. -/
instance hasFiniteBiproducts {k G : Type*} [Ring k] [Monoid G] :
    HasFiniteBiproducts (Rep.{u} k G) :=
  .of_hasFiniteProducts

/-- The canonical morphism from a biproduct of representations to their direct sum is an
isomorphism. Its component on each summand is the inclusion of that summand. -/
theorem isIso_biproductDesc_lof {k G : Type*} [Semiring k] [Monoid G]
    {ι : Type u} [DecidableEq ι] (B : ι → Rep.{u} k G) [HasBiproduct B] :
    IsIso (biproduct.desc (f := B) fun i ↦
      ofHom (IntertwiningMap.lof (fun j ↦ (B j).ρ) i)) := by
  let l (i : ι) := IntertwiningMap.lof (fun j ↦ (B j).ρ) i
  let p := IntertwiningMap.directSumToModule fun i ↦ (biproduct.ι B i).hom
  have hp (i : ι) : ofHom (l i) ≫ ofHom p = biproduct.ι B i := by
    apply hom_ext
    rw [hom_comp, hom_ofHom, hom_ofHom]
    exact IntertwiningMap.directSumToModule_comp_lof _ _
  refine ⟨⟨ofHom p, biproduct.hom_ext' _ _ fun i ↦ ?_, ?_⟩⟩
  · rw [biproduct.ι_desc_assoc, Category.comp_id]
    exact hp i
  · apply hom_ext
    refine IntertwiningMap.directSum_ext fun i ↦ ?_
    let d := biproduct.desc (f := B) fun j ↦ ofHom (l j)
    have h : ofHom (l i) ≫ ofHom p ≫ d = ofHom (l i) ≫ 𝟙 _ := by
      rw [← Category.assoc, hp, Category.comp_id]
      exact biproduct.ι_desc _ _
    simpa only [hom_comp, hom_ofHom] using congrArg Hom.hom h

end Rep
