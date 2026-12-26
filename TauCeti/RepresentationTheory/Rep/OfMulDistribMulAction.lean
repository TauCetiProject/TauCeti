/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res

/-!
# Morphisms between representations of multiplicative actions

Mathlib's `Rep.ofMulDistribMulAction G M` is the `ℤ`-linear representation of `G` on `Additive M`
for a commutative group `M` on which `G` acts by automorphisms. This file provides morphisms
between such representations.

Let `f : G' →* G` be a homomorphism of monoids and let `M` be a commutative group carrying
multiplicative distributive actions of `G` and `G'` with `g' • m = f g' • m`. Then the restriction
along `f` of the `G`-representation `Rep.ofMulDistribMulAction G M` and the
`G'`-representation `Rep.ofMulDistribMulAction G' M` have the same underlying module and action,
and the identity of `M` is a morphism between them.

The construction is also functorial in `M`: an equivariant homomorphism `f : M →*[G] N` is a
morphism `Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N`, acting by `f` on the
elements of `M` read additively. Underlying it is an intertwining map of the representations
`Representation.ofMulDistribMulAction`, which exists for any monoid `G` and in any universe.

## Main definitions

* `TauCeti.Rep.resOfMulDistribMulActionHom f hf`: the identity of `M` as a morphism
  `Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' M` of
  `G'`-representations.
* `MulDistribMulActionHom.toIntertwiningMap f`: the intertwining map of representations given by
  an equivariant homomorphism `f : M →*[G] N`, for a monoid `G` and in any universe.
* `MulDistribMulActionHom.toRepHom f`: the same map, as a morphism in the category of
  representations.

## Main results

* `MulDistribMulActionHom.toRepHom_id`, `MulDistribMulActionHom.toRepHom_comp`: the construction
  preserves identities and composition.
-/

public section

open CategoryTheory

namespace TauCeti.Rep

variable {G G' M : Type*} [Monoid G] [Monoid G'] [CommGroup M] [MulDistribMulAction G M]
  [MulDistribMulAction G' M] (f : G' →* G) (hf : ∀ (g : G') (m : M), g • m = f g • m)

/-- The identity of `M`, as a morphism from the restriction along `f` of the `G`-module `M` to the
`G'`-module `M`. -/
noncomputable def resOfMulDistribMulActionHom :
    Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' M :=
  Rep.ofHom (σ := (Rep.ofMulDistribMulAction G' M).ρ)
    ⟨LinearMap.id, fun g ↦ LinearMap.ext fun x ↦ congrArg Additive.ofMul (hf g x.toMul).symm⟩

@[simp]
theorem resOfMulDistribMulActionHom_hom_apply (x : Additive M) :
    (resOfMulDistribMulActionHom f hf).hom x = x :=
  (rfl)

end TauCeti.Rep

namespace MulDistribMulActionHom

section IntertwiningMap

variable {G M N : Type*} [Monoid G] [CommGroup M] [CommGroup N] [MulDistribMulAction G M]
  [MulDistribMulAction G N] (f : M →*[G] N)

/-- An equivariant homomorphism `M →*[G] N` of `G`-modules, as an intertwining map between the
representations `Representation.ofMulDistribMulAction G M` and
`Representation.ofMulDistribMulAction G N`, acting by `f` on the elements of `M` read
additively. -/
def toIntertwiningMap :
    Representation.IntertwiningMap (Representation.ofMulDistribMulAction G M)
      (Representation.ofMulDistribMulAction G N) :=
  ⟨(f : M →* N).toAdditive.toIntLinearMap,
    fun g ↦ LinearMap.ext fun x ↦ congrArg Additive.ofMul (map_smul f g x.toMul)⟩

/-- `f.toIntertwiningMap` acts by `f` on the elements of `M` read additively. -/
@[simp]
theorem toIntertwiningMap_apply (x : Additive M) :
    f.toIntertwiningMap x = Additive.ofMul (f x.toMul) :=
  (rfl)

/-- The linear map underlying `f.toIntertwiningMap` is `f`, read additively, as a `ℤ`-linear
map. -/
@[simp]
theorem toLinearMap_toIntertwiningMap :
    f.toIntertwiningMap.toLinearMap = (f : M →* N).toAdditive.toIntLinearMap :=
  (rfl)

end IntertwiningMap

variable {G M N : Type} [Group G] [CommGroup M] [CommGroup N] [MulDistribMulAction G M]
  [MulDistribMulAction G N] (f : M →*[G] N)

/-- An equivariant homomorphism `M →*[G] N` of `G`-modules, as a morphism of the representations
`Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N`. -/
noncomputable def toRepHom : Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N :=
  Rep.ofHom (σ := (Rep.ofMulDistribMulAction G N).ρ) f.toIntertwiningMap

@[simp]
theorem toRepHom_hom_apply (x : Additive M) :
    (toRepHom f).hom x = Additive.ofMul (f x.toMul) :=
  (rfl)

@[simp]
theorem toRepHom_id : (MulDistribMulActionHom.id G : M →*[G] M).toRepHom = 𝟙 _ :=
  Rep.hom_ext rfl

@[simp]
theorem toRepHom_comp {P : Type} [CommGroup P] [MulDistribMulAction G P] (g : N →*[G] P) :
    (g.comp f).toRepHom = f.toRepHom ≫ g.toRepHom :=
  Rep.hom_ext rfl

end MulDistribMulActionHom
