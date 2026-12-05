/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Equivariant homomorphisms as morphisms of representations

Mathlib's `Rep.ofMulDistribMulAction G M` is the `ℤ`-linear representation of `G` on `Additive M`
for a commutative group `M` on which `G` acts by automorphisms. This file makes the construction
functorial in `M`: an equivariant homomorphism `f : M →*[G] N` is a morphism
`Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N`, acting by `f` on the elements
of `M` read additively.

## Main definitions

* `MulDistribMulActionHom.toRepHom f`: the morphism of representations given by an equivariant
  homomorphism `f : M →*[G] N`.

## Main results

* `MulDistribMulActionHom.toRepHom_id`, `MulDistribMulActionHom.toRepHom_comp`: the construction
  preserves identities and composition.
-/

public section

open CategoryTheory

namespace MulDistribMulActionHom

variable {G M N : Type} [Group G] [CommGroup M] [CommGroup N] [MulDistribMulAction G M]
  [MulDistribMulAction G N] (f : M →*[G] N)

/-- An equivariant homomorphism `M →*[G] N` of `G`-modules, as a morphism of the representations
`Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N`. -/
noncomputable def toRepHom : Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N :=
  Rep.ofHom (σ := (Rep.ofMulDistribMulAction G N).ρ)
    ⟨(f : M →* N).toAdditive.toIntLinearMap,
      fun g ↦ LinearMap.ext fun x ↦ congrArg Additive.ofMul (map_smul f g x.toMul)⟩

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
