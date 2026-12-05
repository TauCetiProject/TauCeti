/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res

/-!
# Restricting the representation of a multiplicative action

Let `f : G' →* G` be a homomorphism of monoids and let `M` be a commutative group carrying
multiplicative distributive actions of `G` and `G'` with `g' • m = f g' • m`. Then the restriction
along `f` of Mathlib's `G`-representation `Rep.ofMulDistribMulAction G M` and the
`G'`-representation `Rep.ofMulDistribMulAction G' M` have the same underlying module and action,
and the identity of `M` is a morphism between them.

## Main definitions

* `TauCeti.Rep.resOfMulDistribMulActionHom f hf`: the identity of `M` as a morphism
  `Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' M` of
  `G'`-representations.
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
