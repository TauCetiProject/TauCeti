/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Morphisms out of a tensor product of finitely generated representations

A morphism out of `X ⊗ Y` in `FDRep k G` is determined by its values on the pure tensors `x ⊗ y`,
for a commutative ring `k` and a monoid `G`. This is `TensorProduct.ext'` for `FDRep`.

## Main results

* `FDRep.tensor_hom_ext`: the extensionality principle.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace FDRep

universe u v

/-- Morphisms out of a tensor product in `FDRep k G` agree if they agree on pure tensors. -/
theorem tensor_hom_ext {k : Type u} {G : Type v} [CommRing k] [Monoid G] {X Y Z : FDRep k G}
    {f f' : X ⊗ Y ⟶ Z}
    (h : ∀ (x : X) (y : Y), f.hom.hom.hom (x ⊗ₜ[k] y) = f'.hom.hom.hom (x ⊗ₜ[k] y)) : f = f' := by
  -- The carrier of `X ⊗ Y` is the tensor product of the carriers by definition, see
  -- `FDRep.tprodEquiv`, so the underlying maps can be compared as linear maps on `X ⊗[k] Y`.
  have H : (f.hom.hom.hom : X ⊗[k] Y →ₗ[k] Z) = f'.hom.hom.hom := TensorProduct.ext' h
  exact Action.hom_ext _ _ (FGModuleCat.hom_ext H)

end FDRep
