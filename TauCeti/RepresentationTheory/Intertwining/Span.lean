/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Intertwining on a spanning family

A linear map between two representations intertwines them as soon as it is equivariant on a
family of vectors spanning the source (`TauCeti.isIntertwiningMap_of_span_eq_top`): both
`φ ∘ r g` and `σ g ∘ φ` are linear and agree on the family (`LinearMap.ext_on_range`).

## Main results

* `TauCeti.isIntertwiningMap_of_span_eq_top`: a linear map equivariant on a spanning family
  intertwines.
-/

public section

namespace TauCeti

/-- **Intertwining on a spanning family.** An `L`-linear map `φ` between representations `r` and
`σ` intertwines them if `φ (r g (v j)) = σ g (φ (v j))` on a family `v` spanning the source. -/
theorem isIntertwiningMap_of_span_eq_top {L Γ Q W J : Type*} [Semiring L] [Monoid Γ]
    [AddCommMonoid Q] [Module L Q] [AddCommMonoid W] [Module L W] {r : Representation L Γ Q}
    {σ : Representation L Γ W} {v : J → Q} (hv : Submodule.span L (Set.range v) = ⊤)
    {φ : Q →ₗ[L] W} (hφ : ∀ j g, φ (r g (v j)) = σ g (φ (v j))) : r.IsIntertwiningMap σ φ where
  isIntertwining g := LinearMap.congr_fun <|
    LinearMap.ext_on_range (f := φ ∘ₗ r g) (g := σ g ∘ₗ φ) hv fun j => hφ j g

end TauCeti
