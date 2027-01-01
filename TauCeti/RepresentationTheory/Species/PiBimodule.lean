/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.Bimodule
public import TauCeti.RepresentationTheory.Species.Basic

/-!
# The species of a bimodule over a product of division rings

Given `S = ∏ i, D i` and an `S`-bimodule `N`, the arrow from `i` to `j` is `eⱼ N eᵢ`.
Only the individual components need to be finite on both sides. This holds in particular
when `N` is finite on both sides over `S`. For finite vertex sets,
`TauCeti.PiBimodule.vertexDirectSumEquiv` recovers `N` as the direct sum of these arrow
bimodules, with both actions.

The motivating case is the first radical layer `N = J/J²` of a basic artinian ring
with radical quotient `S`. The construction uses only the quotient actions, so no
choice of a coefficient subring is needed.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, §4, p. 238. We use the left module convention.
-/

public section

universe u v

namespace TauCeti.Species

/-- The species with vertex rings `D` and arrows the corresponding components of `N`.
The source is the right index of the component and the target is its left index. -/
noncomputable abbrev ofPiBimodule {ι : Type v} (D : ι → Type u) [∀ i, DivisionRing (D i)]
    (N : Type u) [AddCommMonoid N] [Module (∀ i, D i) N] [Module (∀ i, D i)ᵐᵒᵖ N]
    [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ N]
    [∀ i j, Module.Finite (D j) (PiBimodule.vertexComponent D ℕ N j i)]
    [∀ i j, Module.Finite (D i)ᵐᵒᵖ (PiBimodule.vertexComponent D ℕ N j i)] :
    Species.{u} ι where
  D := D
  M i j := PiBimodule.vertexComponent D ℕ N j i

end TauCeti.Species
