/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# The modules of inhomogeneous chains

Let `G` be a group, `k` a commutative ring and `A` a representation of `G` over `k`. The
inhomogeneous chains `C(G; A)` of Mathlib have the terms `Gⁿ →₀ A`. If `A` is projective as a
`k`-module, for example if `A` is the trivial representation `k`, then each term is a projective
`k`-module (`groupHomology.projective_inhomogeneousChains_X`).

If moreover every `k`-module has projective dimension at most one, then the cycles `Zₙ` and the
quotients `Cₙ / Zₙ` are projective too
(`HomologicalComplex.projective_cycles_of_hasProjectiveDimensionLE_one`,
`HomologicalComplex.projective_cokernel_iCycles_of_hasProjectiveDimensionLE_one`). This is what the
algebraic universal coefficient sequences for the complex `C(G; A)` assume.

The projectivity is over `k`. For representations that are projective over the group algebra `k[G]`,
see `TauCeti.RepresentationTheory.Homological.GroupHomology.Flat`.
-/

public section

open CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G]

namespace groupHomology

/-- The inhomogeneous chains with coefficients in a representation that is projective over `k` are
projective `k`-modules. -/
instance projective_inhomogeneousChains_X (A : Rep.{u} k G) [Module.Projective k A] (n : ℕ) :
    Projective ((inhomogeneousChains A).X n) := by
  -- the `n`-chains are `ModuleCat.of k ((Fin n → G) →₀ A)` by definition of `inhomogeneousChains`
  have h : Projective (ModuleCat.of k ((Fin n → G) →₀ A)) := inferInstance
  exact h

end groupHomology
