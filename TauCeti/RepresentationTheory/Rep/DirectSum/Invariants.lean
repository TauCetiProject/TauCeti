/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Invariants
import TauCeti.LinearAlgebra.Pi

/-!
# Fixed dimensions of finite direct sums

The product description of the invariant submodule gives additivity of its dimension.
-/

public section

namespace Representation

/-- If each invariant submodule is finite free, the rank of the invariants of a finite
direct sum is the sum of their ranks. -/
@[simp]
theorem finrank_invariants_directSum {k G ι : Type*} [CommRing k] [StrongRankCondition k]
    [Group G] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Module.Free k (ρ i).invariants]
    [∀ i, Module.Finite k (ρ i).invariants] :
    Module.finrank k (directSum ρ).invariants = ∑ i, Module.finrank k (ρ i).invariants := by
  rw [invariants_directSum, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, Submodule.finrank_pi_univ]

end Representation
