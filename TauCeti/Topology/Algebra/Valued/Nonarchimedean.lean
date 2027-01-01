/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology

/-!
# Valued rings are nonarchimedean

The open valuation balls give an additive subgroup basis at zero for the topology of a
`Valued` ring, yielding the instance `TauCeti.instNonarchimedeanRingOfValued`. Mathlib's
`Valued.mem_nhds` takes the radii of these balls in the value group of the valuation;
`Valued.exists_forall_valued_sub_lt_mem` finds a ball with a nonzero radius in `Γ₀` itself.
-/

public section

namespace TauCeti

/-- A valued ring is nonarchimedean in its valuation topology: the open valuation balls
form a neighbourhood basis of zero consisting of additive subgroups. -/
instance (priority := low) instNonarchimedeanRingOfValued {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀] : NonarchimedeanRing R :=
  (Valued.toUniformSpace_eq R Γ₀).symm ▸ (Valued.v : Valuation R Γ₀).subgroups_basis.nonarchimedean

end TauCeti

open Topology in
/-- Every neighbourhood of a point `x` of a valued ring contains the ball of some nonzero radius
around `x`. -/
theorem Valued.exists_forall_valued_sub_lt_mem {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀] {x : R} {U : Set R} (hU : U ∈ 𝓝 x) :
    ∃ c : Γ₀, c ≠ 0 ∧ ∀ y : R, Valued.v (y - x) < c → y ∈ U := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
  exact ⟨_, MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ, fun y hy ↦
    hγ (Set.mem_ofPred.mpr ((Valuation.restrict_lt_iff_lt_embedding _).mpr hy))⟩
