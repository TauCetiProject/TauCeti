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
`Valued` ring, yielding the instance `TauCeti.instNonarchimedeanRingOfValued`.
-/

public section

namespace TauCeti

/-- A valued ring is nonarchimedean in its valuation topology: the open valuation balls
form a neighbourhood basis of zero consisting of additive subgroups. -/
instance (priority := low) instNonarchimedeanRingOfValued {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀] : NonarchimedeanRing R :=
  (Valued.toUniformSpace_eq R Γ₀).symm ▸ (Valued.v : Valuation R Γ₀).subgroups_basis.nonarchimedean

end TauCeti
