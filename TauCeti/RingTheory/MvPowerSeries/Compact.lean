/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import TauCeti.Topology.Algebra.Module.Compact

/-!
# Compact multivariate power series

`TauCeti.isCompactModule_mvPowerSeries` packages the coefficient topology on `MvPowerSeries`
over a compact, totally disconnected topological ring as an `IsCompactModule`.
-/

public section

open scoped MvPowerSeries.WithPiTopology

namespace TauCeti

/-- Power series over a compact, totally disconnected topological ring form a compact module
for the coefficient topology. -/
theorem isCompactModule_mvPowerSeries (R : Type*) [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R] (σ : Type*) :
    IsCompactModule R (MvPowerSeries σ R) :=
  ⟨inferInstance, inferInstanceAs (ContinuousSMul R ((σ →₀ ℕ) → R)),
    inferInstanceAs (CompactSpace ((σ →₀ ℕ) → R)),
    inferInstanceAs (TotallyDisconnectedSpace ((σ →₀ ℕ) → R))⟩

end TauCeti
