/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ProfiniteFlat.Adic
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# Profinite flat modules over compact noetherian local rings

Over a compact Hausdorff noetherian local ring `O`, every profinite flat `O`-module `M` is
`(maximalIdeal O)`-adically complete and separated (`TauCeti.IsProfiniteFlat.isAdicComplete`).
-/

public section

open IsLocalRing

namespace TauCeti.IsProfiniteFlat

/-- **Maximal-ideal adic completeness.** Over a compact Hausdorff noetherian local ring `O` (in
particular a compact Hausdorff discrete valuation ring), every profinite flat `O`-module `M` is
`(maximalIdeal O)`-adically complete and separated. -/
theorem isAdicComplete {O M : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] [T2Space O] [IsLocalRing O] [IsNoetherianRing O]
    [AddCommGroup M] [Module O M] [TopologicalSpace M] (hM : IsProfiniteFlat O M) :
    IsAdicComplete (maximalIdeal O) M :=
  hM.toIsCompactModule.isAdicComplete_of_isAdic
    (isAdic_maximalIdeal O) (IsNoetherian.noetherian (maximalIdeal O))

end TauCeti.IsProfiniteFlat
