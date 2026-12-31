/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Separation.Connected

/-!
# Invertible pro-order of diagonal tuples in a profinite subgroup of `GL`

For a subgroup `H` of `GL ι k`, the families of units `t : ι → kˣ` whose diagonal matrix
`GeneralLinearGroup.diagonal t` lies in `H` form the subgroup `H.comap GeneralLinearGroup.diagonal`.
Since `GeneralLinearGroup.diagonal` is a topological embedding, this subgroup inherits from a
profinite `H` the property that its pro-order is invertible in a semiring `A`.

## Main results

* `TauCeti.HasUnitProOrder.comap_diagGL`: if a profinite subgroup `H` of `GL ι k` has pro-order
  invertible in `A`, then so does `H.comap GeneralLinearGroup.diagonal`.
-/

public section

open Matrix Topology

namespace TauCeti

/-- If a compact, totally disconnected topological subgroup `H` of `GL ι k` has pro-order
invertible in `A`, then so does the group of families of units whose diagonal matrix lies in
`H`. -/
theorem HasUnitProOrder.comap_diagGL {A ι k : Type*} [Semiring A] [Fintype ι] [DecidableEq ι]
    [Semiring k] [TopologicalSpace k] {H : Subgroup (GL ι k)} [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (hH : HasUnitProOrder A H) :
    HasUnitProOrder A (H.comap (GeneralLinearGroup.diagonal (R := k) (n := ι))) :=
  hH.of_isEmbedding (f := (GeneralLinearGroup.diagonal (R := k) (n := ι)).subgroupComap _)
    (isEmbedding_diagGL.restrictPreimage _)

end TauCeti
