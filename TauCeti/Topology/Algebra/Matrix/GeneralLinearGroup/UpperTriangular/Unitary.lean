/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The group of unitary upper triangular matrices is compact

Over `𝕜 = ℝ` or `ℂ`, the unitary matrices that are upper triangular form a closed subgroup of the
compact group `U(ι) = Matrix.unitaryGroup ι 𝕜`, so this subgroup is compact. Its elements are the
diagonal unitary matrices (`TauCeti.mem_comap_toUnits_upperTriangularGroup_iff`).

## Main results

* `TauCeti.instCompactSpaceComapToUnitsUpperTriangularGroup`: the group of unitary upper triangular
  matrices is compact.
-/

public section

open Matrix

namespace TauCeti

/-- The group of unitary upper triangular (equivalently, diagonal) matrices over `ℝ` or `ℂ` is
compact. -/
instance instCompactSpaceComapToUnitsUpperTriangularGroup {ι 𝕜 : Type*} [Fintype ι] [LinearOrder ι]
    [RCLike 𝕜] : CompactSpace ((upperTriangularGroup ι 𝕜).comap Unitary.toUnits) :=
  isCompact_iff_compactSpace.1
    ((isClosed_upperTriangularGroup ι 𝕜).preimage Unitary.continuous_toUnits).isCompact

end TauCeti
