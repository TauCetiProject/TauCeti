/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Instances.Matrix

/-!
# `GL m R` is a nonarchimedean group

Let `R` be a locally compact, totally disconnected topological semiring, for instance a
nonarchimedean local field. Then `GL m R` is a locally compact, totally disconnected group. Its
open subgroups form a neighbourhood basis of `1`, by van Dantzig's theorem
(`TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace`).

## Main results

* `Matrix.GeneralLinearGroup.instNonarchimedeanGroup`: `GL m R` is a nonarchimedean group.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- **`GL m R` is a nonarchimedean group** if `R` is a locally compact, totally disconnected
topological semiring. -/
instance instNonarchimedeanGroup {m R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [LocallyCompactSpace R]
    [TotallyDisconnectedSpace R] : NonarchimedeanGroup (GL m R) :=
  -- With many imports, instance search exceeds its size limit before it finds this composition.
  TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace

end Matrix.GeneralLinearGroup
