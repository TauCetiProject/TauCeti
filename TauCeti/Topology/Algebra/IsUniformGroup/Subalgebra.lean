/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Topology.Algebra.IsUniformGroup.Subring

/-!
# The uniform structure on a subalgebra

A subalgebra carries the subspace uniformity. Typeclass search does not reach the facts on
subrings and additive subgroups from a `Subalgebra`, so they are stated here for subalgebras, as in
`TauCeti.Topology.Algebra.IsUniformGroup.Subring` for subrings.

## Main results

* `Subalgebra.isUniformAddGroup`: a subalgebra of a uniform additive group is a uniform additive
  group.
* `Subalgebra.completeSpace_of_mem_nhds_zero`: a subalgebra of a complete algebra which is a
  neighbourhood of zero is complete.
-/

public section

open Topology

namespace Subalgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [UniformSpace A]
  (S : Subalgebra R A)

/-- A subalgebra of a uniform additive group is a uniform additive group. This is
`Subring.isUniformAddGroup` at `S.toSubring`, which has the same elements and uniformity. -/
instance isUniformAddGroup [IsUniformAddGroup A] : IsUniformAddGroup S :=
  inferInstanceAs (IsUniformAddGroup S.toSubring)

/-- A subalgebra of a complete algebra which is a neighbourhood of zero is complete. This is
`AddSubgroup.completeSpace_of_mem_nhds_zero` at the underlying additive subgroup, which has the same
elements and uniformity. -/
theorem completeSpace_of_mem_nhds_zero [SeparatelyContinuousAdd A] [CompleteSpace A]
    (hS : (S : Set A) ∈ 𝓝 0) : CompleteSpace S :=
  S.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero hS

end Subalgebra
