/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.GermKernel
public import TauCeti.Topology.Algebra.GroupAction.PrincipalPoints

import Mathlib.Tactic.TypeStar

/-!
# Principal points and the germ kernel

If the nearby stabilizers lie in the finite stabilizer of a point, being principal is equivalent
to having stabilizer equal to the germ kernel. The containment reduces constancy of orbit type to
constancy of the stabilizer. Finite generation supplies a common neighbourhood fixed by the
stabilizer when it lies in the germ kernel.

## Main result

* `Filter.Eventually.mem_principalPoints_iff_stabilizer_eq_germKernel` gives the comparison.
-/

public section

open Filter MulAction Set TauCeti.MulAction Topology

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {x : X}

/-- If nearby stabilizers lie in the finite stabilizer of `x`, then `x` is principal exactly
when each element of its stabilizer acts as the identity near `x`. -/
theorem Filter.Eventually.mem_principalPoints_iff_stabilizer_eq_germKernel
    [Finite (stabilizer G x)]
    (hle : ∀ᶠ y in 𝓝 x, stabilizer G y ≤ stabilizer G x) :
    x ∈ principalPoints G X ↔ stabilizer G x = germKernel G x := by
  have hfg : (stabilizer G x).FG := inferInstance
  calc
    x ∈ principalPoints G X ↔ ∀ᶠ y in 𝓝 x, stabilizer G y = stabilizer G x :=
      hle.mem_principalPoints_iff_eventually_stabilizer_eq
    _ ↔ ∀ᶠ y in 𝓝 x, stabilizer G x ≤ stabilizer G y :=
      (Filter.EventuallyLE.ge_iff_eq hle).symm
    _ ↔ stabilizer G x ≤ germKernel G x := hfg.eventually_le_stabilizer_iff_le_germKernel
    _ ↔ stabilizer G x = germKernel G x :=
      ⟨fun h ↦ le_antisymm h (germKernel_le_stabilizer x), Eq.le⟩
