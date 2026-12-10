/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The product with a trivial topological group

The product `M × N` of a one-point space `M` with a topological magma `N` is `N`: the second
projection is a continuous multiplicative isomorphism (`ContinuousMulEquiv.uniqueProd`). This is
the topological version of `MulEquiv.uniqueProd` and the multiplicative version of
`Homeomorph.uniqueProd`. It applies, for instance, when the first factor is a trivial group, such
as the vector group of a zero real vector space.

## Main definitions

* `ContinuousMulEquiv.uniqueProd`, `ContinuousAddEquiv.uniqueProd`: `M × N ≃ₜ* N` for a one-point
  `M`.
-/

public section

namespace ContinuousMulEquiv

variable (M N : Type*) [Mul M] [Mul N] [TopologicalSpace M] [TopologicalSpace N] [Unique M]

/-- The second projection `M × N ≃ₜ* N` from the product with a one-point topological magma `M`.
This is `Homeomorph.uniqueProd` as a continuous multiplicative isomorphism. -/
@[to_additive /-- The second projection `M × N ≃ₜ+ N` from the product with a one-point
topological additive magma `M`. This is `Homeomorph.uniqueProd` as a continuous additive
isomorphism. -/]
def uniqueProd : M × N ≃ₜ* N :=
  mk' (Homeomorph.uniqueProd M N) fun _ _ ↦ rfl

@[to_additive (attr := simp)]
theorem coe_uniqueProd : ⇑(uniqueProd M N) = Prod.snd :=
  (rfl)

@[to_additive (attr := simp)]
theorem uniqueProd_symm_apply (y : N) : (uniqueProd M N).symm y = (default, y) :=
  (rfl)

end ContinuousMulEquiv
