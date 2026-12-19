/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.ZPow
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

/-!
# Continuity of the extension on free abelian groups

For a topological additive group `A`, the map that sends a function `f : X → A` to the
additive homomorphism `(X →₀ ℤ) →+ A` with the values `f x` on the generators is continuous.
The additive homomorphisms carry the topology of pointwise convergence.

## Main results

* `TauCeti.continuous_liftAddHom`: the extension is continuous for a topological additive group.

## References

* K. S. Brown, *Cohomology of Groups* (1982), Chapter III.
-/

public section

open scoped TauCeti.PointwiseTopology

namespace TauCeti

variable {X A : Type*} [AddCommGroup A]

/-- For a topological additive group `A`, the extension of a function `f : X → A`
to an additive homomorphism on `X →₀ ℤ` is continuous for the topology of pointwise
convergence on `(X →₀ ℤ) →+ A`. -/
theorem continuous_liftAddHom [TopologicalSpace A] [IsTopologicalAddGroup A] :
    Continuous fun f : X → A ↦ Finsupp.liftAddHom (fun x ↦ zmultiplesHom A (f x)) := by
  refine TauCeti.PointwiseTopology.continuous_iff_addMonoidHom.2 fun p => ?_
  have hp : ∀ f : X → A,
      Finsupp.liftAddHom (fun x ↦ zmultiplesHom A (f x)) p
        = ∑ x ∈ p.support, p x • f x := by
    intro f
    simp [Finsupp.liftAddHom_apply, Finsupp.sum, zmultiplesHom_apply]
  simp only [hp]
  exact continuous_finsetSum p.support fun x _ =>
    (continuous_id.zsmul (p x)).comp (continuous_apply x)

end TauCeti
