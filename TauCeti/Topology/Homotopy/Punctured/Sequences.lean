/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Topology.Algebra.Module.RightShift
import TauCeti.Topology.Homotopy.Contractible.Punctured

/-!
# The nonzero sequences form a contractible space

For a nontrivial real topological vector space `W`, the space of nonzero sequences `ℕ → W`, with
the product topology, is contractible: the shift has no eigenvalue and its range misses
`(w, 0, 0, …)` for `w ≠ 0`. So it is a contractible space on which `v ↦ -v` acts without fixed
points, a model of the infinite sphere.

## Main results

* `TauCeti.contractibleSpace_sequence_ne_zero`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 1B.3, for the contractibility of the infinite sphere by the shift.
-/

public section

noncomputable section

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- **The nonzero sequences in a nontrivial real topological vector space form a contractible
space.** -/
theorem contractibleSpace_sequence_ne_zero [Nontrivial W] [ContinuousAdd W] [ContinuousSMul ℝ W] :
    ContractibleSpace {v : ℕ → W // v ≠ 0} := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  refine contractibleSpace_ne_zero_of_continuousLinearMap (rightShiftPi ℝ W) ?_
    (e := Pi.single (M := fun _ : ℕ ↦ W) 0 w) fun v hv ↦ hw ?_
  · intro c _ v hv
    rcases eq_or_ne c 0 with rfl | hc
    · funext n
      simpa using congrFun hv (n + 1)
    · funext n
      induction n with
      | zero => simpa [hc] using (congrFun hv 0).symm
      | succ n ih => simpa [hc, ih] using (congrFun hv (n + 1)).symm
  · simpa using (congrFun hv 0).symm

end TauCeti
