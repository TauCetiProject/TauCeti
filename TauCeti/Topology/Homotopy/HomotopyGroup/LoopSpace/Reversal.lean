/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt

/-!
# Reversing the loops of a double loop

A double loop `β`, a loop at the constant loop in the loop space `Ω X x`, represents an element of
`π₂(X, x)` through `HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv`: the class of its square
`(s, t) ↦ β s t`. Reversing each loop of `β`, `s ↦ (β s).symm`, is again a double loop, because
the reverse of the constant loop is the constant loop. Its square is `(s, t) ↦ β s (1 - t)`, the
square of `β` run backwards in the loop direction, so its class is the inverse
(`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm`): pointwise reversal of
loops acts on `π₂(X, x)` as inversion. This is the sign by which reversing the boundary loop of a
disc changes the spheres glued to it.

## Main results

* `HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm`: reversing each loop of a
  double loop inverts its class in `π₂(X, x)`.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III (the group
  structure of `π_n` in any cube direction).
-/

public section

open scoped unitInterval Topology Topology.Homotopy

namespace HomotopyGroup

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- **Reversing the loops of a double loop inverts its class in `π₂(X, x)`.** For a double loop
`β`, a loop at the constant loop in `Ω X x`, the double loop `s ↦ (β s).symm` of reversed loops,
which is again based at the constant loop, has square `(s, t) ↦ β s (1 - t)`, the reversal of the
square of `β` in its second coordinate. -/
theorem fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm (β : Ω (Ω X x) (Path.refl x)) :
    fundamentalGroupLoopSpaceMulEquiv
        (FundamentalGroup.fromPath
          (.mk ((β.map Path.continuous_symm).cast Path.refl_symm.symm Path.refl_symm.symm))) =
      (fundamentalGroupLoopSpaceMulEquiv (FundamentalGroup.fromPath (.mk β)))⁻¹ := by
  rw [fundamentalGroupLoopSpaceMulEquiv_fromPath_mk, fundamentalGroupLoopSpaceMulEquiv_fromPath_mk,
    inv_spec (i := 1)]
  refine congrArg _ (GenLoop.ext _ _ fun z => ?_)
  rw [GenLoop.fromDoubleLoop_apply, GenLoop.symmAt_apply, GenLoop.fromDoubleLoop_apply,
    Path.cast_coe, Path.map_coe]
  simp

end HomotopyGroup
