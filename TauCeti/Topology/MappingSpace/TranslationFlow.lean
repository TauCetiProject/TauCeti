/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import TauCeti.Topology.MappingSpace.IncrementShift

/-!
# The translation flow over the increment shift

Let `E` be a topological additive group acting on a space `X`, and let `ω : T → E` be a continuous
path with `ω 0 = 0`. The path moves a point `x` of `X` to `ω t +ᵥ x` at time `t`. In general
these motions do not form a flow on `X`, since the increments of `ω` may change with time. They
satisfy the cocycle law `ω (t + s) +ᵥ x = (s +ᵥ ω) t +ᵥ (ω s +ᵥ x)` of
`TauCeti.BasedMap.apply_add_vadd`: after time `s` the point is moved by the shifted path `s +ᵥ ω`.
Moving the path and the point together therefore gives a flow on pairs, the *translation flow*
`(ω, x) ↦ (t +ᵥ ω, ω t +ᵥ x)`. It is a skew product over the increment shift.

## Main definitions

* `TauCeti.BasedMap.translationFlow`: the translation flow, for a continuous action of `E` on
  `X` and, for instance, a locally compact monoid `T` of times.

## Main results

* `TauCeti.BasedMap.translationFlow_apply`: the flow takes `(ω, x)` to `(t +ᵥ ω, ω t +ᵥ x)` at
  time `t`.

## References

* L. Arnold, *Random Dynamical Systems*, Springer, 1998, Chapter 1 and Appendix A.
-/

public section

namespace TauCeti.BasedMap

variable {T E X : Type*} [TopologicalSpace T] [AddMonoid T] [ContinuousAdd T] [TopologicalSpace E]
  [AddGroup E] [IsTopologicalAddGroup E] [LocallyCompactPair T E] [TopologicalSpace X]
  [AddAction E X] [ContinuousVAdd E X]

variable (T E X) in
/-- The *translation flow* moves a path `ω` by the increment shift and a point `x` along the path:
at time `t` it takes `(ω, x)` to `(t +ᵥ ω, ω t +ᵥ x)`. -/
def translationFlow : Flow T (BasedMap T E 0 0 × X) where
  toFun t p := (t +ᵥ p.1, p.1.val t +ᵥ p.2)
  cont' := by fun_prop
  map_add' t s p := Prod.ext (add_vadd t s p.1) (apply_add_vadd p.1 t s p.2)
  map_zero' p := Prod.ext (zero_vadd T p.1) (by simp [p.1.property])

/-- The translation flow shifts the path and moves the point along it. -/
@[simp]
theorem translationFlow_apply (t : T) (p : BasedMap T E 0 0 × X) :
    translationFlow T E X t p = (t +ᵥ p.1, p.1.val t +ᵥ p.2) :=
  (rfl)

end TauCeti.BasedMap
