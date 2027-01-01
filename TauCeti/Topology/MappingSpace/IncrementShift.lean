/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Topology.MappingSpace.Based

/-!
# The increment shift on based paths

Let `T` be a topological additive monoid of times and `E` a topological additive group. On the space
`BasedMap T E 0 0` of continuous paths `ω : T → E` with `ω 0 = 0`, the *increment shift* restarts a
path at time `s` and records its increments from there:
`(s +ᵥ ω) t = ω (t + s) - ω s`. It is an additive action of `T`, and evaluation is a cocycle over
it: `ω (t + s) = (s +ᵥ ω) t + ω s`.

## Main results

* `TauCeti.BasedMap.instAddActionIncrementShift`: the increment shift is an action.
* `TauCeti.BasedMap.apply_add`: the cocycle identity for evaluation.
* `TauCeti.BasedMap.apply_add_vadd`: the cocycle law for the motion of a point along a path, when
  `E` acts on a space.
* `TauCeti.BasedMap.instContinuousVAddIncrementShift`: for locally compact `T` the shift is jointly
  continuous in the time and the path, for the compact-open topology.

## References

* L. Arnold, *Random Dynamical Systems*, Springer, 1998, Appendix A.
-/

public section

namespace TauCeti.BasedMap

variable {T E : Type*} [TopologicalSpace T] [AddMonoid T] [ContinuousAdd T] [TopologicalSpace E]
  [AddGroup E] [IsTopologicalAddGroup E]

/-- The increment shift `(s +ᵥ ω) t = ω (t + s) - ω s` on paths starting at `0`. -/
instance instVAddIncrementShift : VAdd T (BasedMap T E 0 0) where
  vadd s ω := ⟨⟨fun t ↦ ω.val (t + s) - ω.val s, by fun_prop⟩, by simp⟩

/-- The value of a shifted path is an increment of the path. -/
@[simp]
theorem vadd_apply (s : T) (ω : BasedMap T E 0 0) (t : T) :
    (s +ᵥ ω).val t = ω.val (t + s) - ω.val s :=
  rfl

/-- **The cocycle identity.** The path at time `t + s` is the shifted path at time `t` added to the
path at time `s`. -/
theorem apply_add (ω : BasedMap T E 0 0) (t s : T) :
    ω.val (t + s) = (s +ᵥ ω).val t + ω.val s := by
  simp

/-- **The cocycle law of translations along a path.** Moving a point along the path `ω` for the time
`t + s` is the same as moving it along `ω` for the time `s`, and then along the shifted path
`s +ᵥ ω` for the time `t`. -/
theorem apply_add_vadd {X : Type*} [AddAction E X] (ω : BasedMap T E 0 0) (t s : T) (x : X) :
    ω.val (t + s) +ᵥ x = (s +ᵥ ω).val t +ᵥ (ω.val s +ᵥ x) := by
  rw [apply_add, add_vadd]

/-- The increment shift is an action of the monoid of times. -/
instance instAddActionIncrementShift : AddAction T (BasedMap T E 0 0) where
  zero_vadd ω := by
    ext t
    simp [ω.property]
  add_vadd s r ω := by
    ext t
    simp [add_assoc]

/-- The increment shift is continuous in the time and the path, for instance for locally compact
times. -/
instance instContinuousVAddIncrementShift [LocallyCompactPair T E] :
    ContinuousVAdd T (BasedMap T E 0 0) where
  continuous_vadd := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    have h : Continuous fun q : (T × BasedMap T E 0 0) × T ↦ q.1.2.val :=
      continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
    exact (h.eval (continuous_snd.add (continuous_fst.comp continuous_fst))).sub
      (h.eval (continuous_fst.comp continuous_fst))

end TauCeti.BasedMap
