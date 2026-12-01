/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Homotopy
public import TauCeti.Topology.PathSpace.Moore

/-!
# Scaling durations contracts the Moore loops of a point

The Moore loop space of a point is the half-line `[0, ∞)` of durations
(`TauCeti.MooreLoopSpace.lengthHomeomorph`): every loop is the constant loop of its duration
(`TauCeti.MooreLoopSpace.constOfLength_length`). Scaling durations, `(t, γ) ↦ const_{t L(γ)}`,
contracts it through monoid endomorphisms (`TauCeti.MooreLoopSpace.durationScaling`), since
durations add under concatenation.

## Main definitions

* `TauCeti.MooreLoopSpace.durationScaling`: the contraction of the Moore loops of a point by
  scaling durations, a homotopy through monoid homomorphisms.
-/

public section

open scoped NNReal

namespace TauCeti.MooreLoopSpace

universe u

variable {X : Type u} [TopologicalSpace X] [Subsingleton X] (x : X)

/-- When `X` is a point, every Moore loop is the constant loop of its duration. -/
@[simp]
theorem constOfLength_length (γ : MooreLoopSpace X x) : constOfLength x γ.length = γ :=
  by rw [← lengthHomeomorph_apply, ← lengthHomeomorph_symm_apply, Homeomorph.symm_apply_apply]

/-- **Scaling durations contracts the Moore loops of a point through monoid endomorphisms**: the
homotopy `(t, γ) ↦ const_{t L(γ)}`, sending a loop to the constant loop of `t` times its duration,
from the trivial homomorphism at `t = 0` to the identity at `t = 1`. Each time slice is a monoid
homomorphism, since durations add under concatenation. -/
def durationScaling :
    MonoidHomotopy (1 : MooreLoopSpace X x →ₜ* MooreLoopSpace X x) (ContinuousMonoidHom.id _) where
  toFun q := constOfLength x (unitInterval.toNNReal q.1 * q.2.length)
  continuous_toFun := (continuous_constOfLength x).comp
    ((unitInterval.toNNReal_continuous.comp continuous_fst).mul
      (continuous_length.comp continuous_snd))
  map_zero_left γ := by simp
  map_one_left γ := by
    rw [unitInterval.toNNReal_one, one_mul, constOfLength_length,
      ContinuousMap.coe_ofClass, ContinuousMonoidHom.coe_id, id_eq]
  prop' t := ⟨by simp, fun γ δ ↦ by simp [mul_add, constOfLength_add]⟩

/-- The scaling homotopy sends `(t, γ)` to the constant loop of `t` times the duration of `γ`. -/
@[simp]
theorem durationScaling_apply (q : unitInterval × MooreLoopSpace X x) :
    durationScaling x q = constOfLength x (unitInterval.toNNReal q.1 * q.2.length) :=
  (rfl)

end TauCeti.MooreLoopSpace
