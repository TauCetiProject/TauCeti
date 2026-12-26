/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.SignVariations
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Instances.Sign
import TauCeti.Data.List.SignVariations.Filling

/-!
# Sign variations and limits

Near a vector `x` the nonzero entries keep their signs, while the zero entries can only create
further sign changes. So the number of sign variations of a vector, with its zero entries deleted,
is a lower semicontinuous function: a bound on the sign variations of vectors passes to their
limits.

## Main results

* `List.lowerSemicontinuous_signVariations_ofFn`: the number of sign variations is lower
  semicontinuous.
-/

public section

open Filter Topology

namespace List

/-- The number of sign variations of a vector, with its zero entries deleted, is lower
semicontinuous: it does not increase in the limit. -/
theorem lowerSemicontinuous_signVariations_ofFn {R : Type*} [Zero R] [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] {n : ℕ} :
    LowerSemicontinuous fun x : Fin n → R ↦ (ofFn x).signVariations := by
  intro x m hm
  have h : ∀ᶠ y : Fin n → R in 𝓝 x, ∀ i, x i ≠ 0 → SignType.sign (y i) = SignType.sign (x i) := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : x i = 0
    · simp [hi]
    · have hsign := (continuousAt_sign_of_ne_zero hi).tendsto.comp ((continuous_apply i).tendsto x)
      rw [nhds_discrete SignType, tendsto_pure] at hsign
      exact hsign.mono fun y hy _ ↦ hy
  filter_upwards [h] with y hy
  exact hm.trans_le (signVariations_ofFn_le_of_strictMonoOn (ι := Fin.val)
    (fun r hr ↦ ⟨by simp, by simpa using (hy r hr).symm⟩) (Fin.val_strictMono.strictMonoOn _))

end List
