/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen

/-!
# Totalized composition near a continuous map

For a function `f` which is continuous only on an open set `s`, the composition `f ∘ h` with a
continuous map `h` is totalized by `ContinuousMap.mkD (f ∘ h) default`, which is `f ∘ h` when that
is continuous and `default` otherwise. On a compact space, `f ∘ h` is continuous for every `h` near
a map with values in `s`, so there the totalized composition has the values of `f ∘ h`
(`ContinuousMap.eventually_mkD_comp_apply`).
-/

public section

open Filter Topology

namespace ContinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Near a continuous map on a compact space whose range lies in an open set on which `f` is
continuous, the totalized composition `mkD (f ∘ h) default` is the pointwise composition `f ∘ h`. -/
theorem eventually_mkD_comp_apply [CompactSpace X] {f : Y → Z} {s : Set Y} (hs : IsOpen s)
    (hf : ContinuousOn f s) {g : C(X, Y)} (hg : ∀ x, g x ∈ s) (default : C(X, Z)) :
    ∀ᶠ h in 𝓝 g, ∀ x, mkD (fun x ↦ f (h x)) default x = f (h x) := by
  filter_upwards [eventually_mapsTo isCompact_univ hs (fun x _ ↦ hg x)] with h hh x
  exact mkD_apply_of_continuous (hf.comp_continuous h.continuous (fun x ↦ hh (Set.mem_univ x)))

end ContinuousMap
