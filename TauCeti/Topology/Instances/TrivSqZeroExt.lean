/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.TrivSqZeroExt

/-!
# Continuous maps into a trivial square-zero extension

The topology on `TrivSqZeroExt R M` is the product topology, so a map into it is continuous exactly
when both of its components are (`TrivSqZeroExt.continuous_iff`).
-/

public section

namespace TrivSqZeroExt

variable {X R M : Type*} [TopologicalSpace X] [TopologicalSpace R] [TopologicalSpace M]

/-- A map into `TrivSqZeroExt R M` is continuous exactly when its `fst` and `snd` components are.
-/
theorem continuous_iff {f : X → TrivSqZeroExt R M} :
    Continuous f ↔ Continuous (fun x ↦ (f x).fst) ∧ Continuous (fun x ↦ (f x).snd) :=
  -- The topology of `TrivSqZeroExt R M` is the infimum of those induced by `fst` and `snd`.
  continuous_inf_rng.trans (and_congr continuous_induced_rng continuous_induced_rng)

end TrivSqZeroExt
