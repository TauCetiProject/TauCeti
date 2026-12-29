/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Composing bounded continuous functions with maps continuous on a set

Let `c : X → Y` be any map into a seminormed group. For a bounded continuous function
`f : α →ᵇ X`, the composite `t ↦ c (f t)` is again a bounded continuous function as soon as it is
continuous and bounded, for instance when `c` is continuous on a compact set containing the values
of `f`, or when `c` is continuous and bounded on a set containing them. No global hypothesis on `c`
is needed. `BoundedContinuousFunction.compLeft c` is this composite, as an operator on all of
`α →ᵇ X`, taking the junk value `0` where the composite is not a bounded continuous function.

It is the superposition operator `f ↦ c ∘ f` of a map `c` which is only defined, or only smooth, on
a part of `X`, and its derivatives are studied in
`TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction`.

## Main definitions

* `BoundedContinuousFunction.compLeft`: the composite of a map with a bounded continuous function.

## Main results

* `BoundedContinuousFunction.compLeft_apply`,
  `BoundedContinuousFunction.compLeft_apply_of_continuousOn`,
  `BoundedContinuousFunction.compLeft_apply_of_isCompact`: the composite is computed pointwise.
-/

public section

noncomputable section

namespace BoundedContinuousFunction

variable {α X Y : Type*} [TopologicalSpace α] [PseudoMetricSpace X] [SeminormedAddCommGroup Y]

open scoped Classical in
/-- The composite `t ↦ c (f t)` of a map `c` with a bounded continuous function `f`, as a bounded
continuous function when it is continuous and bounded, and `0` otherwise. -/
def compLeft (c : X → Y) (f : α →ᵇ X) : α →ᵇ Y :=
  if h : Continuous (fun t ↦ c (f t)) ∧ ∃ C, ∀ t, ‖c (f t)‖ ≤ C then
    ofNormedAddCommGroup (fun t ↦ c (f t)) h.1 h.2.choose h.2.choose_spec
  else 0

/-- The composite of a map with a bounded continuous function is computed pointwise, when it is
continuous and bounded. -/
@[simp]
theorem compLeft_apply {c : X → Y} {f : α →ᵇ X} (hc : Continuous (fun t ↦ c (f t)))
    (hC : ∃ C, ∀ t, ‖c (f t)‖ ≤ C) (t : α) : compLeft c f t = c (f t) := by
  rw [compLeft, dite_eq_left ⟨hc, hC⟩, coe_ofNormedAddCommGroup]

/-- The composite of a bounded continuous function with values in a set `s` and a map continuous and
bounded on `s` is computed pointwise. -/
theorem compLeft_apply_of_continuousOn {c : X → Y} {s : Set X} (hc : ContinuousOn c s) {C : ℝ}
    (hC : ∀ x ∈ s, ‖c x‖ ≤ C) {f : α →ᵇ X} (hf : ∀ t, f t ∈ s) (t : α) :
    compLeft c f t = c (f t) :=
  compLeft_apply (hc.comp_continuous f.continuous hf) ⟨C, fun t ↦ hC _ (hf t)⟩ t

/-- The composite of a bounded continuous function with values in a compact set `K` and a map
continuous on `K` is computed pointwise. -/
theorem compLeft_apply_of_isCompact {c : X → Y} {K : Set X} (hK : IsCompact K)
    (hc : ContinuousOn c K) {f : α →ᵇ X} (hf : ∀ t, f t ∈ K) (t : α) :
    compLeft c f t = c (f t) :=
  have ⟨_, hC⟩ := hK.exists_bound_of_continuousOn hc
  compLeft_apply_of_continuousOn hc hC hf t

end BoundedContinuousFunction
