/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinsupp

/-!
# Functions with locally finite support in a given set

`Function.locallyFinsuppWithin.supported Y U s` is the group of the functions with locally finite
support within `U` whose support is contained in `s`. We record which functions with a single value
it contains, and that its elements are determined by their values on `s`.

For algebraic cycles these are the groups of cycles all of whose components belong to a given set,
for instance the components of a given dimension.
-/

public section

namespace Function.locallyFinsuppWithin

variable {X Y : Type*} [TopologicalSpace X] [AddGroup Y] {U s : Set X}

/-- The function with the single value `y` at `x` is supported in `s` exactly when `y` vanishes or
`x` belongs to `s`. -/
lemma single_mem_supported_iff [DecidableEq X] {x : X} {y : Y} :
    single x y ∈ supported Y Set.univ s ↔ y = 0 ∨ x ∈ s := by
  by_cases hy : y = 0
  · simp [hy]
  · simp [mem_supported, support, Pi.support_single_of_ne hy, hy]

/-- Two functions supported in `s` agree if they agree on `s`. -/
lemma supported_ext {f g : supported Y U s} (h : ∀ x ∈ s, f.val x = g.val x) : f = g := by
  refine Subtype.ext (locallyFinsuppWithin.ext fun x ↦ ?_)
  by_cases hx : x ∈ s
  · exact h x hx
  · have hz (f : supported Y U s) : f.val x = 0 :=
      notMem_support.mp fun hy ↦ hx (mem_supported.mp f.property hy)
    rw [hz, hz]

end Function.locallyFinsuppWithin
