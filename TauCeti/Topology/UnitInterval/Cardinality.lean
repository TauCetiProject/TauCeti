/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Basic.Countable.Defs
import Mathlib.Analysis.Real.Cardinality

/-!
# The unit interval is uncountable

Mathlib computes the cardinality of the unit interval `I = Set.Icc (0 : ℝ) 1` in
`Cardinal.mk_unitInterval`. This file records the consequence that `I` is uncountable as an
instance, `unitInterval.instUncountable`.
-/

public section

open scoped unitInterval

namespace unitInterval

/-- The unit interval is uncountable. -/
instance instUncountable : Uncountable I :=
  Cardinal.aleph0_lt_mk_iff.1 (Cardinal.mk_unitInterval ▸ Cardinal.aleph0_lt_continuum)

end unitInterval

end
