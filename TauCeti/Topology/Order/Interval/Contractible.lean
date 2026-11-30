/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible

/-!
# Contractibility of closed real intervals

A closed interval `[a, b]` of `ℝ` is a convex subset of `ℝ`, so when it is nonempty it is
contractible (`Set.Icc.contractibleSpace`). Products of intervals, such as rectangles, inherit
this from Mathlib's product instance. Local path-connectedness of closed intervals is in
`TauCeti.Topology.Order.Interval.LocallyPathConnected`.
-/

public section

namespace Set.Icc

variable {a b : ℝ}

/-- A nonempty interval `[a, b]` is contractible, as a nonempty convex subset of `ℝ`. The
hypothesis is found, for instance, from `Fact (a ≤ b)`. -/
instance contractibleSpace [Nonempty (Icc a b)] : ContractibleSpace (Icc a b) :=
  (convex_Icc a b).contractibleSpace (nonempty_coe_sort.1 ‹_›)

end Set.Icc
