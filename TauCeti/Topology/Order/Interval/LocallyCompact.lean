/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.IsLocallyClosed

/-!
# Local compactness of intervals

In a locally compact linear order whose lower rays `Iic a` are closed, the interval `(a, b]` is
locally compact, being locally closed, and in a locally compact preorder with closed order so is
`(a, b)`, being the closed interval `[a, b]` minus the closed sets `Iic a` and `Ici b`.

## Main declarations

* `TauCeti.locallyCompactSpace_Ioc`, `TauCeti.locallyCompactSpace_Ioo`: the intervals `(a, b]`
  and `(a, b)` are locally compact.
-/

public section

open Set

namespace TauCeti

/-- A half-open interval `(a, b]` of a locally compact linear order with closed lower rays
`Iic a` is locally compact, being locally closed. -/
instance locallyCompactSpace_Ioc {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [ClosedIicTopology α] [LocallyCompactSpace α] (a b : α) : LocallyCompactSpace (Ioc a b) :=
  isLocallyClosed_Ioc.locallyCompactSpace

/-- An open interval `(a, b)` of a locally compact preorder with closed order is locally compact,
being the closed interval `[a, b]` minus the closed sets `Iic a` and `Ici b`. -/
instance locallyCompactSpace_Ioo {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderClosedTopology α] [LocallyCompactSpace α] (a b : α) : LocallyCompactSpace (Ioo a b) := by
  have h : Ioo a b = Icc a b ∩ ((Iic a)ᶜ ∩ (Ici b)ᶜ) := by
    ext x
    simp only [mem_Ioo, mem_Icc, mem_inter_iff, mem_compl_iff, mem_Iic, mem_Ici,
      lt_iff_le_not_ge]
    tauto
  rw [h]
  exact (isClosed_Icc.isLocallyClosed.inter
    (isClosed_Iic.isOpen_compl.inter isClosed_Ici.isOpen_compl).isLocallyClosed).locallyCompactSpace

end TauCeti
