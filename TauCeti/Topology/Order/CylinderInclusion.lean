/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The inclusion of an open cylinder in the closed cylinder

For a space `X` and an interval of an ordered space, `TauCeti.cylinderInclusion` is the inclusion
`X × (a, b) → X × [a, b]` of the open cylinder in the closed one. It is injective and continuous,
its range consists of the points whose second coordinate lies in `(a, b)`, and for `a < b` in a
densely ordered space with the order topology it has dense range
(`TauCeti.denseRange_cylinderInclusion`).
-/

public section

open Function Set

namespace TauCeti

variable {X α : Type*} [Preorder α] {a b : α}

/-- The inclusion of the open cylinder `X × (a, b)` in the closed cylinder `X × [a, b]`. -/
def cylinderInclusion : X × Ioo a b → X × Icc a b :=
  Prod.map id (inclusion Ioo_subset_Icc_self)

/-- The inclusion of the open cylinder keeps both coordinates. -/
@[simp]
theorem cylinderInclusion_apply (x : X × Ioo a b) :
    cylinderInclusion x = (x.1, inclusion Ioo_subset_Icc_self x.2) :=
  (rfl)

/-- The inclusion of the open cylinder in the closed cylinder is injective. -/
theorem cylinderInclusion_injective : Injective (cylinderInclusion : X × Ioo a b → X × Icc a b) :=
  injective_id.prodMap (inclusion_injective _)

/-- The image of the open cylinder consists of the points with second coordinate in `(a, b)`. -/
theorem range_cylinderInclusion :
    range (cylinderInclusion : X × Ioo a b → X × Icc a b) = {p | (p.2 : α) ∈ Ioo a b} := by
  simp [cylinderInclusion, range_prodMap, range_inclusion, univ_prod]

/-- The inclusion of the open cylinder in the closed cylinder is continuous. -/
theorem continuous_cylinderInclusion [TopologicalSpace X] [TopologicalSpace α] :
    Continuous (cylinderInclusion : X × Ioo a b → X × Icc a b) :=
  continuous_id.prodMap (continuous_inclusion Ioo_subset_Icc_self)

/-- The open cylinder is dense in the closed cylinder. -/
theorem denseRange_cylinderInclusion {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DenselyOrdered α] [TopologicalSpace X] {a b : α} (hab : a < b) :
    DenseRange (cylinderInclusion : X × Ioo a b → X × Icc a b) :=
  denseRange_id.prodMap ((denseRange_inclusion_iff _).2 (closure_Ioo hab.ne).symm.subset)

end TauCeti
