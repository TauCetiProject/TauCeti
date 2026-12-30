/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The inclusions of open and half-open cylinders in the closed cylinder

For a space `X` and an interval of an ordered space, `TauCeti.cylinderInclusion` is the inclusion
`X × (a, b) → X × [a, b]` of the open cylinder in the closed one. It is injective and continuous,
its range consists of the points whose second coordinate lies in `(a, b)`, and for `a < b` in a
densely ordered space with the order topology it has dense range
(`TauCeti.denseRange_cylinderInclusion`).

Likewise `TauCeti.cylinderInclusionIco` is the inclusion `X × [a, b) → X × [a, b]` of the half-open
cylinder without its upper end. Its range consists of the points whose second coordinate is not `b`
(`TauCeti.range_cylinderInclusionIco`), and it is an open embedding
(`TauCeti.isOpenEmbedding_cylinderInclusionIco`).
-/

public section

open Function Set Topology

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
    [OrderTopology α] [DenselyOrdered α] [TopologicalSpace X] {a b : α} (hab : a ≠ b) :
    DenseRange (cylinderInclusion : X × Ioo a b → X × Icc a b) :=
  denseRange_id.prodMap ((denseRange_inclusion_iff _).2 (closure_Ioo hab).symm.subset)

/-- The inclusion of the half-open cylinder `X × [a, b)` in the closed cylinder `X × [a, b]`. -/
def cylinderInclusionIco : X × Ico a b → X × Icc a b :=
  Prod.map id (inclusion Ico_subset_Icc_self)

/-- The inclusion of the half-open cylinder keeps both coordinates. -/
@[simp]
theorem cylinderInclusionIco_apply (x : X × Ico a b) :
    cylinderInclusionIco x = (x.1, inclusion Ico_subset_Icc_self x.2) :=
  (rfl)

/-- The image of the half-open cylinder consists of the points with second coordinate not `b`. -/
theorem range_cylinderInclusionIco {α : Type*} [PartialOrder α] {a b : α} :
    range (cylinderInclusionIco : X × Ico a b → X × Icc a b) = {p | (p.2 : α) ≠ b} := by
  ext ⟨x, y⟩
  simp only [cylinderInclusionIco, range_prodMap, range_inclusion, mem_prod, mem_ofPred_eq,
    range_id, mem_univ, true_and, mem_Ico]
  exact ⟨fun h ↦ h.2.ne, fun h ↦ ⟨y.property.1, y.property.2.lt_of_ne h⟩⟩

/-- The inclusion of the half-open cylinder in the closed cylinder is an open embedding. -/
theorem isOpenEmbedding_cylinderInclusionIco {α : Type*} [PartialOrder α] [TopologicalSpace α]
    [T1Space α] [TopologicalSpace X] {a b : α} :
    IsOpenEmbedding (cylinderInclusionIco : X × Ico a b → X × Icc a b) where
  toIsEmbedding := .prodMap .id (.inclusion _)
  isOpen_range := by
    rw [range_cylinderInclusionIco]
    exact isOpen_ne.preimage (by fun_prop : Continuous fun p : X × Icc a b ↦ (p.2 : α))

end TauCeti
