/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Compact coset spaces from compact translates

Let `Γ` be a subgroup of a group `G` with a topology. If the right `Γ`-translates of a compact set
`K` cover `G`, then `K` meets every orbit of the right action of `Γ` on `G`, whose orbit space is
`G ⧸ Γ`, so `G ⧸ Γ` is compact (`QuotientGroup.compactSpace_of_isCompact_mul_eq_univ`). This is
`TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact` for that action. No continuity of
the group operations, discreteness of `Γ` or local compactness of `G` is needed.
-/

public section

open Set
open scoped Pointwise

namespace QuotientGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- If the right `Γ`-translates of a compact set `K` cover `G`, then `G ⧸ Γ` is compact. -/
@[to_additive /-- If the `Γ`-translates of a compact set `K` cover `G`, then `G ⧸ Γ` is
compact. -/]
theorem compactSpace_of_isCompact_mul_eq_univ {Γ : Subgroup G} {K : Set G} (hK : IsCompact K)
    (hKΓ : K * (Γ : Set G) = univ) : CompactSpace (G ⧸ Γ) := by
  -- `G ⧸ Γ` is by definition the orbit space of the right action of `Γ`, that is of `Γ.op`.
  refine TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact (G := Γ.op) hK fun x ↦ ?_
  obtain ⟨k, hk, γ, hγ, rfl⟩ := hKΓ.ge (mem_univ x)
  refine ⟨⟨MulOpposite.op γ⁻¹, Subgroup.mem_op.2 (Γ.inv_mem hγ)⟩, ?_⟩
  rwa [Subgroup.mk_smul, op_smul_eq_mul, mul_inv_cancel_right]

end QuotientGroup
