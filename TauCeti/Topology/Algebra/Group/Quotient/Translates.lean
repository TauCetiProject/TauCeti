/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Compact coset spaces from compact translates

Let `Γ` be a subgroup of a topological group `G`. If the left `Γ`-translates of a compact set `C`
cover `G`, then `C⁻¹` meets every left coset of `Γ`, so `G ⧸ Γ` is the image of the compact set
`C⁻¹` under the continuous projection and is compact
(`Subgroup.compactSpace_quotient_of_isCompact_mul_eq_univ`). No discreteness of `Γ` or local
compactness of `G` is needed.
-/

public section

open Set
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If the left `Γ`-translates of a compact set `C` cover `G`, then `G ⧸ Γ` is compact: it is the
image of `C⁻¹`. -/
theorem compactSpace_quotient_of_isCompact_mul_eq_univ (Γ : Subgroup G) {C : Set G}
    (hC : IsCompact C) (hΓC : (Γ : Set G) * C = univ) : CompactSpace (G ⧸ Γ) := by
  have hCΓ : C⁻¹ * (Γ : Set G) = univ := by
    have hinv := congrArg (fun S : Set G ↦ S⁻¹) hΓC
    simpa only [mul_inv_rev, inv_coe_set, inv_univ] using hinv
  have himage := QuotientGroup.image_mk_eq_univ_iff.mpr hCΓ
  exact isCompact_univ_iff.mp (himage ▸ hC.inv.image QuotientGroup.continuous_mk)

end Subgroup
