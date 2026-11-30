/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.DerivedSeries

/-!
# The closed derived series of a closed subgroup above `G^[m]`

Let `H` be a closed subgroup of a topological group `G` containing the `m`-th closed derived
subgroup `G^[m]`. Then the closed derived series of `G` lies, with a shift by `m`, in the closed
derived series of `H` computed in `H`: `G^[m + n] ≤ H^[n]` for every `n`
(`TauCeti.closedDerivedSeries_add_le`). The shift cannot be dropped: for `G = S₃` discrete and
`H = A₃ = G^[1]`, one has `H^[1] = ⊥` while `G^[1] = A₃`.

Consequently the `n`-step solvable quotient of `H` only depends on the image `H'` of `H` in the
`(m + n)`-step solvable quotient `G^{m+n} = G ⧸ G^[m + n]`: for `G` compact, the projection
`H → H'` induces an isomorphism of topological groups `H^n ≃ₜ* H'^n`
(`TauCeti.SolvableQuotient.subgroupMapEquiv`). For `G` an absolute Galois group `G_K` and `H` the
absolute Galois group of a finite separable extension `L` of `K`, read as an open subgroup of `G_K`
containing `G_K^[m]`, this identifies the `n`-step solvable quotient of `G_L` with the `n`-step
solvable quotient of the image of `G_L` in `G_K^{m+n}`; this is how the `m`-step solvable anabelian
theorems pass to finite extensions [Hyeon 2025, Lem. 2.3(2)].

## Main results

* `TauCeti.closedDerivedSeries_add_le`: `G^[m + n] ≤ H^[n]`, read in `G` through `H.subtype`.
* `TauCeti.closedDerivedSeries_subgroupOf_le`: the same inclusion, read in `H`.
* `TauCeti.SolvableQuotient.subgroupMapEquiv`: the isomorphism `H^n ≃ₜ* H'^n` for `G` compact.

## References

* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, Lem. 2.3.
-/

public section

namespace TauCeti

open Subgroup Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} (hH : IsClosed (H : Set G)) {m : ℕ} (hm : closedDerivedSeries G m ≤ H)

include hH hm

/-- **The closed derived series above a closed subgroup** [Hyeon 2025, Lem. 2.3(1)]. If a closed
subgroup `H` contains `G^[m]`, then `G^[m + n]` lies in the `n`-th closed derived subgroup of `H`,
computed in `H` and read in `G`. -/
theorem closedDerivedSeries_add_le (n : ℕ) :
    closedDerivedSeries G (m + n) ≤ (closedDerivedSeries H n).map H.subtype := by
  induction n with
  | zero => simpa [← MonoidHom.range_eq_map] using hm
  | succ n ih =>
    -- `H^[n + 1]` is closed in `H`, and `H` is closed in `G`, so its image in `G` is closed.
    have hclosed : IsClosed ((closedDerivedSeries H (n + 1)).map H.subtype : Set G) := by
      rw [coe_map]
      exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_closedDerivedSeries H _)
    rw [← add_assoc, closedDerivedSeries_succ]
    refine topologicalClosure_minimal _ ?_ hclosed
    calc ⁅closedDerivedSeries G (m + n), closedDerivedSeries G (m + n)⁆
        ≤ ⁅(closedDerivedSeries H n).map H.subtype, (closedDerivedSeries H n).map H.subtype⁆ :=
          commutator_mono ih ih
      _ = ⁅closedDerivedSeries H n, closedDerivedSeries H n⁆.map H.subtype :=
          (map_commutator _ _ _).symm
      _ ≤ (closedDerivedSeries H (n + 1)).map H.subtype :=
          map_mono (commutator_closedDerivedSeries_le H n)

/-- If a closed subgroup `H` contains `G^[m]`, then the elements of `H` lying in `G^[m + n]` lie in
the `n`-th closed derived subgroup of `H`. -/
theorem closedDerivedSeries_subgroupOf_le (n : ℕ) :
    (closedDerivedSeries G (m + n)).subgroupOf H ≤ closedDerivedSeries H n := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := closedDerivedSeries_add_le hH hm n (mem_subgroupOf.mp hx)
  rwa [← Subtype.ext hyx]

namespace SolvableQuotient

variable [CompactSpace G]

/-- For a closed subgroup `H` of a compact group `G` containing `G^[m]`, with image `H'` in the
solvable quotient `G^{m+n}`, the projection `H → H'` induces an isomorphism of topological groups
`H^n ≃ₜ* H'^n` [Hyeon 2025, Lem. 2.3(1)]. -/
noncomputable def subgroupMapEquiv (n : ℕ) :
    SolvableQuotient H n ≃ₜ*
      SolvableQuotient (H.map (QuotientGroup.mk' (closedDerivedSeries G (m + n)))) n :=
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  -- The projection `H → H'` is a continuous surjection from a compact group onto a Hausdorff
  -- group, hence a quotient map, and its kernel `G^[m + n] ∩ H` lies in `H^[n]`.
  have hcont : Continuous ((QuotientGroup.mk' (closedDerivedSeries G (m + n))).subgroupMap H) :=
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _
  mapEquivOfKerLE _ (hcont.isClosedMap.isQuotientMap hcont (MonoidHom.subgroupMap_surjective _ _))
    (by
      rw [ker_subgroupMap, QuotientGroup.ker_mk']
      exact closedDerivedSeries_subgroupOf_le hH hm n)

/-- `subgroupMapEquiv hH hm n` sends the class of `x : H` to the class of its image in `H'`. -/
@[simp]
theorem subgroupMapEquiv_mk (n : ℕ) (x : H) :
    subgroupMapEquiv hH hm n (x : SolvableQuotient H n) =
      ((QuotientGroup.mk' (closedDerivedSeries G (m + n))).subgroupMap H x :
        SolvableQuotient (H.map (QuotientGroup.mk' (closedDerivedSeries G (m + n)))) n) :=
  mapEquivOfKerLE_mk _ _ _ x

/-- The inverse of `subgroupMapEquiv hH hm n` sends the class of the image of `x : H` in `H'` to
the class of `x`. -/
@[simp]
theorem subgroupMapEquiv_symm_mk (n : ℕ) (x : H) :
    (subgroupMapEquiv hH hm n).symm
        ((QuotientGroup.mk' (closedDerivedSeries G (m + n))).subgroupMap H x :
          SolvableQuotient (H.map (QuotientGroup.mk' (closedDerivedSeries G (m + n)))) n) =
      (x : SolvableQuotient H n) :=
  mapEquivOfKerLE_symm_mk _ _ _ x

end SolvableQuotient

end TauCeti
