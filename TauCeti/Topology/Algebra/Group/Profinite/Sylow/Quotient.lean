/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Order
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Containment
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Functoriality

/-!
# `p`-cohomological dimension and kernels of order prime to `p`

A continuous surjection of profinite groups preserves `p`-cohomological dimension
if the exponent of `p` in the supernatural order of its kernel is zero.
In particular, one can quotient by a closed normal pro-`q` subgroup for `p ≠ q`.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, Proposition 21.16,
  first paragraph of the proof, p. 126.
-/

public section

namespace TauCeti

universe u

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {P : Subgroup G}

/-- A continuous surjection between profinite groups preserves `p`-cohomological
dimension, including infinite dimension, when the kernel has order prime to `p`. -/
theorem _root_.MonoidHom.cohomologicalDimensionAt_eq_of_profiniteOrder_ker_apply_eq_zero
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TotallyDisconnectedSpace H] (f : G →* H) (hf : Continuous f) (hs : Function.Surjective f)
    (hk : profiniteOrder f.ker ⟨p, Fact.out⟩ = 0) :
    cohomologicalDimensionAt.{u} p G = cohomologicalDimensionAt.{u} p H := by
  let _ : CompactSpace H := hs.compactSpace hf
  obtain ⟨S, hS⟩ := exists_isProPSylow p G
  have hK : IsClosed (f.ker : Set G) := isClosed_eq hf continuous_const
  let _ : CompactSpace f.ker := isCompact_iff_compactSpace.mp hK.isCompact
  have hi : Function.Injective (f.subgroupMap S) := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.ker_subgroupMap, Subgroup.subgroupOf_eq_bot]
    have hI : IsProP p (S.subgroupOf f.ker) := by
      rw [← Subgroup.inf_subgroupOf_right, Subgroup.isProP_subgroupOf_iff inf_le_right]
      exact hS.isProP.mono inf_le_left
    have hbot := (isProPSylow_bot_iff (G := f.ker) ⟨p, Fact.out⟩).mpr hk
    exact (Subgroup.subgroupOf_eq_bot.mp (hbot.eq_of_le hI bot_le).symm).symm
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  have hc : Continuous (f.subgroupMap S) :=
    continuous_induced_rng.mpr (hf.comp continuous_subtypeVal)
  let e := ContinuousMulEquiv.ofBijectiveOfCompact _ hc ⟨hi, f.subgroupMap_surjective S⟩
  exact hS.cohomologicalDimensionAt_eq.trans
    ((cohomologicalDimensionAt_congr e).trans
      (hS.map_of_surjective f hf hs).cohomologicalDimensionAt_eq.symm)

/-- Quotienting by a closed normal subgroup of order prime to `p` preserves
`p`-cohomological dimension. -/
theorem cohomologicalDimensionAt_eq_quotient_of_profiniteOrder_apply_eq_zero [P.Normal]
    (hP : IsClosed (P : Set G)) (h : profiniteOrder P ⟨p, Fact.out⟩ = 0) :
    cohomologicalDimensionAt.{u} p G = cohomologicalDimensionAt.{u} p (G ⧸ P) := by
  exact (QuotientGroup.mk' P).cohomologicalDimensionAt_eq_of_profiniteOrder_ker_apply_eq_zero
    QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective P)
    (by rw [QuotientGroup.ker_mk']; exact h)

/-- Quotienting by a closed normal pro-`q` subgroup preserves `cd_p` for `p ≠ q`,
including when the dimension is infinite. -/
theorem cohomologicalDimensionAt_eq_quotient_of_isProP [P.Normal]
    (hP : IsClosed (P : Set G)) (h : IsProP q P) (hpq : p ≠ q) :
    cohomologicalDimensionAt.{u} p G = cohomologicalDimensionAt.{u} p (G ⧸ P) := by
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  exact cohomologicalDimensionAt_eq_quotient_of_profiniteOrder_apply_eq_zero hP
    (isProP_iff_profiniteOrder_apply_eq_zero.mp h ⟨p, Fact.out⟩ hpq)

end TauCeti
