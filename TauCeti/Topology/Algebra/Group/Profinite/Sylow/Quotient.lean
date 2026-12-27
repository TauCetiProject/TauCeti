/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Functoriality

/-!
# Cohomological dimension after removing a pro-p kernel

A continuous surjection of profinite groups with pro-`q` kernel identifies each
Sylow pro-`p` subgroup with its image when `p ≠ q`. Comparing the two Sylow
subgroups gives equality of the `p`-cohomological dimensions, including infinite
dimension. The quotient by a closed normal pro-`q` subgroup is a special case.

This is the comparison in DiamondEtaleCohomology C8.35.
-/

public section

namespace TauCeti

universe u

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {P : Subgroup G}

/-- A continuous surjection of profinite groups with pro-`q` kernel preserves the
`p`-cohomological dimension when `p ≠ q`. The intersection of the kernel with a
Sylow pro-`p` subgroup is both pro-`p` and pro-`q`, hence trivial. -/
theorem cohomologicalDimensionAt_eq_of_isProP_ker {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (f : G →* H) (hf : Continuous f) (hs : Function.Surjective f)
    (hk : IsProP q f.ker) (hpq : p ≠ q) :
    cohomologicalDimensionAt.{u} p G = cohomologicalDimensionAt.{u} p H := by
  obtain ⟨S, hS⟩ := exists_isProPSylow p G
  have hK : IsClosed (f.ker : Set G) := isClosed_eq hf continuous_const
  have hI : IsClosed (↑(S ⊓ f.ker) : Set G) := hS.isClosed.inter hK
  let _ : CompactSpace (S ⊓ f.ker : Subgroup G) := isCompact_iff_compactSpace.mp hI.isCompact
  have hsub := (hS.isProP.mono inf_le_left).subsingleton_of_ne (hk.mono inf_le_right) hpq
  have hi : Function.Injective (f.subgroupMap S) := by
    refine (injective_iff_map_eq_one _).mpr fun x hx ↦ Subtype.ext ?_
    let y : (S ⊓ f.ker : Subgroup G) := ⟨x, x.property, congrArg Subtype.val hx⟩
    exact congrArg (fun z : (S ⊓ f.ker : Subgroup G) ↦ (z : G)) (hsub.elim y 1)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  have hc : Continuous (f.subgroupMap S) :=
    continuous_induced_rng.mpr (hf.comp continuous_subtypeVal)
  let e := ContinuousMulEquiv.ofBijectiveOfCompact _ hc ⟨hi, f.subgroupMap_surjective S⟩
  exact hS.cohomologicalDimensionAt_eq.trans
    ((cohomologicalDimensionAt_congr e).trans
      (hS.map_of_surjective f hf hs).cohomologicalDimensionAt_eq.symm)

/-- Quotienting by a closed normal pro-`q` subgroup preserves `cd_p` for `p ≠ q`,
including when the dimension is infinite. -/
theorem cohomologicalDimensionAt_eq_quotient_of_isProP [P.Normal]
    (hP : IsClosed (P : Set G)) (h : IsProP q P) (hpq : p ≠ q) :
    cohomologicalDimensionAt.{u} p G = cohomologicalDimensionAt.{u} p (G ⧸ P) := by
  exact cohomologicalDimensionAt_eq_of_isProP_ker (QuotientGroup.mk' P)
    QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective P)
    (by rw [QuotientGroup.ker_mk']; exact h) hpq

end TauCeti
