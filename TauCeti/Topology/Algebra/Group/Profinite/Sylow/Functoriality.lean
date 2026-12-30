/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Containment

/-!
# Images of Sylow pro-`p` subgroups under continuous surjections

A continuous surjective group homomorphism from a compact source onto a Hausdorff target carries
a Sylow pro-`p` subgroup onto a Sylow pro-`p` subgroup. For each open normal subgroup of the
target, pull it back to the source. The induced map between the two quotients is surjective, so
the index of the image divides the original prime-to-`p` index. Compactness of the source and
separation of the target enter only to see that the image is closed: it is a continuous image of
a closed, hence compact, set.

This is the profinite counterpart of the finite-group fact that a surjective homomorphism carries
a Sylow subgroup onto a Sylow subgroup. Unlike invariance under a topological isomorphism, proved
in `TauCeti.Topology.Algebra.Group.Profinite.Sylow.Basic`, it must account for the kernel of the
homomorphism.

## Main results

* `TauCeti.IsProPSylow.map_of_surjective`: the image of a Sylow pro-`p` subgroup under a
  continuous surjective homomorphism with compact source and Hausdorff target is Sylow pro-`p`.
* `TauCeti.IsProPSylow.subgroupOf_map`: for `P ≤ S` with `S` compact, a continuous homomorphism
  carries a Sylow pro-`p` subgroup `P` of `S` to one of the image of `S`.
* `TauCeti.IsProPSylow.map_maximalProPQuotient_mk_eq_top`: a Sylow pro-`p` subgroup of a profinite
  group maps onto the maximal pro-`p` quotient.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.3.
-/

public section

namespace TauCeti

universe u v

variable {p : ℕ}
variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
variable {H : Type v} [Group H] [TopologicalSpace H] [T2Space H]
variable {P : Subgroup G}

namespace IsProPSylow

/-- **Surjective functoriality of Sylow pro-`p` subgroups.** The image of a Sylow pro-`p`
subgroup under a continuous surjective homomorphism from a group with a compact topology to a
group with a Hausdorff topology is again Sylow pro-`p`. -/
theorem map_of_surjective (hP : IsProPSylow p P) (f : G →* H) (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsProPSylow p (P.map f) := by
  refine isProPSylow_iff.mpr ⟨?_, ?_, fun U hpU ↦ ?_⟩
  · rw [Subgroup.coe_map]
    exact (hP.isClosed.isCompact.image hf).isClosed
  · exact hP.isProP.of_surjective (f.subgroupMap P)
      (continuous_induced_rng.mpr (hf.comp continuous_subtypeVal))
      (f.subgroupMap_surjective P)
  · let V := OpenNormalSubgroup.comap U f hf
    let _ : V.toSubgroup.Normal := V.isNormal'
    have hVU : V.toSubgroup ≤ U.toSubgroup.comap f := by simp [V]
    let q : G ⧸ V.toSubgroup →* H ⧸ U.toSubgroup :=
      QuotientGroup.map V.toSubgroup U.toSubgroup f hVU
    have hqsurj : Function.Surjective q :=
      QuotientGroup.map_surjective_of_surjective V.toSubgroup U.toSubgroup f
        ((QuotientGroup.mk'_surjective U.toSubgroup).comp hsurj) hVU
    rw [← Subgroup.map_quotientGroupMap_map_mk' P f hVU] at hpU
    exact hP.not_dvd_index V (hpU.trans ((P.map (QuotientGroup.mk' V.toSubgroup)).index_map_dvd
      hqsurj))

omit [CompactSpace G] in
/-- If `P` is Sylow pro-`p` in a compact subgroup `S`, then `f(P)` is Sylow pro-`p` in `f(S)`.
The ambient homomorphism need not be surjective. -/
theorem subgroupOf_map {S : Subgroup G} [CompactSpace S] (hP : IsProPSylow p (P.subgroupOf S))
    (hle : P ≤ S) (f : G →* H) (hf : Continuous f) :
    IsProPSylow p ((P.map f).subgroupOf (S.map f)) := by
  have himage : (P.subgroupOf S).map (f.subgroupMap S) = (P.map f).subgroupOf (S.map f) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨⟨y, hle hy⟩, hy, Subtype.ext he⟩
  rw [← himage]
  exact hP.map_of_surjective _ (continuous_induced_rng.mpr (hf.comp continuous_subtypeVal))
    (f.subgroupMap_surjective S)

/-- A Sylow pro-`p` subgroup of a profinite group maps onto the maximal pro-`p` quotient: its image
is a Sylow pro-`p` subgroup of a pro-`p` group. -/
theorem map_maximalProPQuotient_mk_eq_top [Fact p.Prime] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] (hP : IsProPSylow p P) :
    P.map (maximalProPQuotient.mk p G) = ⊤ :=
  (hP.map_of_surjective _ (maximalProPQuotient.continuous_mk p G)
    (maximalProPQuotient.mk_surjective p G)).eq_top isProP_maximalProPQuotient

end IsProPSylow

end TauCeti
