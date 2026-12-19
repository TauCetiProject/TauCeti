/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.Topology.Algebra.GroupAction.Covering
import TauCeti.Topology.Algebra.GroupAction.Stabilizer
import TauCeti.Topology.Algebra.MulAction.Basic

/-!
# Intersections of closed subgroup orbits

Suppose a topological group acts continuously on a Hausdorff space and the
stabilizer of `x` is discrete. If two σ-compact subgroups have Baire orbits
through `x`, every compact part of their intersection meets only finitely
many orbits of the intersection subgroup. This also holds for any open
subgroup of the intersection.

In a locally compact Hausdorff space, closed orbits are Baire. If both
orbits are closed, each of the smaller orbits in the intersection is closed.

The orbit maps give small lifts in both groups. Local injectivity of the
ambient orbit map makes the lifts equal. This is the intersection step in
the construction of the least closed subgroup with closed orbit.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Theorem 2.4, pp. 18 and 21–22.
-/

public section

open Filter Set Topology TauCeti

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {H K L : Subgroup G} [SigmaCompactSpace H] [SigmaCompactSpace K] {x y : X}

/-- Inside a Baire orbit, elements near the identity move the base point
over a neighborhood in the orbit. -/
theorem image_smul_mem_nhdsWithin_orbit [BaireSpace (orbit H x)]
    {V : Set G} (hv : V ∈ 𝓝 (1 : G)) :
    (fun g : G ↦ g • x) '' (V ∩ H) ∈ 𝓝[orbit H x] x := by
  let z : orbit H x := ⟨x, mem_orbit_self x⟩
  have hv' : (Subtype.val : H → G) ⁻¹' V ∈ 𝓝 (1 : H) :=
    continuous_subtypeVal.continuousAt hv
  have hi := (isOpenMap_smul_of_sigmaCompact (G := H) z).image_mem_nhds hv'
  rw [one_smul] at hi
  rw [nhdsWithin_eq_map_subtypeVal (mem_orbit_self x), Filter.mem_map]
  apply mem_of_superset hi
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g.val, ⟨hg, g.property⟩, rfl⟩

variable [DiscreteTopology (stabilizer G x)]

section Baire

variable [BaireSpace (orbit H x)] [BaireSpace (orbit K x)]

/-- At a common point of two Baire orbits, the orbit under any
subgroup containing a relative identity neighborhood in the intersection
contains a relative neighborhood of that point. -/
theorem orbit_mem_nhdsWithin_inter
    (hL : (L : Set G) ∈ 𝓝[((H ⊓ K : Subgroup G) : Set G)] (1 : G))
    (hy : y ∈ orbit H x ∩ orbit K x) : orbit L y ∈ 𝓝[orbit H x ∩ orbit K x] y := by
  have := discreteTopology_stabilizer_of_mem_orbit (orbit_subgroup_subset H x hy.1)
  obtain ⟨V, hv, hi⟩ := isLocallyInjective_iff_nhds.mp
    (isLocallyInjective_smul_const (H := G) (y := y)) (1 : G)
  obtain ⟨W, hw, hl⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hL
  have : BaireSpace (orbit H y) := by
    rw [orbit_eq_iff.mpr hy.1]
    infer_instance
  have : BaireSpace (orbit K y) := by
    rw [orbit_eq_iff.mpr hy.2]
    infer_instance
  rw [← orbit_eq_iff.mpr hy.1, ← orbit_eq_iff.mpr hy.2]
  apply mem_of_superset (inter_mem_nhdsWithin_inter
    (image_smul_mem_nhdsWithin_orbit (H := H) (inter_mem hv hw))
    (image_smul_mem_nhdsWithin_orbit (H := K) hv))
  rintro z ⟨⟨g, ⟨⟨hgv, hgw⟩, hg⟩, rfl⟩, k, ⟨hkv, hk⟩, he⟩
  have heq := hi hkv hgv he
  subst k
  exact ⟨⟨g, hl ⟨hgw, hg, hk⟩⟩, rfl⟩

/-- Finitely many orbits cover any compact subset of the intersection whenever
the subgroup contains a relative identity neighborhood in the intersection. -/
theorem exists_finite_cover_orbit_inter
    (hL : (L : Set G) ∈ 𝓝[((H ⊓ K : Subgroup G) : Set G)] (1 : G))
    {S : Set X} (hc : IsCompact S) (hs : S ⊆ orbit H x ∩ orbit K x) :
    ∃ t : Finset X, (∀ z ∈ t, z ∈ S) ∧ S ⊆ ⋃ z ∈ t, orbit L z :=
  hc.elim_nhdsWithin_subcover (orbit L) fun _ hy ↦
    nhdsWithin_mono _ hs (orbit_mem_nhdsWithin_inter hL (hs hy))

end Baire

variable [LocallyCompactSpace X]

/-- An open subgroup of the intersection of two subgroups with closed
orbits also has closed orbit. -/
theorem isClosed_orbit_of_mem_nhdsWithin_inf (hH : IsClosed (orbit H x))
    (hK : IsClosed (orbit K x)) (hle : L ≤ H ⊓ K)
    (hL : (L : Set G) ∈ 𝓝[((H ⊓ K : Subgroup G) : Set G)] (1 : G)) : IsClosed (orbit L x) := by
  have hs : orbit L x ⊆ orbit H x ∩ orbit K x :=
    subset_inter (orbit_subgroup_mono (hle.trans inf_le_left) x)
      (orbit_subgroup_mono (hle.trans inf_le_right) x)
  apply isClosed_of_closure_subset
  intro y hy
  have hy' := closure_minimal hs (hH.inter hK) hy
  have : LocallyCompactSpace (orbit H x) := hH.isLocallyClosed.locallyCompactSpace
  have : LocallyCompactSpace (orbit K x) := hK.isLocallyClosed.locallyCompactSpace
  have hm := orbit_mem_nhdsWithin_inter hL hy'
  have := mem_closure_iff_nhdsWithin_neBot.mp hy
  obtain ⟨z, hz, hz'⟩ := Filter.nonempty_of_mem
    (inter_mem (nhdsWithin_mono y hs hm) self_mem_nhdsWithin)
  exact mem_orbit_trans (mem_orbit_symm.mp hz) hz'

/-- The intersection of two subgroups with closed orbits has closed orbit. -/
theorem isClosed_orbit_inf (hH : IsClosed (orbit H x)) (hK : IsClosed (orbit K x)) :
    IsClosed (orbit (H ⊓ K : Subgroup G) x) :=
  isClosed_orbit_of_mem_nhdsWithin_inf hH hK le_rfl self_mem_nhdsWithin

end MulAction
