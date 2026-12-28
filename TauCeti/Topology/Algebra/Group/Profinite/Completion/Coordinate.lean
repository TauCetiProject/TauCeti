/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Completion
import TauCeti.Topology.Algebra.Group.DirectedIntersection
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Finite images of kernels of profinite completion maps

For a nonempty downward directed family of finite-index normal subgroups of a group `G`, consider
the kernel of the comparison from the profinite completion of `G` to the completion relative to
that family. Its projection to any finite quotient is the intersection of the images of the
family members. This allows centrality of the kernel to be checked entirely in finite groups,
even when the kernel meets the canonical image of `G` trivially.
-/

public section

namespace TauCeti.ProfiniteCompletion

variable {G : Type*} [Group G]

/-- Every coordinate of the profinite completion maps onto its finite quotient. -/
theorem coordinateHom_surjective (H : FiniteIndexNormalSubgroup G) :
    Function.Surjective (coordinateHom G H) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨_, coordinateHom_etaFn G H g⟩

/-- A subgroup of a profinite completion is central precisely when its image in each finite
quotient of the original group is central. -/
theorem le_center_iff_map_coordinateHom
    {S : Subgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))} :
    S ≤ Subgroup.center _ ↔ ∀ H : FiniteIndexNormalSubgroup G,
      S.map (coordinateHom G H) ≤ Subgroup.center _ := by
  refine ⟨fun h H ↦ (Subgroup.map_mono h).trans
    (Subgroup.map_center_le_center (coordinateHom_surjective H)), fun h x hx ↦ ?_⟩
  refine Subgroup.mem_center_iff.2 fun y ↦ ProfiniteGrp.limit_ext _ _ _ fun H ↦ ?_
  rw [← coordinateHom_apply G H, ← coordinateHom_apply G H, map_mul, map_mul]
  exact Subgroup.mem_center_iff.1 (h H (Subgroup.mem_map_of_mem _ hx)) _

/-- The image of the kernel of the `N`-coordinate in the quotient by `H` is the image of `N`. -/
@[simp]
theorem map_ker_coordinateHom (N H : FiniteIndexNormalSubgroup G) :
    (coordinateHom G N).ker.map (coordinateHom G H) =
      N.toSubgroup.map (QuotientGroup.mk' H.toSubgroup) := by
  let : TopologicalSpace (G ⧸ H.toSubgroup) := ⊥
  have : DiscreteTopology (G ⧸ H.toSubgroup) := ⟨rfl⟩
  have comp : (coordinateHom G H).comp
      (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom =
      QuotientGroup.mk' H.toSubgroup := MonoidHom.ext (coordinateHom_etaFn G H)
  rw [← topologicalClosure_map_eta, MonoidHom.map_topologicalClosure _
    (continuous_coordinateHom G H) _ (Subgroup.isClosed_topologicalClosure _).isCompact,
    Subgroup.map_map, comp, (isClosed_discrete _).subgroup_topologicalClosure_eq]

/-- In any finite quotient, the image of the comparison kernel for a nonempty downward
directed family is the intersection of the images of its members. -/
theorem map_familyKernel_coordinateHom {𝒩 : Set (FiniteIndexNormalSubgroup G)}
    (hne : 𝒩.Nonempty) (hdir : DirectedOn (· ≥ ·) 𝒩) (H : FiniteIndexNormalSubgroup G) :
    (familyKernel G 𝒩).map (coordinateHom G H) =
      ⨅ N ∈ 𝒩, N.toSubgroup.map (QuotientGroup.mk' H.toSubgroup) := by
  have : Nonempty 𝒩 := hne.to_subtype
  let : TopologicalSpace (G ⧸ H.toSubgroup) := ⊥
  have : DiscreteTopology (G ⧸ H.toSubgroup) := ⟨rfl⟩
  have hd : Directed (· ≥ ·) fun N : 𝒩 ↦ (coordinateHom G N).ker :=
    hdir.directed_val.mono_comp (g := fun N ↦ (coordinateHom G N).ker) (· ≥ ·)
      (fun _ _ h ↦ ker_coordinateHom_mono G h)
  have hker : familyKernel G 𝒩 = ⨅ N : 𝒩, (coordinateHom G N).ker := by
    ext
    simp only [mem_familyKernel_iff, Subgroup.mem_iInf, Subtype.forall, MonoidHom.mem_ker]
  rw [hker,
    MonoidHom.map_iInf_of_isClosed _ (continuous_coordinateHom G H) _
      (fun N : 𝒩 ↦ isClosed_ker_coordinateHom G N) hd]
  simp only [map_ker_coordinateHom, iInf_subtype]

end TauCeti.ProfiniteCompletion
