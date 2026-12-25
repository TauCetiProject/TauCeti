/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Finite generation of the group of a cocompact covering

Let `p : E → X` be the quotient of a space `E` by a covering action of a group `Γ`
(`IsQuotientCoveringMap p Γ`), with `X` Hausdorff. Only finitely many `γ : Γ` move a given compact
subset of `E` to a set meeting it (`IsQuotientCoveringMap.finite_setOf_smul_inter_nonempty`). If `X`
is compact and `E` is connected, then `Γ` is finitely generated
(`IsQuotientCoveringMap.groupFG_of_compactSpace`): some compact set `K` has an interior whose
translates cover `E`, and the finitely many `γ` with `γ K ∩ K ≠ ∅` generate `Γ`.

Applied to the universal cover, this shows that the fundamental group of a compact connected
manifold, and more generally of every compact Hausdorff space with a universal cover, is finitely
generated (`TauCeti.UniversalCover.fg_fundamentalGroup_of_compactSpace`).

## Main results

* `IsQuotientCoveringMap.finite_setOf_smul_inter_nonempty`: a compact set meets only finitely many
  of its translates.
* `IsQuotientCoveringMap.groupFG_of_compactSpace`: the group of a covering action with compact
  Hausdorff quotient on a connected space is finitely generated.
* `TauCeti.UniversalCover.fg_fundamentalGroup_of_compactSpace`: the corresponding statement for
  fundamental groups.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.8, Theorem 8.10 (generators of a group acting with an open set of representatives).
-/

public section

open Set Topology Pointwise

namespace IsQuotientCoveringMap

variable {E X Γ : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group Γ] [MulAction Γ E]
  {p : E → X}

/-- **A compact set meets only finitely many of its translates** under a covering action with
Hausdorff quotient. -/
theorem finite_setOf_smul_inter_nonempty (hp : IsQuotientCoveringMap p Γ)
    [T2Space X] {K : Set E} (hK : IsCompact K) :
    {γ : Γ | ((γ • K) ∩ K).Nonempty}.Finite := by
  have := hp.toContinuousConstSMul
  -- By compactness of `K × K` it suffices to find, for all `x` and `y`, neighbourhoods `A` of `x`
  -- and `B` of `y` such that `γ A` meets `B` for finitely many `γ`.
  have key : {γ : Γ | ∃ z ∈ K ×ˢ K, γ • z.1 = z.2}.Finite := by
    refine (hK.prod hK).induction_on (p := fun s ↦ {γ : Γ | ∃ z ∈ s, γ • z.1 = z.2}.Finite)
      (by simp) (fun s t hst ht ↦ ht.subset fun γ ⟨z, hz, h⟩ ↦ ⟨z, hst hz, h⟩)
      (fun s t hs ht ↦ (hs.union ht).subset ?_) ?_
    · rintro γ ⟨z, hz | hz, h⟩
      exacts [Or.inl ⟨z, hz, h⟩, Or.inr ⟨z, hz, h⟩]
    rintro ⟨x, y⟩ -
    by_cases hxy : p x = p y
    · obtain ⟨δ, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hxy.symm
      obtain ⟨N, hN, hdisj⟩ := hp.disjoint x
      refine ⟨N ×ˢ (δ • N), mem_nhdsWithin_of_mem_nhds
        (prod_mem_nhds hN (smul_mem_nhds_smul δ hN)), (finite_singleton δ).subset ?_⟩
      rintro γ ⟨⟨a, _⟩, ⟨ha, b, hb, rfl⟩, h⟩
      refine (inv_mul_eq_one.1 (hdisj (δ⁻¹ * γ) ⟨b, ⟨a, ha, ?_⟩, hb⟩)).symm
      simpa [mul_smul, inv_smul_eq_iff] using h
    · obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hxy
      refine ⟨(p ⁻¹' A) ×ˢ (p ⁻¹' B), mem_nhdsWithin_of_mem_nhds (prod_mem_nhds
        ((hA.preimage hp.continuous).mem_nhds hxA) ((hB.preimage hp.continuous).mem_nhds hyB)),
        finite_empty.subset ?_⟩
      rintro γ ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩
      have hab : p a = p b := (hp.map_smul γ).symm.trans (congrArg p h)
      exact disjoint_left.1 hAB ha (by simpa [hab] using hb)
  refine key.subset ?_
  rintro γ ⟨_, ⟨a, ha, rfl⟩, h⟩
  exact ⟨(a, γ • a), ⟨ha, h⟩, rfl⟩

/-- The total space of a covering action with compact Hausdorff quotient has a compact subset whose
interior meets every orbit. -/
private theorem exists_isCompact_forall_mem_interior (hp : IsQuotientCoveringMap p Γ) [T2Space X]
    [CompactSpace X] : ∃ K : Set E, IsCompact K ∧ ∀ x, ∃ e ∈ interior K, p e = x := by
  -- Every point has a compact neighbourhood, the image of one in `X` under a local inverse.
  have hloc (e : E) : ∃ N : Set E, IsCompact N ∧ N ∈ 𝓝 e := by
    set φ := hp.isLocalHomeomorph.localInverseAt e
    have he : p e ∈ φ.source := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    obtain ⟨L, hL, hLφ, hLc⟩ := local_compact_nhds (φ.open_source.mem_nhds he)
    refine ⟨φ '' L, hLc.image_of_continuousOn (φ.continuousOn.mono hLφ), ?_⟩
    have h := φ.image_mem_nhds he hL
    rwa [hp.isLocalHomeomorph.localInverseAt_apply_self] at h
  choose N hN hxN using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun e ↦ p '' interior (N e))
    (fun e ↦ hp.isOpenQuotientMap.isOpenMap _ isOpen_interior) fun x _ ↦ by
      obtain ⟨e, rfl⟩ := hp.surjective x
      exact mem_iUnion.2 ⟨e, mem_image_of_mem p (mem_interior_iff_mem_nhds.2 (hxN e))⟩
  refine ⟨⋃ e ∈ t, N e, t.isCompact_biUnion fun e _ ↦ hN e, fun x ↦ ?_⟩
  obtain ⟨e, het, a, ha, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact ⟨a, interior_mono (subset_biUnion_of_mem (u := N) het) ha, rfl⟩

/-- **The group of a cocompact covering is finitely generated.** If `Γ` acts on a connected
space `E` by a covering action with compact Hausdorff quotient, then `Γ` is generated by the
finitely many elements `γ` with `γ K ∩ K ≠ ∅`, for a compact set `K` whose interior meets every
orbit. -/
theorem groupFG_of_compactSpace (hp : IsQuotientCoveringMap p Γ)
    [T2Space X] [CompactSpace X] [ConnectedSpace E] : Group.FG Γ := by
  have := hp.toContinuousConstSMul
  obtain ⟨K, hK, hKX⟩ := hp.exists_isCompact_forall_mem_interior
  set U := interior K
  have hU : IsOpen U := isOpen_interior
  set S : Set Γ := {γ | ((γ • K) ∩ K).Nonempty}
  set H := Subgroup.closure S
  -- If `e` lies in the translates of `U` by `γ ∈ H` and by `δ`, then `γ⁻¹ δ ∈ S`, so `δ ∈ H`.
  have key {γ δ : Γ} {e : E} (hγ : γ ∈ H) (h₁ : e ∈ γ • U) (h₂ : e ∈ δ • U) : δ ∈ H := by
    have h : γ⁻¹ * δ ∈ S := by
      refine ⟨γ⁻¹ • e, ?_, interior_subset (mem_smul_set_iff_inv_smul_mem.1 h₁)⟩
      rw [mul_smul]
      exact smul_mem_smul_set (smul_set_mono interior_subset h₂)
    simpa using mul_mem hγ (Subgroup.subset_closure h)
  have hcov (e : E) : ∃ γ : Γ, e ∈ γ • U := by
    obtain ⟨a, ha, h⟩ := hKX (p e)
    obtain ⟨γ, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 h.symm
    exact ⟨γ, smul_mem_smul_set ha⟩
  -- The translates of `U` by `H` therefore form an open and closed set.
  have hA : IsClopen (⋃ γ ∈ H, γ • U) := by
    refine ⟨?_, isOpen_biUnion fun γ _ ↦ hU.smul γ⟩
    rw [← isOpen_compl_iff]
    convert isOpen_biUnion (s := (H : Set Γ)ᶜ) fun δ _ ↦ hU.smul δ using 1
    ext e
    simp only [mem_compl_iff, mem_iUnion, not_exists, SetLike.mem_coe]
    refine ⟨fun h ↦ ?_, fun ⟨δ, hδ, heδ⟩ γ hγ heγ ↦ hδ (key hγ heγ heδ)⟩
    obtain ⟨δ, hδ⟩ := hcov e
    exact ⟨δ, fun h' ↦ h δ h' hδ, hδ⟩
  obtain ⟨u, hu, -⟩ := hKX (p (Classical.arbitrary E))
  have huniv := hA.eq_univ ⟨u, mem_iUnion₂.2 ⟨1, H.one_mem, by rwa [one_smul]⟩⟩
  refine Group.fg_iff.2 ⟨S, eq_top_iff.2 fun δ _ ↦ ?_, hp.finite_setOf_smul_inter_nonempty hK⟩
  obtain ⟨γ, hγ, h⟩ := mem_iUnion₂.1 (huniv ▸ mem_univ (δ • u))
  exact key hγ h (smul_mem_smul_set hu)

end IsQuotientCoveringMap

namespace TauCeti.UniversalCover

/-- **The fundamental group of a compact Hausdorff space is finitely generated**, if the space is
path-connected, locally path-connected and semilocally simply connected, such as a compact connected
manifold. -/
theorem fg_fundamentalGroup_of_compactSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) : Group.FG (FundamentalGroup X x₀) :=
  (isQuotientCoveringMap (x₀ := x₀)).groupFG_of_compactSpace

end TauCeti.UniversalCover
