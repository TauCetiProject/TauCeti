/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.GroupAction.FiniteGeneration
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Finite generation of the group of a cocompact covering

Let `p : E → X` be the quotient of a space `E` by a covering action of a group `Γ`
(`IsQuotientCoveringMap p Γ`), with `X` Hausdorff. Then the action is properly discontinuous
(`IsQuotientCoveringMap.properlyDiscontinuousSMul`). If `X` is compact and `E` is connected, then
`Γ` is finitely generated (`IsQuotientCoveringMap.groupFG_of_compactSpace`), as is every group
acting properly discontinuously with compact orbit space on a connected, weakly locally compact
space (`ProperlyDiscontinuousSMul.groupFG_of_compactSpace`).

## Main results

* `IsQuotientCoveringMap.properlyDiscontinuousSMul`: a covering action with Hausdorff quotient is
  properly discontinuous.
* `IsQuotientCoveringMap.groupFG_of_compactSpace`: the group of a covering action with compact
  Hausdorff quotient on a connected space is finitely generated.
-/

public section

open Set Topology Pointwise

namespace IsQuotientCoveringMap

variable {E X Γ : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group Γ] [MulAction Γ E]
  {p : E → X}

/-- **A covering action with Hausdorff quotient is properly discontinuous.** -/
theorem properlyDiscontinuousSMul (hp : IsQuotientCoveringMap p Γ) [T2Space X] :
    ProperlyDiscontinuousSMul Γ E where
  finite_disjoint_inter_image {K L} hK hL := by
    have := hp.toContinuousConstSMul
    -- By compactness of `K × L` it suffices to find, for all `x` and `y`, neighbourhoods `A` of `x`
    -- and `B` of `y` such that `γ A` meets `B` for finitely many `γ`.
    have key : {γ : Γ | ∃ z ∈ K ×ˢ L, γ • z.1 = z.2}.Finite := by
      refine (hK.prod hL).induction_on (p := fun s ↦ {γ : Γ | ∃ z ∈ s, γ • z.1 = z.2}.Finite)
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

/-- **The group of a cocompact covering is finitely generated.** If `Γ` acts on a connected
space `E` by a covering action with compact Hausdorff quotient, then `Γ` is finitely generated. -/
theorem groupFG_of_compactSpace (hp : IsQuotientCoveringMap p Γ)
    [T2Space X] [CompactSpace X] [ConnectedSpace E] : Group.FG Γ := by
  have := hp.toContinuousConstSMul
  have := hp.properlyDiscontinuousSMul
  -- Every point has a compact neighbourhood, the image of one in `X` under a local inverse.
  have : WeaklyLocallyCompactSpace E := ⟨fun e ↦ by
    set φ := hp.isLocalHomeomorph.localInverseAt e
    have he : p e ∈ φ.source := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    obtain ⟨L, hL, hLφ, hLc⟩ := local_compact_nhds (φ.open_source.mem_nhds he)
    refine ⟨φ '' L, hLc.image_of_continuousOn (φ.continuousOn.mono hLφ), ?_⟩
    have h := φ.image_mem_nhds he hL
    rwa [hp.isLocalHomeomorph.localInverseAt_apply_self] at h⟩
  -- The orbit space is homeomorphic to `X`.
  have : CompactSpace (MulAction.orbitRel.Quotient Γ E) :=
    (hp.toIsQuotientMap.orbitRelQuotientHomeomorph fun _ _ ↦ hp.apply_eq_iff_mem_orbit).symm
      |>.compactSpace
  exact ProperlyDiscontinuousSMul.groupFG_of_compactSpace Γ E

end IsQuotientCoveringMap
