/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Topology.ClusterSet.Fiber

/-!
# Extending homeomorphisms over totally disconnected fibers

`Homeomorph.exists_extend_of_totallyDisconnected_fibers` extends a homeomorphism between dense
subsets of compact Hausdorff spaces that commutes with projections to a common Hausdorff base.
The two extensions use preconnected approach regions at omitted points and totally disconnected
fibers at the corresponding projected values. `Continuous.ext_on` gives the inverse identities
on the ambient spaces.
-/

public section

open Set

universe u v w

variable {X : Type u} {Y : Type v} {B : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] {U : Set X} {V : Set Y}

/-- A homeomorphism `e : U ≃ₜ V` between dense subsets of compact Hausdorff spaces extends
if it commutes with continuous projections `p` and `q` to a common Hausdorff base, in the sense
that `q (e x).val = p x.val`. The approach regions at points outside `U` and `V` must be
choosable preconnected, the fibers of `p` over `q '' Vᶜ` totally disconnected, and the fibers of
`q` over `p '' Uᶜ` totally disconnected. The extension `E` satisfies `q ∘ E = p`. -/
theorem Homeomorph.exists_extend_of_totallyDisconnected_fibers [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] [T2Space B] (e : U ≃ₜ V) (hU : Dense U) (hV : Dense V)
    {p : X → B} {q : Y → B} (hp : Continuous p) (hq : Continuous q)
    (hpFiber : ∀ b ∈ q '' Vᶜ, IsTotallyDisconnected (p ⁻¹' {b}))
    (hqFiber : ∀ b ∈ p '' Uᶜ, IsTotallyDisconnected (q ⁻¹' {b}))
    (hrel : ∀ x : U, q (e x).val = p x.val)
    (hUApproach : ∀ x ∉ U, TauCeti.IsPreconnectedApproachAt U x)
    (hVApproach : ∀ y ∉ V, TauCeti.IsPreconnectedApproachAt V y) :
    ∃ E : X ≃ₜ Y, (∀ x : U, E x.val = (e x).val) ∧ q ∘ E = p := by
  have hrel' (y : V) : p (e.symm y).val = q y.val := by
    rw [← hrel (e.symm y), e.apply_symm_apply]
  have hf : Continuous (Subtype.val ∘ e) := continuous_subtypeVal.comp e.continuous
  have hg : Continuous (Subtype.val ∘ e.symm) := continuous_subtypeVal.comp e.symm.continuous
  let F := hU.extend (Subtype.val ∘ e)
  let G := hV.extend (Subtype.val ∘ e.symm)
  obtain ⟨hF, hFq⟩ := hU.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers
    hf isClosed_closure.isCompact hq hp hrel (fun x hx ↦ hqFiber (p x) (mem_image_of_mem p hx))
    hUApproach
  obtain ⟨hG, _⟩ := hV.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers
    hg isClosed_closure.isCompact hp hq hrel' (fun y hy ↦ hpFiber (q y) (mem_image_of_mem q hy))
    hVApproach
  have hFOn (x : U) : F x.val = (e x).val := by
    simpa only [F, Function.comp_apply] using hU.extend_eq hf x
  have hGOn (y : V) : G y.val = (e.symm y).val := by
    simpa only [G, Function.comp_apply] using hV.extend_eq hg y
  have hGF : G ∘ F = id := Continuous.ext_on hU (hG.comp hF) continuous_id fun x hx ↦ by
    rw [Function.comp_apply, hFOn ⟨x, hx⟩, hGOn, e.symm_apply_apply, id_eq]
  have hFG : F ∘ G = id := Continuous.ext_on hV (hF.comp hG) continuous_id fun y hy ↦ by
    rw [Function.comp_apply, hGOn ⟨y, hy⟩, hFOn, e.apply_symm_apply, id_eq]
  exact ⟨{ toFun := F
           invFun := G
           left_inv := fun x ↦ by simpa only [Function.comp_apply, id_eq] using congrFun hGF x
           right_inv := fun y ↦ by simpa only [Function.comp_apply, id_eq] using congrFun hFG y
           continuous_toFun := hF
           continuous_invFun := hG }, hFOn, hFq⟩
