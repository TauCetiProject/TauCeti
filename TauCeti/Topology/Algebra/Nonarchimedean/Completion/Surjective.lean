/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Basic

import TauCeti.Topology.Algebra.Nonarchimedean.FirstCountable
import TauCeti.Topology.Algebra.OpenMapping.Complete

/-!
# An open map out of a nonarchimedean group stays open, and an open surjection stays surjective

For a continuous **open** homomorphism `f : G → H` from a first-countable nonarchimedean additive
group to a uniform additive group, the induced map on separated completions is again open; if `f`
is moreover surjective then so is that map. Openness is what the statements turn on: a continuous
surjection alone gives only a dense image in the completion of `H`. Nothing is asked of `H` beyond
being a uniform additive group.

Openness also computes the kernel of the induced map: it is the closure of the image of the kernel
of `f`, and for this first countability is not needed. Together with surjectivity this identifies
the completion of `H` with the quotient of the completion of `G` by that closed subgroup, which is
how completion commutes with passing to an open quotient (Bourbaki, *General Topology*, Chapter IX,
§3.1, Proposition 4, for metrisable groups).

## Main results

* `AddMonoidHom.isOpenMap_completion`: the induced map on completions is open.
* `AddMonoidHom.isOpenMap_of_comp_completionMap_eq`: a homomorphism on completions is open if the
  map induced by `f` factors through it.
* `AddMonoidHom.surjective_completion`: it is surjective when `f` is.
* `AddMonoidHom.ker_completion`: its kernel is the closure of the image of the kernel of `f`.
-/

public section

open Filter Topology UniformSpace UniformSpace.Completion
open scoped Pointwise

namespace AddMonoidHom

variable {G : Type*} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]
variable {H : Type*} [AddGroup H] [UniformSpace H] [IsUniformAddGroup H]

/-- The image under the induced map of the first term of a basis of closures is a neighbourhood
of zero in the completion of `H`. -/
private theorem image_closure_image_coe_mem_nhds {f : G →+ H} (hf : Continuous f)
    (hopen : IsOpenMap f) {V : ℕ → OpenAddSubgroup G}
    (hV : (𝓝 (0 : G)).HasAntitoneBasis fun n ↦ (V n : Set G)) :
    f.completion hf '' closure (((↑) : G → Completion G) '' (V 0 : Set G))
      ∈ 𝓝 (0 : Completion H) := by
  set F := f.completion hf with hF
  set W : ℕ → AddSubgroup (Completion G) := fun n ↦
    (((V n : AddSubgroup G).map (toCompl : G →+ Completion G)).topologicalClosure) with hW
  have hWcoe : ∀ n, (W n : Set (Completion G))
      = closure (((↑) : G → Completion G) '' (V n : Set G)) := fun n ↦ by
    rw [hW, AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_map,
      Set.image_congr' rfl toCompl_apply, OpenAddSubgroup.coe_toAddSubgroup]
  have hWbasis : (𝓝 (0 : Completion G)).HasAntitoneBasis fun n ↦ (W n : Set (Completion G)) :=
    ⟨by
      simpa only [hWcoe, coe_zero] using
        hV.toHasBasis.hasBasis_of_isDenseInducing (isDenseInducing_coe (X := G)),
      fun _ _ hmn ↦ by simpa only [hWcoe] using closure_mono (Set.image_mono (hV.antitone hmn))⟩
  -- `f` open makes each `f '' V n` an open subgroup of `H`, so the closure of its image is a
  -- neighbourhood of zero in the completion of `H`
  have himg : ∀ n, closure (((↑) : H → Completion H) '' ((V n : AddSubgroup G).map f : Set H))
      ∈ 𝓝 (0 : Completion H) := fun n ↦
    (isOpen_closure_image_coe
        (by simpa [AddSubgroup.coe_map] using hopen _ (V n).isOpen)).mem_nhds
      (subset_closure ⟨0, ⟨0, (V n).zero_mem, map_zero f⟩, coe_zero⟩)
  have hsub : ∀ n, ((↑) : H → Completion H) '' ((V n : AddSubgroup G).map f : Set H)
      ⊆ F '' (W n : Set (Completion G)) := by
    rintro n _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(x : Completion G), by rw [hWcoe]; exact subset_closure ⟨x, hx, rfl⟩,
      by rw [hF, AddMonoidHom.completion_coe]⟩
  -- Repeat the first subgroup so the zeroth and second terms of the basis coincide.
  have hWpad : (𝓝 (0 : Completion G)).HasAntitoneBasis
      fun n ↦ (W (n - 2) : Set (Completion G)) :=
    hWbasis.comp_mono (fun _ _ hmn ↦ Nat.sub_le_sub_right hmn 2) (tendsto_sub_atTop_nat 2)
  rw [← hWcoe 0]
  exact Filter.mem_of_superset (himg 0) fun _ hy ↦
    TauCeti.mem_image_of_mem_closure_image_of_add_subset F
      (AddMonoidHom.continuous_completion f hf).continuousAt hWpad
      (fun n ↦ Set.add_subset_iff.2 fun _ hx _ hy ↦
        hWpad.antitone (Nat.le_succ n) ((W (n + 1 - 2)).add_mem hx hy))
      (fun n ↦ Filter.mem_of_superset (himg (n + 1 - 2)) (closure_mono (hsub (n + 1 - 2))))
      (closure_mono (hsub 0) hy)

/-- **A continuous open homomorphism out of a first-countable nonarchimedean additive group
induces an open map on the separated completions.** -/
theorem isOpenMap_completion [NonarchimedeanAddGroup G] [(𝓝 (0 : G)).IsCountablyGenerated]
    (f : G →+ H) (hf : Continuous f) (hopen : IsOpenMap f) :
    IsOpenMap (f.completion hf) := by
  obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.exists_antitone_basis_openAddSubgroup (G := G)
  have hbasis : (𝓝 (0 : Completion G)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ closure (((↑) : G → Completion G) '' (V n : Set G)) := by
    simpa only [coe_zero] using
      hV.toHasBasis.hasBasis_of_isDenseInducing (isDenseInducing_coe (X := G))
  rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero]
  intro S hS
  obtain ⟨n, -, hn⟩ := hbasis.mem_iff.mp hS
  exact Filter.mem_of_superset
    (image_closure_image_coe_mem_nhds hf hopen
      (hV.comp_strictMono fun a b hab ↦ Nat.add_lt_add_left hab n))
    ((Set.image_mono hn).trans (Set.image_preimage_subset _ _))

/-- **Openness through a factorisation.** Let `f : G → H` be a continuous open homomorphism out of a
first-countable nonarchimedean additive group, and let `i : G → K` be any map. If the map on completions induced by `f` is the map induced by `i` followed by a
homomorphism `g` from the completion of `K` to that of `H`, then `g` is open. -/
theorem isOpenMap_of_comp_completionMap_eq [NonarchimedeanAddGroup G]
    [(𝓝 (0 : G)).IsCountablyGenerated] {K F : Type*} [AddCommGroup K] [UniformSpace K]
    [IsUniformAddGroup K] [FunLike F (Completion K) (Completion H)]
    [AddMonoidHomClass F (Completion K) (Completion H)] (g : F) {i : G → K}
    (f : G →+ H) (hf : Continuous f) (hopen : IsOpenMap f)
    (h : ∀ w, g (Completion.map i w) = f.completion hf w) : IsOpenMap g := by
  -- `g` kills the image of zero, so it is unchanged by translation by it.
  have hc : g (Completion.map i 0) = 0 := by rw [h, map_zero]
  have htr : g ∘ (Completion.map i 0 + ·) = g := funext fun x ↦ by simp [hc]
  rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero]
  refine (IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mp
    (f.isOpenMap_completion hf hopen)).trans ?_
  rw [← funext h]
  refine (Filter.map_map.symm.trans_le
    (Filter.map_mono (Completion.continuous_map.tendsto 0))).trans_eq ?_
  rw [← map_add_left_nhds_zero, Filter.map_map, htr]

/-- **A continuous open surjection out of a first-countable nonarchimedean additive group induces
a surjection on the separated completions.** -/
theorem surjective_completion [NonarchimedeanAddGroup G] [(𝓝 (0 : G)).IsCountablyGenerated]
    (f : G →+ H) (hf : Continuous f) (hsurj : Function.Surjective f) (hopen : IsOpenMap f) :
    Function.Surjective (f.completion hf) := by
  set F := f.completion hf with hF
  -- the range is an open subgroup, hence closed, and it is dense because `f` is onto
  have hcl : IsClosed ((F.range : AddSubgroup (Completion H)) : Set (Completion H)) :=
    AddSubgroup.isClosed_of_isOpen F.range (f.isOpenMap_completion hf hopen).isOpen_range
  have hdense : Dense ((F.range : AddSubgroup (Completion H)) : Set (Completion H)) := by
    refine Dense.mono (fun y hy ↦ ?_) (denseRange_coe (X := H))
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hsurj x
    exact ⟨(g : Completion G), by rw [hF, AddMonoidHom.completion_coe]⟩
  intro y
  have huniv : ((F.range : AddSubgroup (Completion H)) : Set (Completion H)) = Set.univ :=
    hcl.closure_eq.symm.trans hdense.closure_eq
  have hy : y ∈ ((F.range : AddSubgroup (Completion H)) : Set (Completion H)) := by
    rw [huniv]; exact Set.mem_univ y
  exact AddMonoidHom.mem_range.mp hy

/-- **The kernel of the map induced on completions by a continuous open homomorphism out of a
nonarchimedean additive group is the closure of the image of the kernel.** Unlike
`AddMonoidHom.surjective_completion`, this needs no first countability.

Openness cannot be dropped: a continuous injective homomorphism can kill a nonzero point of the
completion. The identity of `ℤ`, from the `6`-adic to the `2`-adic topology, induces the
projection `ℤ₂ × ℤ₃ → ℤ₂` on completions. -/
theorem ker_completion [NonarchimedeanAddGroup G] (f : G →+ H) (hf : Continuous f)
    (hopen : IsOpenMap f) :
    (f.completion hf).ker = (f.ker.map (toCompl : G →+ Completion G)).topologicalClosure := by
  refine le_antisymm (fun x hx ↦ ?_) (AddSubgroup.topologicalClosure_minimal _ ?_ ?_)
  · rw [AddMonoidHom.mem_ker] at hx
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe, mem_closure_iff_nhds]
    intro N hN
    -- an open subgroup `W` of the completion with `x + W ⊆ N`, and its preimage `V` in `G`
    have hN0 : (fun w ↦ x + w) ⁻¹' N ∈ 𝓝 (0 : Completion G) :=
      (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hN)
    -- the image of `ker f` is contained in the closed kernel, so only the other inclusion has
    -- content: `x + W` meets the image of `ker f` for every open subgroup `W`
    obtain ⟨W, hW⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hN0
    set V : AddSubgroup G := (W : AddSubgroup (Completion G)).comap toCompl
    have hVopen : IsOpen (V : Set G) := W.isOpen.preimage (continuous_coe G)
    -- a point of `G` whose image lies in `x + W`
    obtain ⟨_, hgW, g, rfl⟩ := (denseRange_coe (X := G)).inter_open_nonempty
      ((fun w ↦ w - x) ⁻¹' W) (W.isOpen.preimage (continuous_sub_right x)) ⟨x, by simp⟩
    have hgW' : (g : Completion G) - x ∈ W := hgW
    -- `W` lies in the closure of the image of `V`, so the induced map carries it into the
    -- closure of the image of the open subgroup `f '' V`; that subgroup is closed, so the
    -- closure meets the image of `H` only in the image of `f '' V`
    have hWsub : (W : Set (Completion G)) ⊆ closure (((↑) : G → Completion G) '' (V : Set G)) := by
      intro w hw
      refine closure_mono ?_ ((denseRange_coe (X := G)).open_subset_closure_inter W.isOpen hw)
      rintro _ ⟨hw', y, rfl⟩
      exact ⟨y, hw', rfl⟩
    have hfV : IsOpen ((V.map f : AddSubgroup H) : Set H) := by
      simpa [AddSubgroup.coe_map] using hopen _ hVopen
    have hFg : ((f g : H) : Completion H) ∈
        closure (((↑) : H → Completion H) '' ((V.map f : AddSubgroup H) : Set H)) := by
      have h1 : f.completion hf ((g : Completion G) - x) = (f g : Completion H) := by
        rw [map_sub, hx, sub_zero, AddMonoidHom.completion_coe]
      rw [← h1]
      refine closure_mono ?_ (image_closure_subset_closure_image
        (AddMonoidHom.continuous_completion f hf) ⟨_, hWsub hgW', rfl⟩)
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨f y, ⟨y, hy, rfl⟩, (AddMonoidHom.completion_coe f hf y).symm⟩
    have hfg : f g ∈ V.map f := by
      rw [← SetLike.mem_coe, ← preimage_closure_image_coe hfV]
      exact hFg
    -- `g = v + k` with `v ∈ V` and `k ∈ ker f`, and the image of `k` lies in `x + W ⊆ N`
    obtain ⟨v, hv, hfv⟩ := AddSubgroup.mem_map.mp hfg
    refine ⟨((g - v : G) : Completion G), ?_, g - v, ?_, rfl⟩
    · have hvW : (v : Completion G) ∈ W := hv
      have : ((g - v : G) : Completion G) - x ∈ W := by
        rw [coe_sub, sub_right_comm]
        exact W.sub_mem hgW' hvW
      simpa using hW this
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, hfv, sub_self]
  · rintro _ ⟨k, hk, rfl⟩
    rw [AddMonoidHom.mem_ker, toCompl_apply, AddMonoidHom.completion_coe,
      AddMonoidHom.mem_ker.mp hk, coe_zero]
  · exact (isClosed_singleton (x := (0 : Completion H))).preimage
      (AddMonoidHom.continuous_completion f hf)

end AddMonoidHom

end
