/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Translates of compact open sets are locally constant

Let a group `G` with a topology act jointly continuously on a space `X`, and let `U ⊆ X` be compact
and open. For `g` near `g₀`, the inverse image of `U` under `g` contains its inverse image under
`g₀`, since the latter is compact. If the inversion of `G` is continuous, the other inclusion holds
near `g₀` too, since `U` is compact, so the inverse image of `U` under `g` is locally constant in
`g`. If `G` is compact, this holds without continuity of the inversion: finitely many of the inverse
images are such that each inverse image contains one of them. So there is a minimal one, and since
`G` permutes the inverse images transitively, no two of them are properly contained in each other.

## Main results

* `TauCeti.MulAction.eventually_preimage_smul_subset`: the inclusion near `g₀`.
* `TauCeti.MulAction.isLocallyConstant_preimage_smul`: the inverse image is locally constant for a
  group with continuous inversion.
* `TauCeti.MulAction.isLocallyConstant_preimage_smul_of_compactSpace`: the inverse image is locally
  constant for a compact group.
-/

public section

open Set Topology

namespace TauCeti.MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- For `g` near `g₀`, the inverse image of a compact open set under `g` contains the inverse image
under `g₀`. -/
@[to_additive /-- For `g` near `g₀`, the inverse image of a compact open set under translation by
`g` contains the inverse image under translation by `g₀`. -/]
theorem eventually_preimage_smul_subset {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (g₀ : G) : ∀ᶠ g in 𝓝 g₀, (g₀ • ·) ⁻¹' U ⊆ (g • ·) ⁻¹' U :=
  ((Homeomorph.smul g₀).isCompact_preimage.2 hUc).eventually_forall_of_forall_eventually
    fun _ hy ↦ continuous_smul.continuousAt.preimage_mem_nhds (hUo.mem_nhds hy)

/-- For a group with continuous inversion, the inverse image of a compact open set under `g` is
locally constant in `g`. -/
@[to_additive /-- For an additive group with continuous negation, the inverse image of a compact
open set under translation by `g` is locally constant in `g`. -/]
theorem isLocallyConstant_preimage_smul [ContinuousInv G] {U : Set X} (hUo : IsOpen U)
    (hUc : IsCompact U) : IsLocallyConstant fun g : G ↦ (g • ·) ⁻¹' U := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g₀ ↦ ?_
  have hinv : ∀ᶠ g in 𝓝 g₀, ∀ x ∈ U, g₀ • g⁻¹ • x ∈ U :=
    hUc.eventually_forall_of_forall_eventually fun x hx ↦
      ((continuous_fst.inv.smul continuous_snd).const_smul g₀).continuousAt.preimage_mem_nhds
        (hUo.mem_nhds (by simpa using hx))
  filter_upwards [hinv, eventually_preimage_smul_subset hUo hUc g₀] with g h₁ h₂
  exact Subset.antisymm (fun y hy ↦ by simpa using h₁ _ hy) h₂

/-- For a compact group, the inverse image of a compact open set under `g` is locally constant in
`g`. -/
@[to_additive /-- For a compact additive group, the inverse image of a compact open set under
translation by `g` is locally constant in `g`. -/]
theorem isLocallyConstant_preimage_smul_of_compactSpace [CompactSpace G] {U : Set X}
    (hUo : IsOpen U) (hUc : IsCompact U) : IsLocallyConstant fun g : G ↦ (g • ·) ⁻¹' U := by
  let V (g : G) : Set X := (g • ·) ⁻¹' U
  have hsub (g₀ : G) : ∀ᶠ g in 𝓝 g₀, V g₀ ⊆ V g := eventually_preimage_smul_subset hUo hUc g₀
  -- each `V g` contains one of finitely many, so there is a minimal `V m`
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun g₀ ↦ {g | V g₀ ⊆ V g}) hsub
  have hcov (g : G) : ∃ h ∈ t, V h ⊆ V g := by
    simpa using ht.ge (mem_univ g)
  obtain ⟨m, -, hm⟩ := t.exists_minimalFor V ((hcov 1).imp fun _ h ↦ h.1)
  have hmin {g : G} (hg : V g ⊆ V m) : V m ⊆ V g := by
    obtain ⟨j, hj, hjg⟩ := hcov g
    exact (hm hj (hjg.trans hg)).trans hjg
  -- right translation by `g⁻¹ * m` moves `V g` to `V m`, so every `V g` is minimal
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g₀ ↦ (hsub g₀).mono fun g hg ↦ ?_
  refine Subset.antisymm (fun y hy ↦ ?_) hg
  have h : V m ⊆ V (g₀ * (g⁻¹ * m)) := hmin fun x hx ↦ by
    simpa [V, mul_smul] using hg (show (g⁻¹ * m) • x ∈ V g₀ by simpa [V, mul_smul] using hx)
  simpa [V, mul_smul] using h (show m⁻¹ • g • y ∈ V m by simpa [V] using hy)

end TauCeti.MulAction
