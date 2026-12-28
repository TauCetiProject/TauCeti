/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom

/-!
# Fibrewise bilinear maps on compact subsets of vector bundles

Let `V`, `V'` and `W` be topological vector bundles over a Hausdorff space `M` and let
`Q x : V x × V' x → W x` be a continuous family of continuous bilinear maps. If `K` and `K'` are
compact subsets of the total spaces of `V` and `V'`, then the values `Q x v w` with `v ∈ K` and
`w ∈ K'` over the same point `x` lie in a compact subset of the total space of `W`: they are the
image of the fibre product `K ×_M K'`, which is a closed subset of `K × K'`. No metric on the
bundles is involved, and `M` need not be compact.

## Main results

* `TauCeti.exists_isCompact_forall_bilin_mem`: the values lie in a compact set.
-/

public section

open Bundle Set

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [TopologicalSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)]
  [∀ x, Module 𝕜 (V' x)] [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] [VectorBundle 𝕜 F' V']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]

/-- **Continuous fibrewise bilinear maps send compact sets to compact sets.** Let `Q` be a
continuous fibrewise bilinear map `V × V' → W`, and let `K` and `K'` be compact subsets of the total
spaces of `V` and `V'`. There is a compact subset of the total space of `W` which contains `Q x v w`
for all `x`, `v ∈ K` and `w ∈ K'` over `x`. -/
theorem exists_isCompact_forall_bilin_mem {Q : ∀ x, V x →L[𝕜] V' x →L[𝕜] W x}
    (hQ : Continuous fun x ↦ TotalSpace.mk' (F →L[𝕜] F' →L[𝕜] G)
      (E := fun x ↦ V x →L[𝕜] V' x →L[𝕜] W x) x (Q x))
    {K : Set (TotalSpace F V)} (hK : IsCompact K) {K' : Set (TotalSpace F' V')}
    (hK' : IsCompact K') :
    ∃ L : Set (TotalSpace G W), IsCompact L ∧ ∀ (x : M) (v : V x) (w : V' x),
      TotalSpace.mk' F x v ∈ K → TotalSpace.mk' F' x w ∈ K' → TotalSpace.mk' G x (Q x v w) ∈ L := by
  -- The pairs of vectors of `K` and `K'` over the same point form a compact subset of `V × V'`.
  let δ : TotalSpace (F × F') (V ×ᵇ V') → TotalSpace F V × TotalSpace F' V' :=
    fun z ↦ (⟨z.proj, z.snd.1⟩, ⟨z.proj, z.snd.2⟩)
  have hδ : Topology.IsInducing δ := FiberBundle.Prod.isInducing_diag F V F' V'
  have hrange : range δ = {q | q.1.proj = q.2.proj} := by
    ext ⟨⟨x, v⟩, ⟨y, w⟩⟩
    refine ⟨by rintro ⟨z, hz⟩; cases hz; rfl, fun h ↦ ?_⟩
    obtain rfl : x = y := h
    exact ⟨⟨x, v, w⟩, rfl⟩
  have hc : IsClosed (range δ) := hrange ▸ isClosed_eq
    ((FiberBundle.continuous_proj F V).comp continuous_fst)
    ((FiberBundle.continuous_proj F' V').comp continuous_snd)
  have hS : IsCompact (δ ⁻¹' (K ×ˢ K')) := hδ.isCompact_preimage hc (hK.prod hK')
  have hπ : Continuous fun z : TotalSpace (F × F') (V ×ᵇ V') ↦ z.proj :=
    FiberBundle.continuous_proj _ _
  have hcont : Continuous fun z : TotalSpace (F × F') (V ×ᵇ V') ↦
      TotalSpace.mk' G z.proj (Q z.proj z.snd.1 z.snd.2) := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    have h₁ : ContinuousAt (fun z : TotalSpace (F × F') (V ×ᵇ V') ↦
        TotalSpace.mk' F z.proj z.snd.1) z := (continuous_fst.comp hδ.continuous).continuousAt
    have h₂ : ContinuousAt (fun z : TotalSpace (F × F') (V ×ᵇ V') ↦
        TotalSpace.mk' F' z.proj z.snd.2) z := (continuous_snd.comp hδ.continuous).continuousAt
    exact ((hQ.comp hπ).continuousAt.clm_bundle_apply h₁).clm_bundle_apply h₂
  exact ⟨_, hS.image hcont, fun x v w hv hw ↦ ⟨⟨x, v, w⟩, ⟨hv, hw⟩, rfl⟩⟩

end TauCeti
