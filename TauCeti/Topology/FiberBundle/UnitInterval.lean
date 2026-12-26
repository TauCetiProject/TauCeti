/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.StructureGroup
public import Mathlib.Topology.UnitInterval

/-!
# Fibre bundles over the unit interval are trivial

Let `G` be a subgroup of the self-homeomorphisms of a topological space `F`, and let `A` be a
`G`-atlas of a map `p : Z → [0, 1]` (`TauCeti.IsStructureGroupAtlas G A`): trivializations covering
`[0, 1]` whose coordinate changes lie in `G`. Then `p` is trivial as a `G`-bundle: there is a
trivialization over all of `[0, 1]` which is `G`-compatible with every member of `A`, and which
agrees over `0` with any prescribed trivialization `e₀` whose identification of the fibre over `0`
with `F` is a `G`-identification
(`TauCeti.IsStructureGroupAtlas.exists_trivialization_baseSet_eq_univ_unitInterval`). No
assumption is made on `F`.

For `G` the group of all homeomorphisms of `F` every locally trivial map has a `G`-atlas, so a map
`p : Z → [0, 1]` that is locally trivial with fibre `F`, in the sense that every point of `[0, 1]`
lies in the base set of some `Bundle.Trivialization F p`, is a product: there is a homeomorphism
`Z ≃ₜ [0, 1] × F` over `[0, 1]`, with a prescribed identification of the fibre over `0` with `F`
(`TauCeti.exists_homeomorph_prod_unitInterval_of_exists_trivialization`). In particular the total
space of every fibre bundle over `[0, 1]`, in Mathlib's sense (`FiberBundle F E`), is homeomorphic
to `[0, 1] × F` over `[0, 1]` (`FiberBundle.exists_homeomorph_prod_unitInterval`).

This is the statement that makes transport along paths possible: pulling a bundle back along a
path `γ` and trivializing it identifies the fibre over `γ 0` with the fibre over `γ 1`, and for a
`G`-bundle this identification is well defined up to `G`.

## Implementation notes

The proof subdivides the interval. By the Lebesgue number lemma
(`exists_monotone_Icc_subset_open_cover_unitInterval`) there are points
`0 = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = 1` such that each `[tₘ, tₘ₊₁]` lies in the base set of a single
member `eₘ` of the atlas. A trivialization whose base set contains `[0, tₘ]` is glued at `tₘ` with
`eₘ` by Mathlib's `Bundle.Trivialization.piecewiseLe`, which keeps it over `[0, tₘ]`, and so over
`0`, and changes `eₘ` above `tₘ` by a coordinate change over `tₘ`; this coordinate change lies in
`G`, so the glued trivialization is again `G`-compatible with the atlas
(`Bundle.Trivialization.IsCompatible.piecewiseLe`). After `n` steps the base set is all of
`[0, 1]`.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §11.
-/

public section

noncomputable section

open Set Bundle unitInterval

namespace TauCeti

variable {F Z : Type*} [TopologicalSpace F] [TopologicalSpace Z]

/-- **`G`-bundles over the unit interval are trivial.** Let `A` be a `G`-atlas of
`p : Z → [0, 1]`, for a subgroup `G` of the self-homeomorphisms of the fibre `F`, and let `e₀` be a
trivialization whose base set contains `0` and whose identification of the fibre over `0` with `F`
is a `G`-identification: its coordinate changes over `0` into the members of `A` lie in `G`. Then
there is a trivialization `T` over all of `[0, 1]`, equal to `e₀` over `0` and `G`-compatible with
every member of `A`: the bundle is trivial as a `G`-bundle, with the prescribed
`G`-identification over `0`. -/
theorem IsStructureGroupAtlas.exists_trivialization_baseSet_eq_univ_unitInterval {p : Z → I}
    {G : Subgroup (F ≃ₜ F)} {A : Set (Trivialization F p)} (hA : IsStructureGroupAtlas G A)
    (e₀ : Trivialization F p) (h₀ : 0 ∈ e₀.baseSet)
    (he₀ : ∀ e ∈ A, ∀ h : 0 ∈ e.baseSet, e₀.coordChangeHomeomorph e h₀ h ∈ G) :
    ∃ T : Trivialization F p, T.baseSet = univ ∧ (∀ z, p z = 0 → T z = e₀ z) ∧
      ∀ e ∈ A, T.IsCompatible G e := by
  choose e heA he using hA.exists_mem_baseSet
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun b ↦ (e b).baseSet)
      (fun b ↦ (e b).open_baseSet) fun b _ ↦ mem_iUnion.2 ⟨b, he b⟩
  choose i hi using hsub
  -- glue the trivializations `e (i m)` one after the other at the points `t m`, starting from
  -- `e (i 0)` with its fibre coordinate changed to agree with `e₀` over `0`
  have key : ∀ m, ∃ T : Trivialization F p, Iic (t m) ⊆ T.baseSet ∧
      (∀ z, p z = 0 → T z = e₀ z) ∧ ∀ e ∈ A, T.IsCompatible G e := by
    intro m
    induction m with
    | zero =>
      have h0 : (0 : I) ∈ (e (i 0)).baseSet := ht0 ▸ hi 0 ⟨le_rfl, htm (Nat.zero_le 1)⟩
      have hg := G.inv_mem (he₀ _ (heA (i 0)) h0)
      refine ⟨(e (i 0)).transFiberHomeomorph (e₀.coordChangeHomeomorph (e (i 0)) h₀ h0)⁻¹,
        fun b hb ↦ ?_, fun z hz ↦ ?_,
        fun e' he' ↦ (hA.isCompatible _ (heA _) e' he').transFiberHomeomorph hg⟩
      · rw [ht0, mem_Iic] at hb
        rwa [le_antisymm hb nonneg']
      · have hz₀ : p z ∈ e₀.baseSet := hz ▸ h₀
        have hz₁ : p z ∈ (e (i 0)).baseSet := hz ▸ h0
        refine Prod.ext ?_ ?_
        · simp [(e (i 0)).coe_fst' hz₁, e₀.coe_fst' hz₀]
        · simpa [hz] using (e (i 0)).coordChange_apply_snd e₀ hz₁
    | succ m ih =>
      obtain ⟨T, hT, hT₀, hTA⟩ := ih
      have hm : t m ∈ (e (i m)).baseSet := hi m ⟨le_rfl, htm m.le_succ⟩
      refine ⟨T.piecewiseLe (e (i m)) (t m) (hT le_rfl) hm, fun b hb ↦ ?_, fun z hz ↦ ?_,
        fun e' he' ↦ (hTA e' he').piecewiseLe (hT le_rfl) hm
          (hA.isCompatible _ (heA _) e' he')
          ((hTA _ (heA _)).symm.coordChangeHomeomorph_mem hm (hT le_rfl))⟩
      · by_cases hbm : b ≤ t m
        · exact Or.inl ⟨hT hbm, hbm⟩
        · exact Or.inr ⟨hi m ⟨(not_le.1 hbm).le, hb⟩, hbm⟩
      · rw [Trivialization.piecewiseLe_apply_of_le _ _ _ _ (hz.le.trans nonneg'), hT₀ z hz]
  obtain ⟨T, hT, hT₀, hTA⟩ := key n
  exact ⟨T, eq_univ_of_forall fun b ↦ hT (le_one'.trans (hn n le_rfl).ge), hT₀, hTA⟩

/-- **Bundles over the unit interval are trivial.** Let `p : Z → [0, 1]` be locally trivial with
fibre `F`, every point of `[0, 1]` lying in the base set of some trivialization. Then there is a
homeomorphism `Z ≃ₜ [0, 1] × F` over `[0, 1]`, which over `0` agrees with any prescribed
trivialization `e₀` whose base set contains `0`. -/
theorem exists_homeomorph_prod_unitInterval_of_exists_trivialization {p : Z → I}
    (h : ∀ t, ∃ e : Trivialization F p, t ∈ e.baseSet) (e₀ : Trivialization F p)
    (h₀ : 0 ∈ e₀.baseSet) :
    ∃ φ : Z ≃ₜ I × F, (∀ z, (φ z).1 = p z) ∧ ∀ z, p z = 0 → (φ z).2 = (e₀ z).2 := by
  obtain ⟨T, hu, hT₀, -⟩ := (IsStructureGroupAtlas.top (A := univ) (by simpa using h)
    ).exists_trivialization_baseSet_eq_univ_unitInterval e₀ h₀ fun _ _ _ ↦ Subgroup.mem_top _
  refine ⟨T.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
    (by simp [T.source_eq, hu]) (by simp [T.target_eq, hu]), fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [OpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv_apply,
      Trivialization.coe_coe, T.coe_fst' (hu ▸ mem_univ (p z))]
  · rw [OpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv_apply,
      Trivialization.coe_coe, hT₀ z hz]

end TauCeti

namespace FiberBundle

variable {F : Type*} [TopologicalSpace F]

/-- **Fibre bundles over the unit interval are trivial.** The total space of every fibre bundle
over `[0, 1]`, with an arbitrary fibre `F`, is homeomorphic to `[0, 1] × F` over `[0, 1]`. -/
theorem exists_homeomorph_prod_unitInterval (E : I → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] :
    ∃ φ : TotalSpace F E ≃ₜ I × F, ∀ x, (φ x).1 = x.proj :=
  let ⟨φ, hφ, _⟩ := TauCeti.exists_homeomorph_prod_unitInterval_of_exists_trivialization
    (exists_trivialization_mem_baseSet F E) (trivializationAt F E 0)
    (mem_baseSet_trivializationAt F E 0)
  ⟨φ, hφ⟩

end FiberBundle
