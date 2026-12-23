/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.UnitInterval

/-!
# Fibre bundles over the unit interval are trivial

A map `p : Z → [0, 1]` that is locally trivial with fibre `F`, in the sense that every point of
`[0, 1]` lies in the base set of some `Bundle.Trivialization F p`, is a product: there is a
homeomorphism `Z ≃ₜ [0, 1] × F` over `[0, 1]`
(`TauCeti.exists_homeomorph_prod_unitInterval_of_exists_trivialization`). Moreover the
identification of the fibre over `0` with `F` can be prescribed: it may be taken to be the one
given by any trivialization whose base set contains `0`. No assumption is made on `F`. In
particular the total space of every fibre bundle over `[0, 1]`, in Mathlib's sense
(`FiberBundle F E`), is homeomorphic to `[0, 1] × F` over `[0, 1]`
(`FiberBundle.exists_homeomorph_prod_unitInterval`).

This is the statement that makes transport along paths possible: pulling a bundle back along a
path `γ` and trivializing it identifies the fibre over `γ 0` with the fibre over `γ 1`.

## Implementation notes

The proof subdivides the interval. By the Lebesgue number lemma
(`exists_monotone_Icc_subset_open_cover_unitInterval`) there are points
`0 = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = 1` such that each `[tₘ, tₘ₊₁]` lies in the base set of a single
trivialization `eₘ`. A trivialization whose base set contains `[0, tₘ]` is glued at `tₘ` with `eₘ`
by Mathlib's `Bundle.Trivialization.piecewiseLe`, which keeps it over `[0, tₘ]` and so keeps the
fibre coordinate over `0`. After `n` steps the base set is all of `[0, 1]`.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §11.
-/

public section

noncomputable section

open Set Bundle unitInterval

namespace TauCeti

variable {F Z : Type*} [TopologicalSpace F] [TopologicalSpace Z]

/-- **Bundles over the unit interval are trivial.** Let `p : Z → [0, 1]` be locally trivial with
fibre `F`, every point of `[0, 1]` lying in the base set of some trivialization. Then there is a
homeomorphism `Z ≃ₜ [0, 1] × F` over `[0, 1]`, which over `0` agrees with any prescribed
trivialization `e₀` whose base set contains `0`. -/
theorem exists_homeomorph_prod_unitInterval_of_exists_trivialization {p : Z → I}
    (h : ∀ t, ∃ e : Trivialization F p, t ∈ e.baseSet) (e₀ : Trivialization F p)
    (h₀ : 0 ∈ e₀.baseSet) :
    ∃ φ : Z ≃ₜ I × F, (∀ z, (φ z).1 = p z) ∧ ∀ z, p z = 0 → (φ z).2 = (e₀ z).2 := by
  choose e he using h
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun b ↦ (e b).baseSet)
      (fun b ↦ (e b).open_baseSet) fun b _ ↦ mem_iUnion.2 ⟨b, he b⟩
  choose i hi using hsub
  have key : ∀ m, ∃ T : Trivialization F p, Iic (t m) ⊆ T.baseSet ∧
      ∀ z, p z = 0 → (T z).2 = (e₀ z).2 := by
    intro m
    induction m with
    | zero =>
      refine ⟨e₀, fun b hb ↦ ?_, fun _ _ ↦ rfl⟩
      rw [ht0, mem_Iic] at hb
      rwa [le_antisymm hb nonneg']
    | succ m ih =>
      obtain ⟨T, hT, hT₀⟩ := ih
      refine ⟨T.piecewiseLe (e (i m)) (t m) (hT le_rfl) (hi m ⟨le_rfl, htm m.le_succ⟩),
        fun b hb ↦ ?_, fun z hz ↦ ?_⟩
      · by_cases hbm : b ≤ t m
        · exact Or.inl ⟨hT hbm, hbm⟩
        · exact Or.inr ⟨hi m ⟨(not_le.1 hbm).le, hb⟩, hbm⟩
      · have hzm : p z ≤ t m := hz.le.trans nonneg'
        simp [Trivialization.piecewiseLe, Trivialization.piecewiseLeOfEq,
          Trivialization.piecewise, hzm, hT₀ z hz]
  obtain ⟨T, hT, hT₀⟩ := key n
  have hu : T.baseSet = univ :=
    eq_univ_of_forall fun b ↦ hT (le_one'.trans (hn n le_rfl).ge)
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
