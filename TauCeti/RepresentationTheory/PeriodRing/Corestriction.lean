/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Cocycle
public import TauCeti.GroupTheory.TransversalWord

/-!
# Corestriction of period-trivialized cocycles

If `c' ∈ (ρ.comp U.subtype).periodCocycles B` is a `B`-trivialized cocycle of a finite-index
subgroup `U ≤ Γ` with period `Y ∈ B ⊗[R] T`, then for any transversal `t : Γ ⧸ U → Γ`, the
transversal sum `g ↦ ∑ x : Γ ⧸ U, ρ (t x) (c' ⟨lWord U t x g, _⟩)` lies in `ρ.periodCocycles B`
with period `∑ x : Γ ⧸ U, ρ.periodAction B (t x) Y`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/BlochKato.lean` (`New.Period.IsPotentiallyCrystalline.holdsCorestrictions`).
-/

public section

open scoped TensorProduct

namespace Representation

variable {R Γ B T : Type*} [CommRing R] [Group Γ] [CommRing B] [Algebra R B]
  [MulSemiringAction Γ B] [SMulCommClass Γ R B] [AddCommGroup T] [Module R T]

/-- Transversal sum sends a `B`-trivialized cocycle of a finite-index subgroup `U ≤ Γ` to a
`B`-trivialized cocycle of `Γ` (with period `∑ x, ρ.periodAction B (t x) Y`). -/
theorem sum_lWord_mem_periodCocycles
    (ρ : Representation R Γ T) (U : Subgroup Γ) [Fintype (Γ ⧸ U)]
    (t : Γ ⧸ U → Γ) (ht : ∀ x : Γ ⧸ U, (QuotientGroup.mk (t x) : Γ ⧸ U) = x)
    {c' : U → T} (hc' : c' ∈ Representation.periodCocycles B (ρ.comp U.subtype)) :
    (fun g : Γ ↦ ∑ x : Γ ⧸ U,
      ρ (t x) (c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩)) ∈
      ρ.periodCocycles B := by
  have hact (u : U) (z : B ⊗[R] T) :
      Representation.periodAction B (ρ.comp U.subtype) u z = ρ.periodAction B u.val z := by
    induction z using TensorProduct.inductionOn with
    | tmul b v => simp [periodAction_tmul, Subgroup.smul_def]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  rw [mem_periodCocycles_iff] at hc' ⊢
  obtain ⟨Y, hY⟩ := hc'
  refine ⟨∑ x : Γ ⧸ U, ρ.periodAction B (t x) Y, fun g ↦ ?_⟩
  have hsum : (1 : B) ⊗ₜ[R] (∑ x : Γ ⧸ U,
      ρ (t x) (c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩)) =
      ∑ x : Γ ⧸ U, ρ.periodAction B (t x)
        ((1 : B) ⊗ₜ[R] c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩) := by
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [periodAction_tmul]
  have hreindex : ∑ x : Γ ⧸ U, ρ.periodAction B g (ρ.periodAction B (t x) Y) =
      ∑ x : Γ ⧸ U, ρ.periodAction B g (ρ.periodAction B (t (g⁻¹ • x)) Y) :=
    ((MulAction.bijective g⁻¹).sum_comp _).symm
  rw [hsum, map_sum, hreindex, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hY ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩, hact, map_sub,
    ← ρ.periodAction_mul_apply, ← ρ.periodAction_mul_apply, TauCeti.transversal_mul_lWord]

end Representation
