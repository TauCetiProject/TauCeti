/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.GroupTheory.TransversalWord

/-!
# Transversal sums of period-trivialized cocycles

If `c' : U → T` is a `B`-trivialized cocycle of a finite-index subgroup `U ≤ Γ` with period
`Y ∈ B ⊗[R] T` (i.e., `1 ⊗ c' u = ρ.periodAction B u Y - Y` for all `u ∈ U`), then for any
transversal `t : Γ ⧸ U → Γ`, the transversal sum
`∑ x : Γ ⧸ U, ρ (t x) (c' ⟨lWord U t x g, _⟩)` is `B`-trivialized on `Γ` with period
`∑ x : Γ ⧸ U, ρ.periodAction B (t x) Y`.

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

/-- Transversal sum sends a `B`-trivialized cocycle of a finite-index subgroup `U ≤ Γ` with
period `Y ∈ B ⊗[R] T` to a `B`-trivialized cocycle of `Γ` with period
`∑ x, ρ.periodAction B (t x) Y`. -/
theorem one_tmul_sum_lWord_eq_periodAction_sub
    (ρ : Representation R Γ T) (U : Subgroup Γ) [Fintype (Γ ⧸ U)]
    (t : Γ ⧸ U → Γ) (ht : ∀ x : Γ ⧸ U, (QuotientGroup.mk (t x) : Γ ⧸ U) = x)
    {c' : U → T} {Y : B ⊗[R] T}
    (hY : ∀ u : U, (1 : B) ⊗ₜ[R] c' u = ρ.periodAction B u.val Y - Y)
    (g : Γ) :
    (1 : B) ⊗ₜ[R] (∑ x : Γ ⧸ U,
      ρ (t x) (c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩)) =
    ρ.periodAction B g (∑ x : Γ ⧸ U, ρ.periodAction B (t x) Y) -
      ∑ x : Γ ⧸ U, ρ.periodAction B (t x) Y := by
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
  rw [hY ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩, map_sub,
    ← ρ.periodAction_mul_apply, ← ρ.periodAction_mul_apply, TauCeti.transversal_mul_lWord]

end Representation
