/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Comparison

/-!
# When the costandard is proper

For a partial order the comparison is invertible exactly when the costandard
has division endomorphisms. For a preorder, maps to costandards at other labels
in the stratum must also vanish. Neither assertion requires finite length.

## References

* V. Dlab and C. M. Ringel, [The module theoretical approach to quasi-hereditary
  algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf), dual of Lemma 1.6.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}
  (i : I) (hL : ∀ j, Simple (L j)) (hd : ∀ j, Nonempty (L i ≅ L j) → j = i)
  {ι : ∀ j, L j ⟶ E j} (hι : ∀ j, IsInjectiveEnvelope (ι j).hom)

include hL hd hι

/-- A simple has no nonzero map to the envelope at a distinct label. -/
theorem hom_eq_zero_of_ne_of_isInjectiveEnvelope {j : I} (hj : j ≠ i)
    (f : L i ⟶ E j) : f = 0 := by
  obtain ⟨hinj, hess⟩ := (ModuleCat.isEssentialMono_iff _).mp (hι j).isEssentialMono
  by_contra hf
  obtain ⟨e⟩ := (hess.nonempty_linearEquiv_iff_exists_ne_zero hinj (L i)).mpr
    ⟨f.hom, fun he ↦ hf (ModuleCat.hom_ext he)⟩
  exact hj (hd j ⟨e.toModuleIso⟩)

/-- The marked simple lies in the costandard for distinct representatives. -/
theorem comp_eq_zero_of_not_le_of_isInjectiveEnvelope [Preorder I] :
    ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 := by
  have := hL i
  exact fun j hj f ↦ (forall_hom_eq_zero_of_not_le_iff_forall_nonempty_iso_le
    (S := L i) (ι := fun j _ ↦ ι j) i (fun j _ ↦ hL j)
    (fun j _ ↦ (hι j).isEssentialMono)).mpr (fun j h ↦ (hd j h).le) j hj (ι i ≫ f)

/-- Characterisation by the diagonal and off-diagonal maps within a stratum. -/
theorem isIso_properCostandardToCostandard_iff_isIso_and_hom_eq_zero [Preorder I] :
    IsIso (properCostandardToCostandard
      (comp_eq_zero_of_not_le_of_isInjectiveEnvelope i hL hd hι)) ↔
      (∀ f : costandard E i ⟶ costandard E i, f ≠ 0 → IsIso f) ∧
      ∀ j, j ≤ i → i ≤ j → j ≠ i → ∀ f : costandard E i ⟶ costandard E j, f = 0 := by
  have : ∀ j, Injective (E j) := fun j ↦ (hι j).injective_obj
  have h := comp_eq_zero_of_not_le_of_isInjectiveEnvelope i hL hd hι
  rw [isIso_properCostandardToCostandard_iff_hom,
    ← forall_eq_zero_of_costandardLift_comp_eq_zero_iff_forall_isIso h (hι i).isEssentialMono]
  constructor
  · intro ht
    refine ⟨ht i le_rfl le_rfl, fun j hji hij hj f ↦ ht j hji hij f ?_⟩
    exact Limits.zero_of_comp_mono (costandardι E j)
      (hom_eq_zero_of_ne_of_isInjectiveEnvelope i hL hd hι hj _)
  · rintro ⟨ha, hb⟩ j hji hij f hf
    by_cases hj : j = i
    · subst j
      exact ha f hf
    · exact hb j hji hij hj f

/-- For partial orders only the division condition survives. -/
theorem isIso_properCostandardToCostandard_iff_isIso [PartialOrder I] :
    IsIso (properCostandardToCostandard
      (comp_eq_zero_of_not_le_of_isInjectiveEnvelope i hL hd hι)) ↔
      ∀ f : costandard E i ⟶ costandard E i, f ≠ 0 → IsIso f := by
  rw [isIso_properCostandardToCostandard_iff_isIso_and_hom_eq_zero i hL hd hι]
  exact and_iff_left fun _ hji hij hj ↦ (hj (le_antisymm hji hij)).elim

end TauCeti.StratifiedAlgebras
