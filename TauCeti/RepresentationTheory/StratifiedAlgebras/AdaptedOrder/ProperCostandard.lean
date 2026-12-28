/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Pseudocostandard
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Comparison

/-!
# Proper costandards under refinement of an adapted preorder

Refining the order on a fixed set of strata preserves both weak and strict comparisons
of labels. Ordinary costandard refinement then gives equality of the proper costandards
inside the same ambient modules. Indeed, the tests dropped in the refinement have labels
outside the old weak lower set, so they already vanish on the ordinary costandard.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [r : Preorder I]
  {D : LabelledCovers.{u, v} R I} {L E : I → ModuleCat.{v} R} {ι : ∀ i, L i ⟶ E i}

/-- Refinement preserving strict comparisons leaves the proper costandard unchanged
provided the marked image lies in the refined costandard. For the socles of injective
envelopes this last hypothesis follows from `socle_comp_eq_zero_of_not_le`. -/
theorem IsAdapted.properCostandardSubmodule_eq_of_le_of_lt_le (h : IsAdapted D) (i : I)
    {u : D.L i ⟶ E i} (hu : IsEssentialMono u)
    (hess : ∀ j, ¬ j ≤ i → ¬ i ≤ j → ∃ t : D.L j ⟶ E j, IsEssentialMono t)
    (hmono : ∀ j, i < j → ∃ t : D.L j ⟶ E j, Mono t)
    (hE : ∀ j, i < j → Injective (E j))
    (s : Preorder I) (hle : r.le ≤ s.le) (hlt : r.lt ≤ s.lt)
    (hι : ∀ j, ¬ s.le j i → ∀ f : E i ⟶ E j, ι i ≫ f = 0) :
    @properCostandardSubmodule R _ I r.toLT L E ι i =
      @properCostandardSubmodule R _ I s.toLT L E ι i := by
  let := r
  refine le_antisymm ?_ ?_
  · intro x hx
    apply (@mem_properCostandardSubmodule_iff R _ I s.toLT L E ι i x).mpr
    exact fun j hj ↦ (mem_properCostandardSubmodule_iff ι i x).mp hx j (fun hj' ↦ hj (hlt j i hj'))
  · have hr : LinearMap.range (@properCostandardι R _ I s.toLT L E ι i).hom =
        @properCostandardSubmodule R _ I s.toLT L E ι i := by
      let := s
      rw [properCostandardι_hom, Submodule.range_subtype]
    rw [← hr]
    refine (range_le_properCostandardSubmodule_iff ι i _).mpr ?_
    intro j hj f hf
    by_cases hji : s.lt j i
    · have hnot : ¬ j ≤ i := fun hj' ↦
        hj (lt_of_le_not_ge hj' fun hij ↦ ((s.lt_iff_le_not_ge j i).mp hji).2 (hle i j hij))
      have hvan : @costandardι R _ I s.toLE E i ≫ f = 0 := by
        apply (cancel_epi
          (h.costandardPreorderRefinementIso (r := r) i hu hess hmono hE s hle hlt).hom).mp
        rw [← Category.assoc, IsAdapted.costandardPreorderRefinementIso_hom_ι,
          costandardι_comp_eq_zero E i hnot, comp_zero]
      let := s
      rw [← properCostandardToCostandard_ι hι, Category.assoc, hvan, comp_zero]
    · let := s
      exact properCostandardι_comp_eq_zero ι i hji f hf

end TauCeti.StratifiedAlgebras
