/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Pseudocostandard
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Basic

/-!
# Proper costandards under refinement of a preorder

Suppose the costandard and pseudocostandard agree at a label, and the marked image there
lies in the pseudocostandard. A refinement preserving strict comparisons leaves the proper
costandard at that label unchanged. The ambient modules and marks are arbitrary.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [r : Preorder I]
  {L E : I → ModuleCat.{v} R}

/-- Suppose the pseudocostandard comparison at `i` is invertible and every map to a
strictly higher ambient module kills the mark at `i`. Refining the preorder while preserving
strict comparisons then leaves the proper costandard at `i` unchanged inside `E i`. -/
theorem properCostandardSubmodule_eq_of_isIso_pseudocostandardComparison
    (ι : ∀ i, L i ⟶ E i) (i : I) [IsIso (pseudocostandardComparison E i)]
    (s : Preorder I) (hle : r.le ≤ s.le) (hlt : r.lt ≤ s.lt)
    (hι : ∀ j, r.lt i j → ∀ f : E i ⟶ E j, ι i ≫ f = 0) :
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
    -- The refined proper costandard lies in the original pseudocostandard.
    have hv : ∀ j, i < j → ∀ f : E i ⟶ E j,
        @properCostandardι R _ I s.toLT L E ι i ≫ f = 0 := by
      intro j hij f
      let := s
      exact properCostandardι_comp_eq_zero ι i (not_lt_of_ge (hlt i j hij).le) f (hι j hij f)
    obtain ⟨b, hb, -⟩ :=
      (existsUnique_comp_pseudocostandardι_iff E i (@properCostandardι R _ I s.toLT L E ι i)).mpr hv
    obtain ⟨c, hc⟩ := (isIso_pseudocostandardComparison_iff E i).mp inferInstance
    rw [← hr]
    refine (range_le_properCostandardSubmodule_iff ι i _).mpr ?_
    intro j hj f hf
    by_cases hji : s.lt j i
    · have hnot : ¬ j ≤ i := fun hj' ↦
        hj (lt_of_le_not_ge hj' fun hij ↦ ((s.lt_iff_le_not_ge j i).mp hji).2 (hle i j hij))
      rw [← hb, ← hc, Category.assoc, Category.assoc, costandardι_comp_eq_zero E i hnot,
        comp_zero, comp_zero]
    · let := s
      exact properCostandardι_comp_eq_zero ι i hji f hf

end TauCeti.StratifiedAlgebras
