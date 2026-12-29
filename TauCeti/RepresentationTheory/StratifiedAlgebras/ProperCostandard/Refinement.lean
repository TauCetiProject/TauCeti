/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Pseudocostandard
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Basic

/-!
# Proper costandards under a change of relation at one label

Suppose the costandard and pseudocostandard agree at a label, and the marked image there
lies in the pseudocostandard. Adding some incomparable labels to the strict lower set
leaves the proper costandard at that label unchanged. The ambient modules and marks are
arbitrary, and the new relation need not be a preorder.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [r : Preorder I]
  {L E : I → ModuleCat.{v} R}

/-- Suppose the pseudocostandard comparison at `i` is invertible and every map to a
strictly higher ambient module kills the mark at `i`. Any relation whose lower set at `i`
contains every `j < i` and excludes every `j` with `i ≤ j` then gives the same proper
costandard inside `E i`. -/
theorem properCostandardSubmodule_eq_of_isIso_pseudocostandardComparison
    (ι : ∀ i, L i ⟶ E i) (i : I) [IsIso (pseudocostandardComparison E i)]
    (s : I → I → Prop) (hlt : ∀ j, j < i → s j i) (hle : ∀ j, i ≤ j → ¬ s j i)
    (hι : ∀ j, i < j → ∀ f : E i ⟶ E j, ι i ≫ f = 0) :
    properCostandardSubmodule ι i = @properCostandardSubmodule R _ I ⟨s⟩ L E ι i := by
  refine le_antisymm ?_ ?_
  · intro x hx
    apply (@mem_properCostandardSubmodule_iff R _ I ⟨s⟩ L E ι i x).mpr
    exact fun j hj ↦ (mem_properCostandardSubmodule_iff ι i x).mp hx j (fun h ↦ hj (hlt j h))
  · have hr : LinearMap.range (@properCostandardι R _ I ⟨s⟩ L E ι i).hom =
        @properCostandardSubmodule R _ I ⟨s⟩ L E ι i := by
      rw [@properCostandardι_hom R _ I ⟨s⟩ L E ι i, Submodule.range_subtype]
    -- The new proper costandard lies in the original pseudocostandard.
    obtain ⟨b, hb, -⟩ :=
      (existsUnique_comp_pseudocostandardι_iff E i (@properCostandardι R _ I ⟨s⟩ L E ι i)).mpr
        (fun j hij f ↦ @properCostandardι_comp_eq_zero R _ I ⟨s⟩ L E ι i j
          (hle j hij.le) f (hι j hij f))
    obtain ⟨c, hc⟩ := (isIso_pseudocostandardComparison_iff E i).mp inferInstance
    rw [← hr]
    refine (range_le_properCostandardSubmodule_iff ι i _).mpr ?_
    intro j hj f hf
    by_cases hji : s j i
    · have hnot : ¬ j ≤ i := fun hj' ↦
        hj (lt_of_le_not_ge hj' fun hij ↦ hle j hij hji)
      rw [← hb, ← hc, Category.assoc, Category.assoc, costandardι_comp_eq_zero E i hnot,
        comp_zero, comp_zero]
    · exact @properCostandardι_comp_eq_zero R _ I ⟨s⟩ L E ι i j hji f hf

end TauCeti.StratifiedAlgebras
