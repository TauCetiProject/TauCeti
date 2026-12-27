/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Dominance

/-!
# Distinctness of Specht modules

The rational Specht modules of two partitions of the same integer are isomorphic only when their
shapes agree.  This is the irredundancy half of the classification of the irreducible
representations of the symmetric group.

Composing an isomorphism `S^μ ≅ S^ν` with the inclusion `S^ν ↪ M^ν` gives a nonzero intertwiner.
By `TauCeti.dominates_of_intertwiningMap_ne_zero`, `μ` dominates `ν`. Applying the same argument
to the inverse gives equality by antisymmetry.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

open CategoryTheory

/-- An isomorphism from `S^μ` to `S^ν` forces `μ` to dominate `ν`. -/
private theorem dominates_of_spechtModule_iso {n : ℕ} {μ ν : n.Partition}
    (i : spechtModule (R := ℚ) μ ≅ spechtModule (R := ℚ) ν) : μ.Dominates ν := by
  let toDiagram (D : YoungDiagram) :
      Representation.Equiv (spechtModule (R := ℚ) (shapePartition D)).ρ
        (spechtSubrepresentation (R := ℚ) D).toRepresentation :=
    spechtSubrepresentationCongr (ofPartition_shapePartition D)
      (YoungDiagram.card_ofPartition (shapePartition D)).symm rfl
  -- Write the target as a diagram to precompose its inclusion with the isomorphism.
  obtain ⟨f, hf⟩ : ∃ f : Representation.IntertwiningMap (spechtModule (R := ℚ) μ).ρ
      (permutationModule (R := ℚ) ν).ρ, f ≠ 0 := by
    obtain ⟨⟨D, rfl⟩, hD⟩ := YoungDiagram.equivPartition.surjective ν
    obtain rfl := (toPartition_eq_shapePartition D).symm.trans hD
    let e := (FDRep.isoToEquiv i).trans (toDiagram D)
    let precomp := (e.intertwiningMapCongr
      (.refl (permutationModule (R := ℚ) (shapePartition D)).ρ)).symm
    refine ⟨precomp (spechtSubrepresentation (R := ℚ) D).subtype, precomp.map_ne_zero_iff.mpr ?_⟩
    exact (Subrepresentation.subtype_eq_zero_iff _).not.mpr (spechtSubrepresentation_ne_bot D)
  -- Dominance takes a diagram at the source and a partition at the target.
  obtain ⟨⟨D, rfl⟩, hD⟩ := YoungDiagram.equivPartition.surjective μ
  obtain rfl := (toPartition_eq_shapePartition D).symm.trans hD
  let e := (toDiagram D).intertwiningMapCongr (.refl (permutationModule (R := ℚ) ν).ρ)
  exact dominates_of_intertwiningMap_ne_zero (lam := D) ν (e.map_ne_zero_iff.mpr hf)

/-- **Specht modules have distinct partition labels.** Two rational Specht modules for `Sₙ` are
isomorphic if and only if their indexing partitions are equal. -/
@[simp]
theorem spechtModule_iso_iff {n : ℕ} (μ ν : n.Partition) :
    Nonempty (spechtModule (R := ℚ) μ ≅ spechtModule (R := ℚ) ν) ↔ μ = ν := by
  constructor
  · rintro ⟨i⟩
    exact (dominates_of_spechtModule_iso i).antisymm
      (dominates_of_spechtModule_iso i.symm)
  · rintro rfl
    exact ⟨Iso.refl _⟩

end TauCeti
