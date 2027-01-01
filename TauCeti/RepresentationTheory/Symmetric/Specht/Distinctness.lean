/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Dominance

/-!
# Distinctness of Specht modules

`TauCeti.spechtModule_iso_iff` states that the rational Specht modules of two partitions of the
same integer are isomorphic if and only if the partitions are equal. This is the irredundancy
half of the classification of the irreducible representations of the symmetric group.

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
        (spechtSubrepresentation (R := ℚ) D).toRepresentation := by
    have hid : (finCongr (rfl : D.card = D.card)).permCongrHom.toMonoidHom =
        MonoidHom.id (Equiv.Perm (Fin D.card)) := by
      ext σ x
      simp only [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
        finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, MonoidHom.id_apply]
    simpa only [spechtModule, FDRep.of_ρ', hid, MonoidHom.comp_id] using
      spechtSubrepresentationCongr (R := ℚ) (ofPartition_shapePartition D)
        (YoungDiagram.card_ofPartition (shapePartition D)).symm rfl
  -- Precomposing the inclusion `S^ν ↪ M^ν` with `i` gives a nonzero map and hence dominance.
  -- Applying the same argument to the inverse gives the other direction.
  obtain ⟨f, hf⟩ : ∃ f : Representation.IntertwiningMap (spechtModule (R := ℚ) μ).ρ
      (permutationModule (R := ℚ) ν).ρ, f ≠ 0 := by
    obtain ⟨⟨D, rfl⟩, hD⟩ := YoungDiagram.equivPartition.surjective ν
    simp only [YoungDiagram.equivPartition, Equiv.coe_fn_mk, toPartition_eq_shapePartition] at hD
    subst ν
    let e := (FDRep.isoToEquiv i).trans (toDiagram D)
    let precomp := (e.intertwiningMapCongr
      (.refl (permutationModule (R := ℚ) (shapePartition D)).ρ)).symm
    refine ⟨precomp (spechtSubrepresentation (R := ℚ) D).subtype, precomp.map_ne_zero_iff.mpr ?_⟩
    exact (Subrepresentation.subtype_eq_zero_iff _).not.mpr (spechtSubrepresentation_ne_bot D)
  -- Dominance takes a diagram at the source and a partition at the target.
  obtain ⟨⟨D, rfl⟩, hD⟩ := YoungDiagram.equivPartition.surjective μ
  simp only [YoungDiagram.equivPartition, Equiv.coe_fn_mk, toPartition_eq_shapePartition] at hD
  subst μ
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
