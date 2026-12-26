/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.DimensionOrbit

/-!
# Numbering the indecomposable classes of a representation-finite arrow

Order dimension vectors by determinant, starting at the sink simple. The branch
bijection identifies the classes with the distinct vectors, so this gives an
index in a finite interval without choosing representatives. The index detects
exactly when the structure map of an indecomposable is epic.

This numbering tracks the exceptional objects in the argument for the period
in Dowbor, Ringel and Simson, *Hereditary artinian rings of finite representation
type*, LNM 832 (1980), Proposition 1, p. 233.
-/

public section

open CategoryTheory Comma

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}} (h : M.FiniteLeft) (hf : Finite (M.IndecomposableClasses h))

/-- The position of an indecomposable class in determinant order, starting at zero. -/
noncomputable def indecomposableIndexEquiv :
    M.IndecomposableClasses h ≃ Fin (Nat.card (M.IndecomposableClasses h)) := by
  let seq := isReflectionSequence_rightDualLeftDimensions h hf (card_indecomposable_pos h hf)
  have hl : (indecomposableVectors (M.tensorFunctor h)).ncard ≤
      (M.rightDualLeftDimensions (Nat.card (M.IndecomposableClasses h))).length := by
    rw [length_rightDualLeftDimensions]
    exact ncard_indecomposableVectors_le_card hf
  exact (seq.branchEquiv (isDimensionSequence_rightDualLeftDimensions h hf)).trans
    ((Set.equivOfEq (indecomposableVectors_eq_branchSystem h hf).symm).trans
      ((Equiv.ofBijective _ (seq.branchIndex_bijective (finite_indecomposableVectors hf) hl)).trans
        (finCongr (seq.card_indecomposable_eq_ncard hl).symm)))

/-- The index of a representative is the number of strict predecessors of its vector. -/
@[simp]
theorem indecomposableIndexEquiv_toSkeleton
    (X : ObjectProperty.FullSubcategory (Indecomposable (C := Comma (M.tensorFunctor h) (𝟭 _)))) :
    (indecomposableIndexEquiv h hf (toSkeleton X)).val =
      branchIndex (indecomposableVectors (M.tensorFunctor h)) X.obj.dimensionVector := by
  simp only [indecomposableIndexEquiv, SetLike.coe_sort_coe, Equiv.trans_apply,
    Equiv.ofBijective_apply, finCongr_apply, Fin.cast_mk]
  rw [Set.equivOfEq_apply]
  simp

/-- The sink simple occupies position zero. -/
theorem indecomposableIndexEquiv_atSink :
    (indecomposableIndexEquiv h hf (toSkeleton ⟨_, indecomposable_atSink⟩)).val = 0 := by
  simp

/-- Only the sink simple occupies position zero. -/
theorem indecomposableIndexEquiv_eq_zero_iff (x : M.IndecomposableClasses h) :
    (indecomposableIndexEquiv h hf x).val = 0 ↔ x = toSkeleton ⟨_, indecomposable_atSink⟩ := by
  rw [← indecomposableIndexEquiv_atSink h hf, Fin.val_inj, Equiv.apply_eq_iff_eq]

/-- The horizontal unit vector occupies the last position. -/
theorem indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source
    {X : Comma (M.tensorFunctor h) (𝟭 _)}
    (hX : Indecomposable X) (hv : X.dimensionVector = (1, 0)) :
    (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val + 1 =
      Nat.card (M.IndecomposableClasses h) := by
  have seq := isReflectionSequence_rightDualLeftDimensions h hf (card_indecomposable_pos h hf)
  rw [indecomposableIndexEquiv_toSkeleton, seq.card_indecomposable_eq_ncard (by
    rw [length_rightDualLeftDimensions]
    exact ncard_indecomposableVectors_le_card hf)]
  exact hv.symm ▸ branchIndex_source_indecomposableVectors (finite_indecomposableVectors hf)

/-- Positive position is precisely the domain of the ordinary sink reflection
on indecomposables, where the structure map is epic. -/
theorem indecomposableIndexEquiv_pos_iff_epi {X : Comma (M.tensorFunctor h) (𝟭 _)}
    (hX : Indecomposable X) :
    0 < (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val ↔ Epi X.hom := by
  rw [Nat.pos_iff_ne_zero, ne_eq, indecomposableIndexEquiv_eq_zero_iff,
    ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso,
    FGModuleCat.epi_iff_not_iso_atSink _ hX]

end TauCeti.Species.Arrow
