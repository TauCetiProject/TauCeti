/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Flag
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Comparison

/-!
# Weak proper stratification

A prestandard stratification is weakly proper if each standard has a flag by
proper standards from its stratum. In a preorder the interval `Set.Icc i i` is the
whole stratum of `i`. For a partial order it consists of `i` alone.

The trace constructions already give the head and support conditions for both
families. The extra flag condition can be checked on the comparison kernels.
It lets us refine standard flags without introducing any new strata.

## References

* A. Frisk,
  [Two-step tilting for standardly stratified algebras](https://admjournal.luguniv.edu.ua/index.php/adm/article/download/998/527),
  §2.1, p. 40, (wPS1)–(wPS4) and the partial-order convention.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

open ExactStructure

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

section Preorder

variable [Preorder I] (D : LabelledCovers.{u, v} R I)

/-- A prestandard stratification in which every standard is filtered by proper
standards with labels equivalent to its own. -/
def IsWeaklyProperlyStratified : Prop :=
  IsPrestandardlyStratified D ∧ ∀ i,
    filteredBy (properStandard D) (Set.Icc i i) (standardQuotient D.P i)

/-- The two flag conditions defining weak proper stratification. -/
theorem isWeaklyProperlyStratified_def :
    IsWeaklyProperlyStratified D ↔ IsPrestandardlyStratified D ∧ ∀ i,
      filteredBy (properStandard D) (Set.Icc i i) (standardQuotient D.P i) :=
  Iff.rfl

/-- It suffices to filter the kernel of each comparison with the proper standard. -/
theorem isWeaklyProperlyStratified_iff_filteredBy_properStandardKernel :
    IsWeaklyProperlyStratified D ↔ IsPrestandardlyStratified D ∧ ∀ i,
      filteredBy (properStandard D) (Set.Icc i i) (ModuleCat.of R (properStandardKernel D i)) := by
  simp only [isWeaklyProperlyStratified_def, filteredBy_properStandard_standardQuotient_iff,
    Set.mem_Icc, le_refl, and_self, true_and]

/-- Weak proper stratification is equivalent to prestandard stratification and
refinability of standard flags over every union of strata. In particular, taking
the full label set gives the inclusion of the two filtered categories. -/
theorem isWeaklyProperlyStratified_iff_filteredBy_le :
    IsWeaklyProperlyStratified D ↔ IsPrestandardlyStratified D ∧
      ∀ s : Set I, (∀ i ∈ s, Set.Icc i i ⊆ s) →
        filteredBy (standardQuotient D.P) s ≤ filteredBy (properStandard D) s := by
  rw [isWeaklyProperlyStratified_def]
  apply and_congr_right'
  constructor
  · intro h s hs
    exact filteredBy_le_iff.mpr fun i hi ↦ filteredBy_mono (hs i hi) _ (h i)
  · intro h i
    have hs : ∀ j ∈ Set.Icc i i, Set.Icc j j ⊆ Set.Icc i i :=
      fun _ hij _ hjk ↦ ⟨hij.1.trans hjk.1, hjk.2.trans hij.2⟩
    exact h _ hs _ (filteredBy_apply (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))

/-- If each standard is already its proper standard, one-step flags witness weak
proper stratification, even when a stratum contains several labels. -/
theorem IsPrestandardlyStratified.isWeaklyProperlyStratified_of_isIso_properStandardπ
    {D : LabelledCovers.{u, v} R I} (h : IsPrestandardlyStratified D)
    (he : ∀ i, IsIso (properStandardπ D i)) : IsWeaklyProperlyStratified D := by
  refine ⟨h, fun i ↦ ?_⟩
  have := he i
  exact (filteredBy (properStandard D) (Set.Icc i i)).prop_of_iso (asIso (properStandardπ D i)).symm
    (filteredBy_apply ⟨le_rfl, le_rfl⟩)

end Preorder

variable [PartialOrder I] (D : LabelledCovers.{u, v} R I)

/-- Proper stratification for a partial order on individual simple labels. -/
abbrev IsProperlyStratified : Prop := IsWeaklyProperlyStratified D

/-- For a partial order the only allowed proper standard at `i` is the one at `i`. -/
theorem isProperlyStratified_iff :
    IsProperlyStratified D ↔ IsStandardlyStratified D ∧ ∀ i,
      filteredBy (properStandard D) {i} (standardQuotient D.P i) := by
  simp only [IsProperlyStratified, isWeaklyProperlyStratified_def, Set.Icc_self,
    IsStandardlyStratified]

/-- In a quasihereditary structure each comparison is an isomorphism, so a flag
with one factor at each label witnesses proper stratification. -/
theorem IsQuasihereditary.isProperlyStratified {D : LabelledCovers.{u, v} R I}
    (h : IsQuasihereditary D) : IsProperlyStratified D := by
  obtain ⟨hs, he⟩ := (isQuasihereditary_def D).mp h
  exact hs.isWeaklyProperlyStratified_of_isIso_properStandardπ
    ((hasDivisionStandardEnds_iff_isIso_properStandardπ D).mp he)

end TauCeti.StratifiedAlgebras
