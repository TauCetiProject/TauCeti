/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Regular
public import TauCeti.RepresentationTheory.StratifiedAlgebras.HomologicalSystem
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.End
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag
import TauCeti.Algebra.Category.ModuleCat.Indecomposable

/-!
# Testing standard filtrations on the regular module

For trace standards, the Hom condition of a homological system is automatic.
The head action supplies local endomorphism rings even when the standards have
infinite length. Under the strict first-extension condition, standard flags on
all the labelled cover sources are therefore equivalent to one on the regular module.
-/

public section

namespace TauCeti.StratifiedAlgebras

open CategoryTheory CategoryTheory.Abelian

universe u v w t

variable {R : Type u} [Ring R] {I : Type w}

section

variable [Preorder I] (D : LabelledCovers.{u, v} R I) [HasExt.{t} (ModuleCat.{v} R)]

/-- For trace standards the only remaining homological system axiom is the
first-extension test. -/
theorem isHomologicalSystem_standardQuotient_iff :
    IsHomologicalSystem (standardQuotient D.P) ↔
      ∀ i j, ¬ i < j → ∀ x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) 1,
        x = 0 := by
  refine ⟨?_, fun he ↦ IsHomologicalSystem.of_ext_eq_zero ?_ ?_ ?_ he⟩
  · exact fun h i j hij ↦ h.ext_eq_zero i j hij
  · exact fun i ↦ (indecomposable_iff_isIndecomposableModule _).mpr
      (isIndecomposableModule_standardQuotient D i le_rfl)
  · exact fun i j ↦ (nonempty_iso_standardQuotient_iff D i le_rfl j).mp
  · exact fun _ _ hij _ ↦ by_contra fun hf ↦ hij (le_of_standardQuotient_hom_ne_zero D.P hf)

/-- The first-extension test makes standard-filtered modules closed under summands,
with no length hypothesis on the standards. -/
theorem isStableUnderRetracts_hasFiniteFlag_standardQuotient
    (he : ∀ i j, ¬ i < j → ∀ x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) 1,
      x = 0) :
    ((ExactStructure.abelian _).hasFiniteFlag
      (standardObjects D.P Set.univ)).IsStableUnderRetracts := by
  rw [standardObjects, ObjectProperty.ofObjOn_univ, ExactStructure.hasFiniteFlag_isoClosure]
  exact ExactStructure.isStableUnderRetracts_hasFiniteFlag_of_ext_eq_zero _
    (fun i ↦ isLocalRing_end_standardQuotient D i le_rfl)
    ((isHomologicalSystem_standardQuotient_iff D).mpr he).hom_eq_zero he

end

variable [Preorder I]

/-- Under the strict first-extension condition, it suffices to test a standard
filtration on the left regular module instead of all the labelled projectives. -/
theorem hasFiniteFlag_standardQuotient_regular_iff (D : LabelledCovers.{u, u} R I)
    [HasExt.{t} (ModuleCat.{u} R)]
    (he : ∀ i j, ¬ i < j → ∀ x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) 1,
      x = 0) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ)
        (ModuleCat.of R R) ↔
      ∀ i, (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ)
        (D.P i) := by
  have := isStableUnderRetracts_hasFiniteFlag_standardQuotient D he
  exact D.prop_regular_iff ((ExactStructure.abelian _).hasFiniteFlag
    (standardObjects D.P Set.univ))

end TauCeti.StratifiedAlgebras
