/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.RegularFlag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.HomologicalSystem
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.End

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

/-- Standard endomorphisms form a local ring. The nonunits are precisely the kernel
of the action on the simple head. -/
theorem isLocalRing_end_standardQuotient [LE I] (D : LabelledCovers.{u, v} R I)
    (i : I) (hi : i ≤ i) : IsLocalRing (End (standardQuotient D.P i)) := by
  have := (standardHeadEndHom D i hi).domain_nontrivial
  refine IsLocalRing.of_nonunits_add fun f g hf hg ↦ ?_
  have h := standardHeadEndHom_eq_zero_iff D i hi
  exact (h _).mp (by rw [map_add, (h f).mpr hf, (h g).mpr hg, add_zero])

section

variable [Preorder I] (D : LabelledCovers.{u, v} R I) [HasExt.{t} (ModuleCat.{v} R)]

/-- For trace standards the only remaining homological system axiom is the
first-extension test. -/
theorem isHomologicalSystem_standardQuotient_iff :
    IsHomologicalSystem.{_, _, _, t} (standardQuotient D.P) ↔
      ∀ i j, ¬ i < j → ∀ x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) 1,
        x = 0 := by
  refine ⟨fun h ↦ h.ext_eq_zero, fun h ↦ ⟨?_, ?_, ?_, h⟩⟩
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
      (ObjectProperty.ofObj (standardQuotient D.P))).IsStableUnderRetracts :=
  isStableUnderRetracts_hasFiniteFlag_of_ext _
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
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj (standardQuotient D.P))
        (ModuleCat.of R R) ↔
      ∀ i, (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj (standardQuotient D.P))
        (D.P i) := by
  have := isStableUnderRetracts_hasFiniteFlag_standardQuotient D he
  exact D.hasFiniteFlag_regular_iff _ _

end TauCeti.StratifiedAlgebras
