/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal

/-!
# Standard flags

For a family of modules indexed by a relation, restrict the possible standard factors to
a set of labels. A flag by standards above a cut admits no maps to a standard outside
the cut when the generating modules are projective and the cut is upward closed.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] (P : I → ModuleCat.{v} R)

/-- Standard quotients with labels in `s`, up to isomorphism. -/
def standardObjects (s : Set I) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ ∃ j ∈ s, Nonempty (M ≅ standardQuotient P j)

/-- Membership means that some allowed label presents the module as a standard. -/
theorem standardObjects_iff {s : Set I} {M : ModuleCat.{v} R} :
    standardObjects P s M ↔ ∃ j ∈ s, Nonempty (M ≅ standardQuotient P j) := Iff.rfl

instance (s : Set I) : (standardObjects P s).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨j, hj, ⟨f⟩⟩
    exact ⟨j, hj, ⟨e.symm ≪≫ f⟩⟩

/-- Enlarging the allowed label set preserves membership in the standard family. -/
theorem standardObjects_mono : Monotone (standardObjects P) := by
  rintro s t h M ⟨j, hj, e⟩
  exact ⟨j, h hj, e⟩

/-- A flag by standards from `s` has no maps to a standard whose label lies
above none of the labels in `s`. -/
theorem hom_eq_zero_of_standardFlag {s : Set I} {M : ModuleCat.{v} R}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M)
    (hp : ∀ i ∈ s, Projective (P i)) {j : I} (hj : ∀ i ∈ s, ¬ i ≤ j)
    (f : M ⟶ standardQuotient P j) : f = 0 := by
  refine hM.hom_eq_zero ?_ f
  rintro Z ⟨i, hi, ⟨e⟩⟩ g
  have := hp i hi
  apply (comp_eq_zero_iff_of_epi e.inv).mp
  by_contra h
  exact hj i hi (le_of_standardQuotient_hom_ne_zero P h)

/-- Adjoining the standard quotient to a flag of the kernel gives a flag of the
generating module. -/
theorem hasFiniteFlag_of_standardKernel {s : Set I} {i : I} (hi : i ∈ s)
    (h : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s)
      (ModuleCat.of R (standardKernel P i))) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) (P i) := by
  apply ObjectProperty.prop_X₂_of_shortExact _
    (standardKernel P i).shortExact_quotientShortComplex h
  exact (ExactStructure.abelian _).le_hasFiniteFlag _ _ ⟨i, hi, ⟨Iso.refl _⟩⟩

end TauCeti.StratifiedAlgebras
