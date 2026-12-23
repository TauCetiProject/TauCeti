/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.ProjectiveDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Ext

/-!
# Projective dimension bounds for standards and their flags

Strict bounds, including zero, pass from the standard quotients to all finite
flags with those factors. For a projective presentation the bound of one can
also be read from its trace kernel.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

/-- Any uniform projective dimension bound on a family of standards is equivalent
to the same bound on objects filtered by that family. -/
theorem hasProjectiveDimensionLT_standardQuotient_iff [LE I] (P : I → ModuleCat.{v} R)
    (s : Set I) (d : ℕ) :
    (∀ i ∈ s, HasProjectiveDimensionLT (standardQuotient P i) d) ↔
      ∀ M : ModuleCat.{v} R, (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M →
        HasProjectiveDimensionLT M d := by
  rw [← ExactStructure.forall_hasProjectiveDimensionLT_iff_forall_of_hasFiniteFlag]
  let Q : ObjectProperty (ModuleCat.{v} R) := fun X ↦ HasProjectiveDimensionLT X d
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e h ↦ @hasProjectiveDimensionLT_of_iso _ _ _ _ _ e d h⟩
  change _ ↔ standardObjects P s ≤ Q
  rw [standardObjects, ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
  exact ⟨fun h i ↦ h i i.property, fun h i hi ↦ h ⟨i, hi⟩⟩

/-- The projective dimension bound of one for a standard quotient is equivalent
to projectivity of its trace kernel when the presenting module is projective. -/
theorem hasProjectiveDimensionLE_one_standardQuotient_iff [LE I] (P : I → ModuleCat.{v} R)
    (i : I) [Projective (P i)] :
    HasProjectiveDimensionLE (standardQuotient P i) 1 ↔
      Projective (ModuleCat.of R (standardKernel P i)) :=
  ((standardKernel P i).shortExact_quotientShortComplex.hasProjectiveDimensionLT_X₃_iff
    0 inferInstance).trans projective_iff_hasProjectiveDimensionLT_one.symm

end TauCeti.StratifiedAlgebras
