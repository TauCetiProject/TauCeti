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
theorem forall_hasProjectiveDimensionLT_standardQuotient_iff_forall_of_hasFiniteFlag
    [LE I] (P : I → ModuleCat.{v} R)
    (s : Set I) (d : ℕ) :
    (∀ i ∈ s, HasProjectiveDimensionLT (standardQuotient P i) d) ↔
      ∀ M : ModuleCat.{v} R, (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M →
        HasProjectiveDimensionLT M d := by
  rw [← ExactStructure.forall_hasProjectiveDimensionLT_iff_forall_of_hasFiniteFlag]
  refine ⟨fun h X hX ↦ ?_, fun h i hi ↦ h _ (standardObjects_standardQuotient P hi)⟩
  obtain ⟨i, hi, ⟨e⟩⟩ := (standardObjects_iff P).mp hX
  have := h i hi
  exact hasProjectiveDimensionLT_of_iso e.symm d

/-- The projective dimension bound of one for a standard quotient is equivalent
to projectivity of its trace kernel when the presenting module is projective. -/
theorem hasProjectiveDimensionLE_one_standardQuotient_iff [LE I] (P : I → ModuleCat.{v} R)
    (i : I) [Projective (P i)] :
    HasProjectiveDimensionLE (standardQuotient P i) 1 ↔
      Projective (ModuleCat.of R (standardKernel P i)) :=
  ((standardKernel P i).shortExact_quotientShortComplex.hasProjectiveDimensionLT_X₃_iff
    0 inferInstance).trans projective_iff_hasProjectiveDimensionLT_one.symm

end TauCeti.StratifiedAlgebras
