/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic

/-!
# Left strong stratification

We use the projective dimension bound of left strong quasiheredity for standards
indexed by a preorder. This does not require division endomorphism rings. The bound
can be tested on all standard-filtered objects or on the kernels of the standard
projections. Both tests work over arbitrary rings with labelled projective covers.

## References

* C. M. Ringel, [Iyama's finiteness theorem via strongly
  quasi-hereditary algebras](https://arxiv.org/abs/0912.5001), §4 and Appendix A1.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

/-- Any uniform projective dimension bound on a family of standards is equivalent
to the same bound on objects filtered by that family. -/
theorem hasProjectiveDimensionLE_standardQuotient_iff [LE I] (P : I → ModuleCat.{v} R)
    (s : Set I) (d : ℕ) :
    (∀ i ∈ s, HasProjectiveDimensionLE (standardQuotient P i) d) ↔
      ∀ M : ModuleCat.{v} R, (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M →
        HasProjectiveDimensionLE M d := by
  constructor
  · intro h M hM
    let := HasExt.standard (ModuleCat.{v} R)
    apply (hasProjectiveDimensionLT_iff M (d + 1)).mpr
    intro n hn N x
    by_contra hx
    obtain ⟨i, hi, y, hy⟩ := exists_standardQuotient_ext_ne_zero hM hx
    have := h i hi
    exact hy (y.eq_zero_of_hasProjectiveDimensionLT (d + 1) hn)
  · intro h i hi
    exact h _ ((ExactStructure.abelian _).le_hasFiniteFlag _ _
      (standardObjects_standardQuotient P hi))

/-- The projective dimension bound of one for a standard quotient is equivalent
to projectivity of its trace kernel when the presenting module is projective. -/
theorem hasProjectiveDimensionLE_one_standardQuotient_iff [LE I] (P : I → ModuleCat.{v} R)
    (i : I) [Projective (P i)] :
    HasProjectiveDimensionLE (standardQuotient P i) 1 ↔
      Projective (ModuleCat.of R (standardKernel P i)) :=
  ((standardKernel P i).shortExact_quotientShortComplex.hasProjectiveDimensionLT_X₃_iff
    0 inferInstance).trans projective_iff_hasProjectiveDimensionLT_one.symm

section Preorder

variable [Preorder I] (D : LabelledCovers.{u, v} R I)

/-- A prestandard stratification whose standards have projective dimension at most one. -/
def IsLeftStronglyPrestandardlyStratified : Prop :=
  IsPrestandardlyStratified D ∧ ∀ i, HasProjectiveDimensionLE (standardQuotient D.P i) 1

/-- The prestandard and projective dimension conditions defining left strong stratification. -/
theorem isLeftStronglyPrestandardlyStratified_def :
    IsLeftStronglyPrestandardlyStratified D ↔ IsPrestandardlyStratified D ∧
      ∀ i, HasProjectiveDimensionLE (standardQuotient D.P i) 1 :=
  Iff.rfl

/-- Left strong prestandard stratification can be tested on all standard flags. -/
theorem isLeftStronglyPrestandardlyStratified_iff_hasFiniteFlag :
    IsLeftStronglyPrestandardlyStratified D ↔ IsPrestandardlyStratified D ∧
      ∀ M : ModuleCat.{v} R, (ExactStructure.abelian _).hasFiniteFlag
        (standardObjects D.P Set.univ) M → HasProjectiveDimensionLE M 1 := by
  rw [IsLeftStronglyPrestandardlyStratified, ← hasProjectiveDimensionLE_standardQuotient_iff]
  simp only [Set.mem_univ, forall_const]

/-- In a prestandard stratification, the left strong condition is equivalent to
projectivity of all the standard kernels. -/
theorem isLeftStronglyPrestandardlyStratified_iff_projective :
    IsLeftStronglyPrestandardlyStratified D ↔ IsPrestandardlyStratified D ∧
      ∀ i, Projective (ModuleCat.of R (standardKernel D.P i)) :=
  and_congr_right' (forall_congr' fun i ↦
    hasProjectiveDimensionLE_one_standardQuotient_iff D.P i)

end Preorder

variable [PartialOrder I] (D : LabelledCovers.{u, v} R I)

/-- Left strong quasiheredity for a partial order on the individual labels. -/
def IsLeftStronglyQuasihereditary : Prop :=
  IsLeftStronglyPrestandardlyStratified D ∧ HasDivisionStandardEnds D

/-- For a partial order, the division condition upgrades left strong prestandard
stratification to left strong quasiheredity. -/
theorem isLeftStronglyQuasihereditary_def :
    IsLeftStronglyQuasihereditary D ↔
      IsLeftStronglyPrestandardlyStratified D ∧ HasDivisionStandardEnds D :=
  Iff.rfl

/-- Left strong quasiheredity is quasiheredity with projective dimension at most
one for all standards. -/
theorem isLeftStronglyQuasihereditary_iff :
    IsLeftStronglyQuasihereditary D ↔ IsQuasihereditary D ∧
      ∀ i, HasProjectiveDimensionLE (standardQuotient D.P i) 1 := by
  rw [IsLeftStronglyQuasihereditary, IsLeftStronglyPrestandardlyStratified, isQuasihereditary_def]
  exact and_right_comm

end TauCeti.StratifiedAlgebras
