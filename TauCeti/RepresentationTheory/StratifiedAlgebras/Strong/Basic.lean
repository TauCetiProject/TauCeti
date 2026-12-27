/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Dimension

/-!
# Left strong stratification

We use the projective dimension bound of left strong quasiheredity for standards
indexed by a preorder. This does not require division endomorphism rings. The bound
can be tested on all standard-filtered objects or on the kernels of the standard
projections. Both tests work over arbitrary rings with labelled projective covers.

## References

* V. Dlab and C. M. Ringel, *The module theoretical approach to quasi-hereditary algebras*
  (1992), Lemma 4.1 and §5.
* C. M. Ringel, [Iyama's finiteness theorem via strongly
  quasi-hereditary algebras](https://arxiv.org/abs/0912.5001), §4 and Appendix A1.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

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
theorem isLeftStronglyPrestandardlyStratified_iff_hasProjectiveDimensionLE_of_hasFiniteFlag :
    IsLeftStronglyPrestandardlyStratified D ↔ IsPrestandardlyStratified D ∧
      ∀ M : ModuleCat.{v} R, (ExactStructure.abelian _).hasFiniteFlag
        (standardObjects D.P Set.univ) M → HasProjectiveDimensionLE M 1 := by
  rw [IsLeftStronglyPrestandardlyStratified]
  apply and_congr_right'
  simpa only [Set.mem_univ, forall_const] using
    forall_hasProjectiveDimensionLT_standardQuotient_iff_forall_of_hasFiniteFlag D.P Set.univ 2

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
