/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.End
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.ProjectiveFlag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Restriction

/-!
# Prestandard stratification by labelled projective covers

A prestandard stratification requires the kernel of each standard projection to have
a finite flag by standards with strictly higher labels. For a partial order this is
standard stratification. Quasiheredity adds the division condition on standard ends.

The kernel condition is equivalent to the conjunction of two tests:

* every labelled projective cover is standard-filtered;
* nonzero first extensions between standards strictly increase the label.

The forward implication uses the standard presentation. For the converse, first
remove the final standard from a flag of the projective cover. Then restrict the
remaining flag to the strict upper set by testing maps into excluded standards.

This is the projective-cover version of the admissibility criterion for homological
systems. The proof does not pass from a flag of the regular module to its summands.

## References

* O. Mendoza, C. Sáenz and C. Xi, [Homological systems in module categories over
  pre-ordered sets](https://doi.org/10.1093/qmath/han003), §§3–5.
* R. Bautista, E. Pérez and L. Salmerón,
  [Homological systems and bocses](https://arxiv.org/abs/2012.13781), Definition 1.7.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w}

section Preorder

variable [Preorder I] (D : LabelledCovers.{u, v} R I)

/-- A prestandard stratification of the labelled covers. Different simple labels
in the same stratum are all excluded from a strictly higher flag. -/
def IsPrestandardlyStratified : Prop :=
  ∀ i, (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (Set.Ioi i))
    (ModuleCat.of R (standardKernel D.P i))

/-- The higher standard flag condition on each trace kernel. -/
theorem isPrestandardlyStratified_def :
    IsPrestandardlyStratified D ↔
      ∀ i, (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (Set.Ioi i))
        (ModuleCat.of R (standardKernel D.P i)) :=
  Iff.rfl

variable {D}

/-- Finite generation of the trace kernels follows from the higher standard flags. -/
theorem IsPrestandardlyStratified.finite_standardKernel (h : IsPrestandardlyStratified D)
    (i : I) : Module.Finite R (standardKernel D.P i) := by
  exact finite_of_hasFiniteFlag_standardObjects D.P (fun _ _ ↦ inferInstance)
    ((isPrestandardlyStratified_def D).mp h i)

/-- The projective at `i` has a flag by standards at labels at least `i`. -/
theorem IsPrestandardlyStratified.hasFiniteFlag_P
    (h : IsPrestandardlyStratified D) (i : I) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (Set.Ici i)) (D.P i) :=
  hasFiniteFlag_of_standardKernel D.P Set.self_mem_Ici
    ((ExactStructure.abelian _).hasFiniteFlag_monotone
      (standardObjects_monotone D.P Set.Ioi_subset_Ici_self) _ (h i))

/-- View the triangular flag of the projective as a flag indexed by all simple labels. -/
theorem IsPrestandardlyStratified.hasFiniteFlag_standardQuotient_P
    (h : IsPrestandardlyStratified D) (i : I) :
    (ExactStructure.abelian _).hasFiniteFlag
      (ObjectProperty.ofObj (standardQuotient D.P)).isoClosure (D.P i) := by
  refine (ExactStructure.abelian _).hasFiniteFlag_monotone ?_ _ (h.hasFiniteFlag_P i)
  intro M hM
  obtain ⟨j, _, e⟩ := (standardObjects_iff D.P).mp hM
  exact ⟨_, ⟨j⟩, e⟩

variable [HasExt.{t} (ModuleCat.{v} R)]

variable (D)

/-- **Projective flag criterion for prestandard stratification** over a preorder.
The projective flags in the test have no order restriction on their factors. -/
theorem isPrestandardlyStratified_iff :
    IsPrestandardlyStratified D ↔
      (∀ i, (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ) (D.P i)) ∧
      ∀ i j, ¬ i < j → ∀ x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) 1,
        x = 0 := by
  constructor
  · intro h
    exact ⟨fun i ↦ (ExactStructure.abelian _).hasFiniteFlag_monotone
      (standardObjects_monotone D.P (Set.subset_univ _)) _ (h.hasFiniteFlag_P i),
      fun i _ hij ↦ ext_eq_zero_of_hasFiniteFlag D.P (h i) (fun _ _ _ ↦ inferInstance) hij⟩
  · rintro ⟨hp, he⟩ i
    refine hasFiniteFlag_standardObjects_Ioi_standardKernel_of_ext_eq_zero D.P i
      ((hasFiniteFlag_P_iff D i).mp (hp i)).2 ?_
    rintro k (rfl | hk) j hj
    · exact he _ _ hj
    · exact he _ _ fun hkj ↦ hj (lt_trans hk hkj)

end Preorder

variable [PartialOrder I] (D : LabelledCovers.{u, v} R I)

/-- Standard stratification for a partial order on the individual simple labels. -/
abbrev IsStandardlyStratified : Prop := IsPrestandardlyStratified D

/-- Quasiheredity for the specified partial order, with no splitness requirement. -/
def IsQuasihereditary : Prop := IsStandardlyStratified D ∧ HasDivisionStandardEnds D

/-- The flag and division conditions defining quasiheredity. -/
theorem isQuasihereditary_def :
    IsQuasihereditary D ↔ IsStandardlyStratified D ∧ HasDivisionStandardEnds D :=
  Iff.rfl

/-- For finite-length standards, diagonal multiplicity one detects the division
condition in the definition of quasiheredity. -/
theorem isQuasihereditary_iff_jordanHolderMultiplicity_eq_one
    [∀ i, IsNoetherian R (standardQuotient D.P i)]
    [∀ i, IsArtinian R (standardQuotient D.P i)] :
    IsQuasihereditary D ↔ IsStandardlyStratified D ∧
      ∀ i, jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 :=
  and_congr_right' (hasDivisionStandardEnds_iff_jordanHolderMultiplicity_eq_one D)

end TauCeti.StratifiedAlgebras
