/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Basic
import TauCeti.Algebra.Category.FGModuleCat.Exact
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
abbrev standardObjects (s : Set I) : ObjectProperty (ModuleCat.{v} R) :=
  ObjectProperty.ofObjOn (standardQuotient P) s

/-- Membership means that some allowed label presents the module as a standard. -/
theorem standardObjects_iff {s : Set I} {M : ModuleCat.{v} R} :
    standardObjects P s M ↔ ∃ j ∈ s, Nonempty (M ≅ standardQuotient P j) :=
  ObjectProperty.ofObjOn_iff (standardQuotient P)

/-- A finite flag by standards with labels in `s` gives a finitely generated module
when the generating modules at those labels are finitely generated. -/
theorem finite_of_hasFiniteFlag_standardObjects {s : Set I}
    (hP : ∀ i ∈ s, Module.Finite R (P i)) {M : ModuleCat.{v} R}
    (h : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M) :
    Module.Finite R M := by
  refine ExactStructure.hasFiniteFlag_le (isExtensionClosed_finiteModules R) ?_ _ h
  intro X hX
  obtain ⟨j, hj, ⟨e⟩⟩ := (standardObjects_iff P).mp hX
  have := hP j hj
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- A flag by finite-length standards has finite length. It suffices to check
the standards at labels allowed in this flag. -/
theorem isFiniteLength_of_hasFiniteFlag_standardObjects {s : Set I}
    (hlen : ∀ i ∈ s, IsFiniteLength R (standardQuotient P i)) {M : ModuleCat.{v} R}
    (h : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M) :
    IsFiniteLength R M := by
  rw [← ModuleCat.isFiniteLength_iff]
  refine ExactStructure.hasFiniteFlag_le_of_isClosedUnderExtensions
    (Q := ModuleCat.isFiniteLength R) ?_ _ h
  intro X hX
  obtain ⟨i, hi, ⟨e⟩⟩ := (standardObjects_iff P).mp hX
  exact (ModuleCat.isFiniteLength R).prop_of_iso e.symm ((ModuleCat.isFiniteLength_iff _).mpr
    (hlen i hi))

/-- Each allowed standard belongs to the family. -/
theorem standardObjects_standardQuotient {s : Set I} {j : I} (hj : j ∈ s) :
    standardObjects P s (standardQuotient P j) :=
  ObjectProperty.ofObjOn_apply (standardQuotient P) hj

/-- Standards over a union are exactly those in either family. -/
theorem standardObjects_union (s t : Set I) :
    standardObjects P (s ∪ t) = standardObjects P s ⊔ standardObjects P t := by
  unfold standardObjects ObjectProperty.ofObjOn
  rw [← ObjectProperty.isoClosure_sup]
  apply congrArg ObjectProperty.isoClosure
  funext M
  simp only [ObjectProperty.prop_sup_iff, ObjectProperty.ofObj_iff, Subtype.exists,
    exists_prop, Set.mem_union, or_and_right, exists_or]

/-- Split the standard family into the labels in a set and those outside it. -/
theorem standardObjects_univ_eq_sup_compl (s : Set I) :
    standardObjects P Set.univ = standardObjects P s ⊔ standardObjects P sᶜ := by
  rw [← standardObjects_union, Set.union_compl_self]

/-- Enlarging the allowed label set preserves membership in the standard family. -/
theorem standardObjects_monotone : Monotone (standardObjects P) :=
  ObjectProperty.ofObjOn_monotone (standardQuotient P)

/-- If every candidate indexed by `s` is a quotient of the corresponding projective
and every label in `s` is excluded at `i`, every map from a module filtered by these
candidates to the standard quotient at `i` vanishes. -/
theorem hom_eq_zero_of_hasFiniteFlag_quotients (i : I) {V : I → ModuleCat.{v} R}
    {s : Set I} {M : ModuleCat.{v} R} {E : ExactStructure (ModuleCat.{v} R)}
    (hM : E.hasFiniteFlag (ObjectProperty.ofObjOn V s) M)
    (hs : ∀ j ∈ s, ¬ j ≤ i) (hp : ∀ j ∈ s, Projective (P j))
    (hq : ∀ j ∈ s, ∃ q : P j ⟶ V j, Epi q)
    (f : M ⟶ standardQuotient P i) : f = 0 := by
  refine hM.hom_eq_zero ?_ f
  intro Z hZ g
  obtain ⟨j, hj, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff V).mp hZ
  obtain ⟨q, hq⟩ := hq j hj
  have := hp j hj
  exact (comp_eq_zero_iff_of_epi (q ≫ e.inv)).mp
    (hom_standardQuotient_eq_zero P i j (hs j hj) _)
/-- A flag by standards from `s` has no maps to a standard whose label lies
above none of the labels in `s`. -/
theorem hom_eq_zero_of_hasFiniteFlag_standardObjects {s : Set I} {M : ModuleCat.{v} R}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M)
    (hp : ∀ i ∈ s, Projective (P i)) {j : I} (hj : ∀ i ∈ s, ¬ i ≤ j)
    (f : M ⟶ standardQuotient P j) : f = 0 := by
  exact hom_eq_zero_of_hasFiniteFlag_quotients P j hM hj hp
    (fun i _ ↦ ⟨standardQuotientπ P i, inferInstance⟩) f

/-- Adjoining the standard quotient to a flag of the kernel gives a flag of the
generating module. -/
theorem hasFiniteFlag_of_standardKernel {s : Set I} {i : I} (hi : i ∈ s)
    (h : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s)
      (ModuleCat.of R (standardKernel P i))) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) (P i) := by
  apply ObjectProperty.prop_X₂_of_shortExact _
    (standardKernel P i).shortExact_quotientShortComplex h
  exact (ExactStructure.abelian _).le_hasFiniteFlag _ _
    (standardObjects_standardQuotient P hi)

end TauCeti.StratifiedAlgebras
