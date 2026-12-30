/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Cover
import TauCeti.CategoryTheory.Abelian.Projective.SimpleHead

/-!
# Division endomorphisms of standard modules

At any label satisfying `i ≤ i`, the action of endomorphisms of the standard module on its
simple head gives a surjective ring homomorphism whose kernel consists of the nonunits.
The action is faithful exactly when the standard has division endomorphisms. In this case
it identifies the two endomorphism spaces over any commutative base. For a finite-length
standard, faithfulness is equivalent to multiplicity one of the head.

The family predicate `HasDivisionStandardEnds` expresses the endomorphism condition for
quasiheredity independently of any flag condition or splitting hypothesis. The family
criterion applies [Dlab and Ringel](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
Lemma 1.6(i)–(ii), in the generality of the pointwise result in `Standard.Cover`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

section

variable [LE I]
  (D : LabelledCovers.{u, v} R I) (i : I)

/-- The division condition on standard endomorphisms, without a splitness assumption. -/
def HasDivisionStandardEnds : Prop :=
  ∀ i, (¬ IsZero (standardQuotient D.P i)) ∧
    ∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f

/-- The pointwise conditions defining division endomorphisms for a family of standards. -/
theorem hasDivisionStandardEnds_def :
    HasDivisionStandardEnds D ↔ ∀ i, (¬ IsZero (standardQuotient D.P i)) ∧
      ∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f :=
  Iff.rfl

end

/-- The division condition passes between arbitrary relations with isomorphic
labelled standard quotients. -/
theorem HasDivisionStandardEnds.of_nonempty_iso_standardQuotient
    {D : LabelledCovers.{u, v} R I} [r : LE I]
    (h : HasDivisionStandardEnds D)
    (s : LE I) (e : ∀ i, Nonempty ((letI := r; standardQuotient D.P i) ≅
      (letI := s; standardQuotient D.P i))) :
    letI := s; HasDivisionStandardEnds D := by
  let := r
  apply (letI := s; hasDivisionStandardEnds_def D).mpr
  intro i
  have he : (letI := r; standardQuotient D.P i) = (letI := s; standardQuotient D.P i) :=
    congrArg (fun K : Submodule R (D.P i) ↦ ModuleCat.of R (D.P i ⧸ K))
      ((nonempty_iso_standardQuotient_iff_standardKernel_eq D.P s.le i).mp (e i))
  rw [← he]
  exact (hasDivisionStandardEnds_def D).mp h i

variable [LE I] (D : LabelledCovers.{u, v} R I) (i : I) (hi : i ≤ i)

/-- The action of endomorphisms of the standard module on its simple head. -/
noncomputable def standardHeadEndHom : End (standardQuotient D.P i) →+* End (D.L i) :=
  (isEssentialEpi_standardHead D i hi).simpleHeadEndHom

/-- Projection to the simple head intertwines the two actions. -/
@[reassoc (attr := simp)]
theorem standardHead_standardHeadEndHom_asHom (f : End (standardQuotient D.P i)) :
    standardHead D i hi ≫ (standardHeadEndHom D i hi f).asHom =
      f.asHom ≫ standardHead D i hi :=
  (isEssentialEpi_standardHead D i hi).comp_simpleHeadEndHom f

/-- Every endomorphism of the labelled simple lifts to an endomorphism of the standard. -/
theorem standardHeadEndHom_surjective : Function.Surjective (standardHeadEndHom D i hi) := by
  refine (isEssentialEpi_standardHead D i hi).simpleHeadEndHom_surjective_of_lift fun g ↦ ?_
  let q : standardInLower D i ⟶ simpleInLower D i hi :=
    ObjectProperty.homMk (standardHead D i hi ≫ g.asHom)
  obtain ⟨f, hf⟩ := Projective.factors q (standardHeadInLower D i hi)
  refine ⟨End.of f.hom, ?_⟩
  have h := congrArg (fun k : standardInLower D i ⟶ simpleInLower D i hi ↦ k.hom) hf
  simpa only [ObjectProperty.FullSubcategory.comp_hom, standardHeadInLower_hom, q,
    ObjectProperty.homMk_hom] using h

/-- The kernel of the action on the head consists of the nonunits. -/
theorem standardHeadEndHom_eq_zero_iff (f : End (standardQuotient D.P i)) :
    standardHeadEndHom D i hi f = 0 ↔ ¬ IsUnit f := by
  rw [standardHeadEndHom,
    (isEssentialEpi_standardHead D i hi).simpleHeadEndHom_eq_zero_iff_comp_eq_zero,
    isUnit_iff_isIso, isIso_iff_comp_standardHead_ne_zero D i hi, not_ne_iff]

include hi in
/-- At each reflexive label the standard module has a local endomorphism ring. -/
theorem isLocalRing_end_standardQuotient : IsLocalRing (End (standardQuotient D.P i)) := by
  have := (standardHeadEndHom D i hi).domain_nontrivial
  refine IsLocalRing.of_nonunits_add fun f g hf hg ↦ ?_
  have h := standardHeadEndHom_eq_zero_iff D i hi
  exact (h _).mp (by rw [map_add, (h f).mpr hf, (h g).mpr hg, add_zero])

section Multiplicity

/-- The action on the simple head is faithful exactly when every nonzero
endomorphism of the standard is invertible. No finiteness assumption is needed. -/
theorem standardHeadEndHom_injective_iff_forall_isIso_of_ne_zero :
    Function.Injective (standardHeadEndHom D i hi) ↔
      ∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h f hf
    by_contra hn
    have hz := (standardHeadEndHom_eq_zero_iff D i hi (End.of f)).2
      (mt (isUnit_iff_isIso _).1 hn)
    exact hf (congrArg End.asHom (h _ hz))
  · intro h f hf
    apply End.ext
    by_contra hne
    exact (standardHeadEndHom_eq_zero_iff D i hi f).1 hf
      ((isUnit_iff_isIso f).2 (h f.asHom hne))

/-- For a finite-length standard, the action on the head is faithful precisely when the
head occurs only once as a composition factor. -/
theorem standardHeadEndHom_injective_iff
    [IsNoetherian R (standardQuotient D.P i)] [IsArtinian R (standardQuotient D.P i)] :
    Function.Injective (standardHeadEndHom D i hi) ↔
      jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 :=
  (standardHeadEndHom_injective_iff_forall_isIso_of_ne_zero D i hi).trans
    (forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one D i hi)

end Multiplicity

section Division

variable (hd : ∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f)

/-- With division endomorphisms the standard and its simple head have
canonically isomorphic endomorphism rings. -/
noncomputable def standardHeadEndEquiv : End (standardQuotient D.P i) ≃+* End (D.L i) :=
  RingEquiv.ofBijective (standardHeadEndHom D i hi)
    ⟨(standardHeadEndHom_injective_iff_forall_isIso_of_ne_zero D i hi).2 hd,
      standardHeadEndHom_surjective D i hi⟩

@[simp]
theorem standardHeadEndEquiv_apply (f : End (standardQuotient D.P i)) :
    standardHeadEndEquiv D i hi hd f = standardHeadEndHom D i hi f :=
  (rfl)

open scoped ModuleCat.Algebra

variable (S : Type*) [CommSemiring S] [Algebra S R]

/-- The action on the simple head of a standard with division endomorphisms
identifies the two endomorphism spaces over the base. -/
noncomputable def standardHeadEndLinearEquiv :
    Module.End R (standardQuotient D.P i) ≃ₗ[S] Module.End R (D.L i) := by
  let e (M : ModuleCat.{v} R) : End M ≃ₗ[S] Module.End R M :=
    End.linearEquiv.trans ModuleCat.homLinearEquiv
  refine (e _).symm.trans (LinearEquiv.trans
    ((standardHeadEndEquiv D i hi hd).toAddEquiv.toLinearEquiv ?_) (e _))
  intro r f
  apply End.ext
  apply (cancel_epi (standardHead D i hi)).mp
  simp

@[simp]
theorem standardHeadEndLinearEquiv_apply (f : Module.End R (standardQuotient D.P i)) :
    standardHeadEndLinearEquiv D i hi hd S f =
      (standardHeadEndHom D i hi (End.of (ModuleCat.ofHom f))).asHom.hom :=
  (rfl)

end Division

/-- For finite-length standards the division condition amounts to ones on the diagonal
of the composition multiplicity matrix. Either condition forces reflexivity, since a
standard at a label with `¬ i ≤ i` vanishes. -/
theorem hasDivisionStandardEnds_iff_jordanHolderMultiplicity_eq_one
    [∀ i, IsNoetherian R (standardQuotient D.P i)]
    [∀ i, IsArtinian R (standardQuotient D.P i)] :
    HasDivisionStandardEnds D ↔
      ∀ i, jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 := by
  rw [hasDivisionStandardEnds_def]
  refine forall_congr' fun i ↦ ?_
  rw [isZero_standardQuotient_iff, not_not]
  constructor
  · rintro ⟨hi, h⟩
    exact (forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one D i hi).1 h
  · intro h
    have hi := le_of_jordanHolderMultiplicity_standardQuotient_ne_zero D i (j := i)
      (h.trans_ne one_ne_zero)
    exact ⟨hi, (forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one D i hi).2 h⟩

end TauCeti.StratifiedAlgebras
