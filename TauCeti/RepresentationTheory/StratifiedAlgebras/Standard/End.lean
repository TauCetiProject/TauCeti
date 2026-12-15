/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Cover
import TauCeti.CategoryTheory.Abelian.Projective.SimpleHead

/-!
# Division endomorphisms of standard modules

At any label satisfying `i ≤ i`, the action of endomorphisms of the standard module on its
simple head gives a surjective ring homomorphism whose kernel consists of the nonunits.
For a finite-length standard the action is faithful exactly when the head has multiplicity one.

The family predicate `HasDivisionStandardEnds` expresses the endomorphism condition for
quasiheredity independently of any flag condition or splitting hypothesis. The family
criterion applies [Dlab and Ringel](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
Lemma 1.6(i)–(ii), in the generality of the pointwise result in `Standard.Cover`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I]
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

variable (hi : i ≤ i)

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
  intro g
  let e := eqToIso (standardInLower_obj D i)
  let s := eqToIso (simpleInLower_obj D i hi)
  let q : standardInLower D i ⟶ simpleInLower D i hi :=
    ObjectProperty.homMk (e.hom ≫ standardHead D i hi ≫ g.asHom ≫ s.inv)
  obtain ⟨f, hf⟩ := Projective.factors q (standardHeadInLower D i hi)
  refine ⟨End.of (e.inv ≫ f.hom ≫ e.hom), End.ext ((cancel_epi (standardHead D i hi)).1 ?_)⟩
  rw [standardHead_standardHeadEndHom_asHom]
  apply (cancel_mono s.inv).1
  have h := congrArg (fun k : standardInLower D i ⟶ simpleInLower D i hi ↦ e.inv ≫ k.hom) hf
  simpa only [ObjectProperty.FullSubcategory.comp_hom, standardHeadInLower_hom, q,
    ObjectProperty.homMk_hom, e, s, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.assoc] using h

/-- The kernel of the action on the head consists of the nonunits. -/
theorem standardHeadEndHom_eq_zero_iff (f : End (standardQuotient D.P i)) :
    standardHeadEndHom D i hi f = 0 ↔ ¬ IsUnit f := by
  calc
    standardHeadEndHom D i hi f = 0 ↔
        standardHead D i hi ≫ (standardHeadEndHom D i hi f).asHom = 0 := by
      rw [End.ext_iff, End.zero_asHom, comp_eq_zero_iff_of_epi]
    _ ↔ f.asHom ≫ standardHead D i hi = 0 := by rw [standardHead_standardHeadEndHom_asHom]
    _ ↔ ¬ IsUnit f := by
      rw [isUnit_iff_isIso, isIso_iff_comp_standardHead_ne_zero D i hi, not_ne_iff]

section Multiplicity

variable [IsNoetherian R (standardQuotient D.P i)] [IsArtinian R (standardQuotient D.P i)]

/-- For a finite-length standard, the action on the head is faithful precisely when the
head occurs only once as a composition factor. -/
theorem standardHeadEndHom_injective_iff :
    Function.Injective (standardHeadEndHom D i hi) ↔
      jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 := by
  rw [injective_iff_map_eq_zero,
    ← forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one D i hi]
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

/-- For a finite-length standard whose simple head occurs with multiplicity one, the standard
and its head have canonically isomorphic endomorphism rings. -/
noncomputable def standardHeadEndEquiv
    (h : jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1) :
    End (standardQuotient D.P i) ≃+* End (D.L i) :=
  have hi : i ≤ i := (D.supportedOn_iff_jordanHolderMultiplicity _ _).1
    (supportedOn_standardQuotient D i) i (by simp [h])
  RingEquiv.ofBijective (standardHeadEndHom D i hi)
    ⟨(standardHeadEndHom_injective_iff D i hi).2 h, standardHeadEndHom_surjective D i hi⟩

/-- The canonical isomorphism acts by the homomorphism induced on heads. -/
@[simp]
theorem standardHeadEndEquiv_apply
    (h : jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1)
    (f : End (standardQuotient D.P i)) :
    standardHeadEndEquiv D i h f = standardHeadEndHom D i hi f :=
  (rfl)

end Multiplicity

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
  by_cases hi : i ≤ i
  · rw [← forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one D i hi, and_iff_right hi]
  · have := ModuleCat.isZero_iff_subsingleton.mp ((isZero_standardQuotient_iff D i).2 hi)
    simp [hi, jordanHolderMultiplicity_eq_zero_of_subsingleton]

end TauCeti.StratifiedAlgebras
