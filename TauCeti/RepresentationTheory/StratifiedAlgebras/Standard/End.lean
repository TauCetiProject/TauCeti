/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Cover
import TauCeti.CategoryTheory.Functor.RingEquivEnd
import TauCeti.CategoryTheory.Abelian.Projective.SimpleHead

/-!
# Division endomorphisms of standard modules

For a reflexive relation on the labels, the action of endomorphisms of a standard module
on its simple head gives a surjective ring homomorphism whose kernel consists of the
nonunits. For a finite-length standard the action is faithful exactly when the head has
multiplicity one.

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

variable [@Std.Refl I (· ≤ ·)]

/-- The action of endomorphisms of the standard module on its simple head. -/
noncomputable def standardHeadEndHom : End (standardQuotient D.P i) →+* End (D.L i) :=
  let F := (D.supportedOn {j | j ≤ i}).fullyFaithfulι
  (F.ringEquivEnd (simpleInLower D i)).toRingHom.comp
    ((isEssentialEpi_standardHeadInLower D i).simpleHeadEnd.comp
      (F.ringEquivEnd (standardInLower D i)).symm.toRingHom)

/-- Projection to the simple head intertwines the two actions. -/
@[reassoc (attr := simp)]
theorem standardHead_standardHeadEndHom_asHom (f : End (standardQuotient D.P i)) :
    standardHead D i ≫ (standardHeadEndHom D i f).asHom = f.asHom ≫ standardHead D i := by
  let Q := D.supportedOn {j | j ≤ i}
  let g := (Q.fullyFaithfulι.ringEquivEnd (standardInLower D i)).symm f
  have hg : Q.ι.map g.asHom = f.asHom := by
    unfold g
    rw [Functor.FullyFaithful.ringEquivEnd_symm_apply_asHom, Functor.FullyFaithful.map_preimage]
  have h := congrArg Q.ι.map ((isEssentialEpi_standardHeadInLower D i).comp_simpleHeadEnd g)
  rw [Functor.map_comp, Functor.map_comp, hg] at h
  simpa only [standardHeadEndHom, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    Functor.FullyFaithful.ringEquivEnd_apply_asHom, ObjectProperty.ι_map,
    standardHeadInLower_hom] using h

/-- Every endomorphism of the labelled simple lifts to an endomorphism of the standard. -/
theorem standardHeadEndHom_surjective : Function.Surjective (standardHeadEndHom D i) := by
  let F := (D.supportedOn {j | j ≤ i}).fullyFaithfulι
  exact (F.ringEquivEnd (simpleInLower D i)).surjective.comp
    ((isEssentialEpi_standardHeadInLower D i).simpleHeadEnd_surjective.comp
      (F.ringEquivEnd (standardInLower D i)).symm.surjective)

/-- The kernel of the action on the head consists of the nonunits. -/
theorem standardHeadEndHom_eq_zero_iff (f : End (standardQuotient D.P i)) :
    standardHeadEndHom D i f = 0 ↔ ¬ IsUnit f := by
  let F := (D.supportedOn {j | j ≤ i}).fullyFaithfulι
  let e := (F.ringEquivEnd (standardInLower D i)).symm
  let e' := F.ringEquivEnd (simpleInLower D i)
  let h := isEssentialEpi_standardHeadInLower D i
  calc
    standardHeadEndHom D i f = 0 ↔ h.simpleHeadEnd (e f) = 0 :=
      map_eq_zero_iff e' e'.injective
    _ ↔ ¬ IsUnit (e f) := h.simpleHeadEnd_eq_zero_iff _
    _ ↔ ¬ IsUnit f := not_congr (MulEquiv.isUnit_map e)

section Multiplicity

variable [IsNoetherian R (standardQuotient D.P i)] [IsArtinian R (standardQuotient D.P i)]

/-- The action on the head is faithful precisely when the head occurs only once. -/
theorem standardHeadEndHom_injective_iff :
    Function.Injective (standardHeadEndHom D i) ↔
      jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 := by
  rw [injective_iff_map_eq_zero, ← forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one]
  constructor
  · intro h f hf
    by_contra hn
    have hz := (standardHeadEndHom_eq_zero_iff D i (End.of f)).2
      (mt (isUnit_iff_isIso _).1 hn)
    exact hf (congrArg End.asHom (h _ hz))
  · intro h f hf
    apply End.ext
    by_contra hne
    exact (standardHeadEndHom_eq_zero_iff D i f).1 hf
      ((isUnit_iff_isIso f).2 (h f.asHom hne))

/-- The standard and its simple head have canonically isomorphic endomorphism rings under
the multiplicity-one hypothesis. -/
noncomputable def standardHeadEndEquiv
    (h : jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1) :
    End (standardQuotient D.P i) ≃+* End (D.L i) :=
  RingEquiv.ofBijective (standardHeadEndHom D i)
    ⟨(standardHeadEndHom_injective_iff D i).2 h, standardHeadEndHom_surjective D i⟩

/-- The canonical isomorphism acts by the homomorphism induced on heads. -/
@[simp]
theorem standardHeadEndEquiv_apply
    (h : jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1)
    (f : End (standardQuotient D.P i)) :
    standardHeadEndEquiv D i h f = standardHeadEndHom D i f := by
  simp [standardHeadEndEquiv]

end Multiplicity

/-- For finite-length standards the division condition amounts to ones on the diagonal
of the composition multiplicity matrix. -/
theorem hasDivisionStandardEnds_iff_jordanHolderMultiplicity_eq_one
    [∀ i, IsNoetherian R (standardQuotient D.P i)]
    [∀ i, IsArtinian R (standardQuotient D.P i)] :
    HasDivisionStandardEnds D ↔
      ∀ i, jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 := by
  rw [hasDivisionStandardEnds_def]
  refine forall_congr' fun i ↦ ?_
  rw [← forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one D i]
  exact and_iff_right fun h ↦ Simple.not_isZero (D.L i)
    (IsZero.of_epi_eq_zero (standardHead D i) (h.eq_of_src _ _))

end TauCeti.StratifiedAlgebras
