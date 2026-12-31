/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Composite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Decomposition
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Transitivity of graded cyclotomic induction

Inducing along two blocks of the same colour is naturally isomorphic to inducing along
their union. More generally this holds whenever every sequence of the combined content has
the prescribed content in its initial block. For different colours this condition is essential:
induction along two successive blocks selects fewer sequences than induction along their union.

The comparison is the mate, under graded Frobenius reciprocity, of
the inverse of `gradedRestrictionCompIso`. Transport functors account for propositionally
equal strand counts and contents. No flatness or projectivity of induction is required.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for cyclotomic induction and divided powers.
-/

public section

open Sym (content)

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) [Fact P.IsHomogeneous]
  (β ν μ : I →₀ ℕ) {ρ : I →₀ ℕ} (hρ : ν + μ = ρ)
  (hνμ : ∀ j : Fin (ν.degree + μ.degree) → I, content j = ν + μ →
    content (fun r : Fin ν.degree ↦ j (Fin.castAdd μ.degree r)) = ν)

/-- Graded induction along a zero content is transport to the equal target content algebra. -/
def gradedInductionIsoOfEqZero {ν : I →₀ ℕ} (hν : ν = 0) :
    gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β ν ≅
      contentCastFunctor P Λ (by rw [hν, map_zero, add_zero]) (by rw [hν, add_zero]) := by
  have hn : β.degree + ν.degree = β.degree := by rw [hν, map_zero, add_zero]
  have hβ : β + ν = β := by rw [hν, add_zero]
  let e := contentCastEquivalence.{max u₁ u₂ v} P Λ hn hβ
  apply Adjunction.leftAdjointUniq
    ((gradedInductionAdjunction P Λ β ν).ofNatIsoRight
      (gradedRestrictionIsoOfEqZero P Λ β hν))
  exact (e.symm.toAdjunction.ofNatIsoLeft
    (eqToIso (contentCastEquivalence_inverse P Λ hn hβ))).ofNatIsoRight
      (eqToIso (contentCastEquivalence_functor P Λ hn hβ))

/-- The zero-content comparison is the unique comparison of the induction adjunction
with the inverse transport adjunction. Mathlib's `Adjunction.leftAdjointUniq` equations
therefore characterize its components through the units and counits. -/
theorem gradedInductionIsoOfEqZero_def {ν : I →₀ ℕ} (hν : ν = 0) :
    gradedInductionIsoOfEqZero.{u₁, u₂, v} P Λ β hν =
      (let hn : β.degree + ν.degree = β.degree := by rw [hν, map_zero, add_zero]
       let hβ : β + ν = β := by rw [hν, add_zero]
       let e := contentCastEquivalence.{max u₁ u₂ v} P Λ hn hβ
       Adjunction.leftAdjointUniq
         ((gradedInductionAdjunction P Λ β ν).ofNatIsoRight
           (gradedRestrictionIsoOfEqZero P Λ β hν))
         ((e.symm.toAdjunction.ofNatIsoLeft
           (eqToIso (contentCastEquivalence_inverse P Λ hn hβ))).ofNatIsoRight
             (eqToIso (contentCastEquivalence_functor P Λ hn hβ)))) := (rfl)

private def firstInductionAdjunction :=
  (gradedInductionAdjunction.{u₁, u₂, v} P Λ β ν).comp
    (contentCastEquivalence P Λ (Finsupp.degree.map_add β ν) rfl).symm.toAdjunction

private def directInductionAdjunction :=
  (gradedInductionAdjunction.{u₁, u₂, v} P Λ β ρ).comp
    (contentCastEquivalence P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
      ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).symm.toAdjunction

/-- Induction along consecutive blocks is transitive when the combined content forces the
block contents. The inverse transports put both functors over the same target algebra. -/
def gradedInductionCompIso :
    (gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β ν ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β ν).symm rfl) ⋙
        gradedInductionFunctor P Λ (β + ν) μ ≅
      gradedInductionFunctor P Λ β ρ ⋙
        contentCastFunctor P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ).symm
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ)).symm := by
  let e := Adjunction.leftAdjointCompIso (firstInductionAdjunction P Λ β ν)
    (gradedInductionAdjunction P Λ (β + ν) μ) (directInductionAdjunction P Λ β ν μ hρ)
      (by simpa only [directInductionAdjunction, firstInductionAdjunction,
        Equivalence.symm_inverse, contentCastEquivalence_functor] using
          gradedRestrictionCompIso P Λ β ν μ hρ hνμ)
  simpa only [firstInductionAdjunction, directInductionAdjunction,
    contentCastEquivalence_functor, contentCastEquivalence_inverse,
    Equivalence.symm_functor, Equivalence.symm_inverse] using e

/-- The transitivity comparison is the mate of the inverse restriction comparison under
Frobenius reciprocity and the adjunctions of the transport equivalences. -/
theorem gradedInductionCompIso_def :
    gradedInductionCompIso.{u₁, u₂, v} P Λ β ν μ hρ hνμ = (by
      let adj₁ := (gradedInductionAdjunction.{u₁, u₂, v} P Λ β ρ).comp
        (contentCastEquivalence P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).symm.toAdjunction
      let adj₂ := (gradedInductionAdjunction.{u₁, u₂, v} P Λ β ν).comp
        (contentCastEquivalence P Λ (Finsupp.degree.map_add β ν) rfl).symm.toAdjunction
      let e := Adjunction.leftAdjointCompIso adj₂
        (gradedInductionAdjunction P Λ (β + ν) μ) adj₁
        (by simpa only [adj₁, adj₂, Equivalence.symm_inverse,
          contentCastEquivalence_functor] using gradedRestrictionCompIso P Λ β ν μ hρ hνμ)
      simpa only [adj₁, adj₂, contentCastEquivalence_functor, contentCastEquivalence_inverse,
        Equivalence.symm_functor, Equivalence.symm_inverse] using e) := by
  rfl

section Color

variable (i : I) (m l : ℕ)

/-- Induction along `m` strands and then `l` strands of colour `i` is induction along
`m + l` strands of that colour, with the target transported to the iterated strand count. -/
def gradedColorInductionCompIso :
    (gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β (Finsupp.single i m) ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)).symm rfl) ⋙
        gradedInductionFunctor P Λ (β + Finsupp.single i m) (Finsupp.single i l) ≅
      gradedInductionFunctor P Λ β (Finsupp.single i (m + l)) ⋙
        contentCastFunctor P Λ
          (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m l).symm).symm
          ((add_assoc β (Finsupp.single i m) (Finsupp.single i l)).trans
            (congrArg (β + ·) (Finsupp.single_add i m l).symm)).symm :=
  gradedInductionCompIso P Λ β (Finsupp.single i m) (Finsupp.single i l)
    (Finsupp.single_add i m l).symm (content_castAdd_eq_single_of_add_single i m l)

/-- The same-colour transitivity comparison is the specialization of block transitivity;
no condition on colour sequences needs to be supplied. -/
theorem gradedColorInductionCompIso_def :
    gradedColorInductionCompIso.{u₁, u₂, v} P Λ β i m l =
      gradedInductionCompIso P Λ β (Finsupp.single i m) (Finsupp.single i l)
        (Finsupp.single_add i m l).symm (content_castAdd_eq_single_of_add_single i m l) :=
  (rfl)

/-- Same-colour block transitivity with the final content transport cancelled. -/
def gradedColorInductionCompCastIso :
    ((gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β (Finsupp.single i m) ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)).symm rfl) ⋙
      gradedInductionFunctor P Λ (β + Finsupp.single i m) (Finsupp.single i l)) ⋙
      contentCastFunctor P Λ
        (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m l).symm)
        ((add_assoc _ _ _).trans (congrArg (β + ·) (Finsupp.single_add i m l).symm)) ≅
      gradedInductionFunctor P Λ β (Finsupp.single i (m + l)) :=
  let hn := Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m l).symm
  let hβ := (add_assoc β (Finsupp.single i m) (Finsupp.single i l)).trans
    (congrArg (β + ·) (Finsupp.single_add i m l).symm)
  let e := contentCastEquivalence.{max u₁ u₂ v} P Λ hn hβ
  let F := (gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β (Finsupp.single i m) ⋙
    contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)).symm rfl) ⋙
      gradedInductionFunctor P Λ (β + Finsupp.single i m) (Finsupp.single i l)
  let G := gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β
    (Finsupp.single i (m + l))
  Functor.isoWhiskerLeft F (eqToIso (contentCastEquivalence_functor P Λ hn hβ).symm) ≪≫
    Iso.compInverseIso (H := e.symm)
      (gradedColorInductionCompIso P Λ β i m l ≪≫
        Functor.isoWhiskerLeft G (eqToIso (contentCastEquivalence_inverse P Λ hn hβ).symm))

/-- The cast-cancelled comparison is block transitivity followed by cancellation of the
content transport equivalence. -/
theorem gradedColorInductionCompCastIso_def :
    gradedColorInductionCompCastIso.{u₁, u₂, v} P Λ β i m l =
      (let hn := Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m l).symm
       let hβ := (add_assoc β (Finsupp.single i m) (Finsupp.single i l)).trans
         (congrArg (β + ·) (Finsupp.single_add i m l).symm)
       let e := contentCastEquivalence.{max u₁ u₂ v} P Λ hn hβ
       let F := (gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β (Finsupp.single i m) ⋙
         contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)).symm rfl) ⋙
           gradedInductionFunctor P Λ (β + Finsupp.single i m) (Finsupp.single i l)
       let G := gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β
         (Finsupp.single i (m + l))
       Functor.isoWhiskerLeft F (eqToIso (contentCastEquivalence_functor P Λ hn hβ).symm) ≪≫
         Iso.compInverseIso (H := e.symm)
           (gradedColorInductionCompIso P Λ β i m l ≪≫
             Functor.isoWhiskerLeft G
               (eqToIso (contentCastEquivalence_inverse P Λ hn hβ).symm))) := (rfl)

/-- The composite of two same-colour block inductions is a direct sum of shifted copies of
`Fᵢ^(m+l)`. The shifts are the exponents of `[m+l]ᵢ!`. This includes empty blocks.
The composite is transported to the strand count and content of the one-block divided-power
induction. The isomorphisms are natural in the input module `N`. -/
theorem exists_iso_directSumObj_gradedColorInductionComp :
    ∃ E : ∀ N : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree) β),
      ((gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β (Finsupp.single i m) ⋙
          contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)).symm rfl) ⋙
          gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ
            (β + Finsupp.single i m) (Finsupp.single i l) ⋙
          contentCastFunctor P Λ
            (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m l).symm)
            ((add_assoc β (Finsupp.single i m) (Finsupp.single i l)).trans
              (congrArg (β + ·) (Finsupp.single_add i m l).symm))).obj N ≅
        GradedModuleCat.directSumObj fun a : ArtinExponent (Finsupp.single i (m + l)).degree ↦
          ((gradedDividedPowerInductionFunctor P Λ β i (m + l)).obj N).shiftObj
            ((A.symmetrizer i : ℤ) * ((m + l).choose 2 - 2 * ∑ r, (a r : ℤ))),
      ∀ (N N' : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree) β))
        (u : N ⟶ N') x a,
        (E N').hom.hom
          ((((gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β (Finsupp.single i m) ⋙
          contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)).symm rfl) ⋙
          gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ
            (β + Finsupp.single i m) (Finsupp.single i l) ⋙
          contentCastFunctor P Λ
            (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m l).symm)
            ((add_assoc β (Finsupp.single i m) (Finsupp.single i l)).trans
              (congrArg (β + ·) (Finsupp.single_add i m l).symm))).map u).hom x) a =
          ((gradedDividedPowerInductionFunctor P Λ β i (m + l)).map u).hom
            ((E N).hom.hom x a) := by
  exact (gradedColorInductionCompCastIso.{u₁, u₂, v} P Λ β i m l).exists_iso_directSumObj
    (exists_iso_directSumObj_gradedDividedPowerInductionFunctor.{u₁, u₂, max u₁ u₂ v}
      P Λ β i (m + l))

end Color

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
