/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Composite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Decomposition
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Transitivity of graded cyclotomic induction

Inducing along two blocks of the same colour is naturally isomorphic to inducing along
their union. More generally this holds whenever every sequence of the combined content has
the prescribed content in its initial block. For different colours this condition is essential:
induction along two successive blocks selects fewer sequences than induction along their union.

The comparison is the mate, under graded Frobenius reciprocity, of
`gradedRestrictionCompIso`. Transport functors account for the propositionally equal strand
counts and contents. No flatness or projectivity of induction is required.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for cyclotomic induction and divided powers.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) [Fact P.IsHomogeneous]
  (β ν μ : I →₀ ℕ) {ρ : I →₀ ℕ} (hρ : ν + μ = ρ)
  (hνμ : ∀ j : Fin (ν.degree + μ.degree) → I, content j = ν + μ →
    content (fun r : Fin ν.degree ↦ j (Fin.castAdd μ.degree r)) = ν)

private def iteratedInductionAdjunction :=
  ((gradedInductionAdjunction.{u₁, u₂, v} P Λ β ν).comp
    ((contentCastEquivalence P Λ (Finsupp.degree.map_add β ν) rfl).symm.toAdjunction)).comp
      (gradedInductionAdjunction P Λ (β + ν) μ)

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
  let e := (conjugateIsoEquiv (directInductionAdjunction P Λ β ν μ hρ)
    (iteratedInductionAdjunction P Λ β ν μ)).symm
      (by simpa only [directInductionAdjunction, iteratedInductionAdjunction,
        Equivalence.symm_inverse, contentCastEquivalence_functor] using
          (gradedRestrictionCompIso P Λ β ν μ hρ hνμ).symm)
  simpa only [iteratedInductionAdjunction, directInductionAdjunction,
    contentCastEquivalence_functor, contentCastEquivalence_inverse,
    Equivalence.symm_functor, Equivalence.symm_inverse] using e

/-- The transitivity comparison is the mate of the inverse restriction comparison under
Frobenius reciprocity and the adjunctions of the transport equivalences. -/
theorem gradedInductionCompIso_def :
    gradedInductionCompIso.{u₁, u₂, v} P Λ β ν μ hρ hνμ = (by
      let adj₁ := (gradedInductionAdjunction.{u₁, u₂, v} P Λ β ρ).comp
        (contentCastEquivalence P Λ (Finsupp.degree_add_add_eq_of_add_eq β hρ)
          ((add_assoc β ν μ).trans (congrArg (β + ·) hρ))).symm.toAdjunction
      let adj₂ := ((gradedInductionAdjunction.{u₁, u₂, v} P Λ β ν).comp
        (contentCastEquivalence P Λ (Finsupp.degree.map_add β ν) rfl).symm.toAdjunction).comp
          (gradedInductionAdjunction P Λ (β + ν) μ)
      let e := (conjugateIsoEquiv adj₁ adj₂).symm
        (by simpa only [adj₁, adj₂, Equivalence.symm_inverse,
          contentCastEquivalence_functor] using (gradedRestrictionCompIso P Λ β ν μ hρ hνμ).symm)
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
    (Finsupp.single_add i m l).symm (content_castAdd_eq_single i m l)

/-- The same-colour transitivity comparison is the specialization of block transitivity;
no condition on colour sequences needs to be supplied. -/
theorem gradedColorInductionCompIso_def :
    gradedColorInductionCompIso.{u₁, u₂, v} P Λ β i m l =
      gradedInductionCompIso P Λ β (Finsupp.single i m) (Finsupp.single i l)
        (Finsupp.single_add i m l).symm (content_castAdd_eq_single i m l) :=
  (rfl)

/-- The composite of two same-colour block inductions is a direct sum of shifted copies of
`Fᵢ^(m+l)`. The shifts are the exponents of `[m+l]ᵢ!`. This includes empty blocks.
Both sides are transported to the strand count and content of induction in one block. -/
theorem exists_iso_directSumObj_gradedColorInductionComp
    (N : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree) β)) :
    Nonempty
      (((gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β (Finsupp.single i m) ⋙
          contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)).symm rfl) ⋙
          gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ
            (β + Finsupp.single i m) (Finsupp.single i l) ⋙
          contentCastFunctor P Λ
            (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m l).symm)
            ((add_assoc β (Finsupp.single i m) (Finsupp.single i l)).trans
              (congrArg (β + ·) (Finsupp.single_add i m l).symm))).obj N ≅
        GradedModuleCat.directSumObj fun a : ArtinExponent (Finsupp.single i (m + l)).degree ↦
          ((gradedDividedPowerInductionFunctor P Λ β i (m + l)).obj N).shiftObj
            ((A.symmetrizer i : ℤ) * ((m + l).choose 2 - 2 * ∑ r, (a r : ℤ)))) := by
  obtain ⟨E, -⟩ :=
    exists_iso_directSumObj_gradedDividedPowerInductionFunctor.{u₁, u₂, max u₁ u₂ v}
      P Λ β i (m + l)
  let e := contentCastEquivalence.{max u₁ u₂ v} P Λ
    (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m l).symm)
    ((add_assoc β (Finsupp.single i m) (Finsupp.single i l)).trans
      (congrArg (β + ·) (Finsupp.single_add i m l).symm))
  have h := Functor.isoWhiskerRight (gradedColorInductionCompIso.{u₁, u₂, v} P Λ β i m l)
    e.functor
  simp only [e, contentCastEquivalence_functor] at h
  have hc : (gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β
      (Finsupp.single i (m + l)) ⋙ e.inverse) ⋙
      e.functor ≅ gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β (Finsupp.single i (m + l)) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e.counitIso ≪≫ Functor.rightUnitor _
  simp only [e, contentCastEquivalence_functor, contentCastEquivalence_inverse] at hc
  refine ⟨?_⟩
  have H := (h ≪≫ hc).app N ≪≫ E N
  simpa only [e, contentCastEquivalence_functor, contentCastEquivalence_inverse,
    Functor.assoc] using H

end Color

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
