/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Composite
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Iterated cyclotomic induction and divided powers

The composite of `m` consecutive one-strand cyclotomic induction functors of colour `i`
is naturally isomorphic to induction with a final block of content `mαᵢ`. Consequently,
on every graded module it splits into shifted copies of the normalized divided-power
induction `Fᵢ^(m)`, with shifts given by the quantum factorial `[m]ᵢ!`.

The recursive functor uses content transports between consecutive factors, since equal
contents and strand counts need not agree definitionally. Its zero-fold value is the
transport along `β = β + 0αᵢ`. No exactness or projectivity of induction is assumed.
The results hold over arbitrary commutative coefficient rings with homogeneous parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for cyclotomic divided-power functors.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke splitting underlying the quantum factorial multiplicities.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) [Fact P.IsHomogeneous]
  (β : I →₀ ℕ)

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

variable (i : I)

/-- The `m`-fold composite of the one-strand functor `Fᵢ`, with content transports between
successive factors. The zero-fold composite is transport along `β = β + 0αᵢ`. -/
def gradedColorInductionPow : (m : ℕ) →
    GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree) β) ⥤
      GradedModuleCat.{max u₁ u₂ v}
        (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
          (β + Finsupp.single i m))
  | 0 => contentCastFunctor P Λ (by simp) (by simp)
  | m + 1 =>
    ((gradedColorInductionPow m ⋙
        contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)).symm rfl) ⋙
      gradedInductionFunctor P Λ (β + Finsupp.single i m) (Finsupp.single i 1)) ⋙
      contentCastFunctor P Λ
        (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m 1).symm)
        ((add_assoc _ _ _).trans (congrArg (β + ·) (Finsupp.single_add i m 1).symm))

/-- The zero-fold induction is the transport to `β + 0αᵢ`. -/
theorem gradedColorInductionPow_zero :
    gradedColorInductionPow.{u₁, u₂, v} P Λ β i 0 =
      contentCastFunctor P Λ (by simp) (by simp) := (rfl)

/-- The successor composite first applies `Fᵢ^m`, then one more one-strand induction `Fᵢ`. -/
theorem gradedColorInductionPow_succ (m : ℕ) :
    gradedColorInductionPow.{u₁, u₂, v} P Λ β i (m + 1) =
      ((gradedColorInductionPow P Λ β i m ⋙
          contentCastFunctor P Λ (Finsupp.degree.map_add β (Finsupp.single i m)).symm rfl) ⋙
        gradedInductionFunctor P Λ (β + Finsupp.single i m) (Finsupp.single i 1)) ⋙
        contentCastFunctor P Λ
          (Finsupp.degree_add_add_eq_of_add_eq β (Finsupp.single_add i m 1).symm)
          ((add_assoc _ _ _).trans (congrArg (β + ·) (Finsupp.single_add i m 1).symm)) := (rfl)

/-- Iterating the one-strand cyclotomic induction `m` times is induction along `mαᵢ`,
with no grading shift. -/
def gradedColorInductionPowIso : (m : ℕ) →
    gradedColorInductionPow.{u₁, u₂, v} P Λ β i m ≅
      gradedInductionFunctor P Λ β (Finsupp.single i m)
  | 0 => eqToIso (gradedColorInductionPow_zero P Λ β i) ≪≫
      (gradedInductionIsoOfEqZero P Λ β (Finsupp.single_zero i)).symm
  | m + 1 =>
    eqToIso (gradedColorInductionPow_succ P Λ β i m) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (gradedColorInductionPowIso m) _) _) _ ≪≫
        gradedColorInductionCompCastIso P Λ β i m 1

/-- The zero comparison is the inverse zero-content induction comparison. -/
theorem gradedColorInductionPowIso_zero :
    gradedColorInductionPowIso.{u₁, u₂, v} P Λ β i 0 =
      eqToIso (gradedColorInductionPow_zero P Λ β i) ≪≫
      (gradedInductionIsoOfEqZero P Λ β (Finsupp.single_zero i)).symm := (rfl)

/-- The successor comparison applies block transitivity after the preceding comparison. -/
theorem gradedColorInductionPowIso_succ (m : ℕ) :
    gradedColorInductionPowIso.{u₁, u₂, v} P Λ β i (m + 1) =
      eqToIso (gradedColorInductionPow_succ P Λ β i m) ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight
        (Functor.isoWhiskerRight (gradedColorInductionPowIso P Λ β i m) _) _) _ ≪≫
          gradedColorInductionCompCastIso P Λ β i m 1 := (rfl)

/-- The iterated induction functors preserve addition of morphisms. -/
instance (m : ℕ) : (gradedColorInductionPow.{u₁, u₂, v} P Λ β i m).Additive :=
  Functor.additive_of_iso (gradedColorInductionPowIso P Λ β i m).symm

/-- The `m`-fold composite `Fᵢ^m` is a direct sum of shifted copies of `Fᵢ^(m)`, indexed by
Artin monomials. The shifts `dᵢ(choose(m,2) - 2|a|)` are the exponents of `[m]ᵢ!`.
The isomorphisms are natural in the input module. -/
theorem exists_iso_directSumObj_gradedColorInductionPow (m : ℕ) :
    ∃ E : ∀ N : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree) β),
      (gradedColorInductionPow P Λ β i m).obj N ≅
        GradedModuleCat.directSumObj fun a : ArtinExponent (Finsupp.single i m).degree ↦
          ((gradedDividedPowerInductionFunctor P Λ β i m).obj N).shiftObj
            ((A.symmetrizer i : ℤ) * (m.choose 2 - 2 * ∑ r, (a r : ℤ))),
      ∀ (N N' : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree) β))
        (u : N ⟶ N') x a,
        (E N').hom.hom (((gradedColorInductionPow P Λ β i m).map u).hom x) a =
          ((gradedDividedPowerInductionFunctor P Λ β i m).map u).hom ((E N).hom.hom x a) := by
  obtain ⟨E, hE⟩ :=
    exists_iso_directSumObj_gradedDividedPowerInductionFunctor.{u₁, u₂, max u₁ u₂ v}
      P Λ β i m
  let h := gradedColorInductionPowIso.{u₁, u₂, v} P Λ β i m
  refine ⟨fun N ↦ h.app N ≪≫ E N, fun N N' u x a ↦ ?_⟩
  have hn := congrArg (fun f ↦ f.hom x) (h.hom.naturality u)
  simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply] at hn
  simp only [Iso.trans_hom, Iso.app_hom, GradedModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hn]
  exact hE N N' u ((h.hom.app N).hom x) a

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
