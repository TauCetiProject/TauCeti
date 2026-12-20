/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Composite

/-!
# Naturality of the cyclotomic divided-power restriction decomposition

The decomposition of restriction along a block of equal-coloured strands into shifted
copies of divided-power restriction commutes with every graded module map. The same is
therefore true for the iterated one-strand functor `Eᵢ^m`, including its content transports
and normalization shifts. These compatible splittings express the categorical identity
`Eᵢ^m ≅ Eᵢ^(m)^(⊕[m]ᵢ!)`, rather than just an isomorphism for each individual module.

The summands are indexed by Artin exponents `a` and shifted by
`dᵢ(2|a| - choose(m, 2))`. The underlying splitting uses fixed elements on the final
strands, so it is valid over every commutative coefficient ring and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for normalized divided-power functors.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke splitting into divided powers.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra GradedModuleCat

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ)

/-- Shifted block restriction splits into shifted divided-power restrictions compatibly
with all graded module maps. The shifts enumerate the quantum factorial `[m]ᵢ!`. -/
theorem exists_natural_iso_directSumObj_gradedDividedPowerRestriction :
    ∃ E : ∀ M : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ
        (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m)),
      ((gradedRestriction P Λ β (Finsupp.single i m)).obj M).shiftObj
          ((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)) ≅
        directSumObj (fun a : ArtinExponent (Finsupp.single i m).degree ↦
          ((gradedDividedPowerRestriction P Λ β i m).obj M).shiftObj
            ((A.symmetrizer i : ℤ) * (2 * ∑ r, (a r : ℤ) - m.choose 2))),
      ∀ M N (f : M ⟶ N) x a,
        (E N).hom.hom (((gradedRestriction P Λ β (Finsupp.single i m)).map f).hom x) a =
          ((gradedDividedPowerRestriction P Λ β i m).map f).hom ((E M).hom.hom x a) := by
  obtain ⟨g, t, h⟩ :=
    exists_iso_directSumObj_gradedDividedPowerRestriction P Λ β i m
  choose E hE using h
  refine ⟨E, fun M N f x a ↦ ?_⟩
  apply gradedDividedPowerRestrictionInclusion_injective P Λ β i m N
  rw [(hE N).1, gradedDividedPowerRestrictionInclusion_map, (hE M).1,
    gradedRestrictionInclusion_map, map_smul]

/-- The divided-power splitting of the actual iterated restriction functor `Eᵢ^m`
commutes with every graded module map, with the normalized quantum-factorial shifts. -/
theorem exists_natural_iso_directSumObj_gradedColorRestrictionPow :
    ∃ E : ∀ M : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ
        (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m)),
      (gradedColorRestrictionPow P Λ β i m).obj M ≅
        directSumObj (fun a : ArtinExponent (Finsupp.single i m).degree ↦
          ((gradedDividedPowerRestriction P Λ β i m).obj M).shiftObj
            ((A.symmetrizer i : ℤ) * (2 * ∑ r, (a r : ℤ) - m.choose 2))),
      ∀ M N (f : M ⟶ N) x a,
        (E N).hom.hom (((gradedColorRestrictionPow P Λ β i m).map f).hom x) a =
          ((gradedDividedPowerRestriction P Λ β i m).map f).hom ((E M).hom.hom x a) := by
  exact (gradedColorRestrictionPowIso P Λ β i m).exists_iso_directSumObj
    (exists_natural_iso_directSumObj_gradedDividedPowerRestriction P Λ β i m)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
