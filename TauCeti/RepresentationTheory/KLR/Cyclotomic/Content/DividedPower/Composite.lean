/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Composite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Basic

/-!
# Divided-power decomposition of the `m`-fold composite of `Eᵢ`

Fix a content `β` and a colour `i`. The `m`-fold composite `Eᵢ^m` of the graded cyclotomic
functor `Eᵢ`, applied at `β + (m - 1)αᵢ`, …, `β + αᵢ`, `β`, takes graded `R^Λ(β + mαᵢ)`-modules to
graded `R^Λ(β)`-modules. The contents `β + mαᵢ` and `(β + (m - 1)αᵢ) + αᵢ`, and the strand counts
of the intermediate algebras, agree only propositionally, so consecutive factors are joined by the
transport `contentCastFunctor`.

`Eᵢ^m` is graded restriction along `mαᵢ`, shifted by `dᵢ(m(1 - ⟨hᵢ, Λ - β⟩) + m(m - 1))`, the sum
of the shifts `dᵢ(1 - ⟨hᵢ, Λ - β⟩ + 2t)`, `t = 0, …, m - 1`, of its factors. This follows by
induction on `m` from `gradedColorRestrictionCompIso`, which absorbs one more factor `Eᵢ`,
in `Cyclotomic.Content.Composite`, starting
from `gradedRestrictionIsoOfEqZero` (restriction along the zero content is the identity) for
`m = 0`. Combined with the splitting `exists_iso_directSumObj_gradedDividedPowerRestriction` of
shifted restriction along `mαᵢ`, this gives `Eᵢ^m ≅ Eᵢ^(m)^(⊕[m]ᵢ!)` on every module: `Eᵢ^m M` is
the direct sum, over the Artin exponents `a` on `m` variables, of `Eᵢ^(m)M⟨dᵢ(2|a| - m(m-1)/2)⟩`.
These shifts are the exponents of `q` in the quantum factorial `[m]ᵢ!` after substituting
`qᵢ = q^(dᵢ)`; this is the
categorified form of the relation `Eᵢ^m = [m]ᵢ! Eᵢ^(m)` between divided powers.

Everything holds over every commutative coefficient ring and for all parameters.

## Main definitions and results

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.nonempty_iso_directSumObj_gradedColorRestrictionPow`:
  `Eᵢ^m M` is a direct sum of `[m]ᵢ!` shifted copies of `Eᵢ^(m)M`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the functors `Eᵢ`, `Eᵢ^(m)` and their shifts.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the splitting of `e(iᵐ)` into divided powers.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra GradedModuleCat

universe v

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β : I →₀ ℕ) (i : I)

/-- **`Eᵢ^m ≅ Eᵢ^(m)^(⊕[m]ᵢ!)`.** For every graded `R^Λ(β + mαᵢ)`-module `M`, the `m`-fold
composite `Eᵢ^m M` is isomorphic, as a graded `R^Λ(β)`-module, to the direct sum over the Artin
exponents `a` on `m` variables of the divided power `Eᵢ^(m)M` shifted by `dᵢ(2|a| - m(m-1)/2)`.
These shifts are the exponents of the quantum factorial `[m]ᵢ!`. The isomorphism is
`gradedColorRestrictionPowIso` followed by the splitting of
`exists_iso_directSumObj_gradedDividedPowerRestriction`, which is given by fixed elements of
`R(mαᵢ)` on the last strands, independent of `M`. -/
theorem nonempty_iso_directSumObj_gradedColorRestrictionPow (m : ℕ)
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))) :
    Nonempty ((gradedColorRestrictionPow P Λ β i m).obj M ≅
      directSumObj (fun a : ArtinExponent (Finsupp.single i m).degree ↦
        ((gradedDividedPowerRestriction P Λ β i m).obj M).shiftObj
          ((A.symmetrizer i : ℤ) * (2 * ∑ r, (a r : ℤ) - m.choose 2)))) := by
  obtain ⟨_, _, h⟩ := exists_iso_directSumObj_gradedDividedPowerRestriction P Λ β i m
  obtain ⟨Φ, -⟩ := h M
  exact ⟨(gradedColorRestrictionPowIso P Λ β i m).app M ≪≫ Φ⟩

/-- The divided-power splitting of the actual iterated restriction functor `Eᵢ^m`
commutes with every graded module map, with the normalized quantum-factorial shifts. -/
theorem exists_natural_iso_directSumObj_gradedColorRestrictionPow (m : ℕ) :
    ∃ E : ∀ M : GradedModuleCat.{v} (contentGradedPiece P Λ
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

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
