/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HochschildHomology
public import TauCeti.RingTheory.HochschildHomology.HKR.Basic

/-!
# Comparison of the two antisymmetrization maps on Hochschild homology

Let `A` be a commutative `k`-algebra. The antisymmetrization map `εₙ` from differential forms to
Hochschild homology is defined both on the Hochschild complex
(`TauCeti.formsToHochschildCommHomology`) and on the normalized complex on which Connes' operator
acts (`TauCeti.normalizedHochschildChains.hkrAntisymmetrization`). This file shows that the two maps
correspond under the identification `TauCeti.hochschildHomologySelfIso` of the two homologies. Hence
one of them is bijective exactly when the other is. No hypothesis on `k` or `A` is needed.

## Main results

* `TauCeti.normalizedBimoduleHochschildChainsSelfEquiv_mk_antisymmetrizedHochschildChain`: the
  antisymmetrized chains of the two complexes correspond.
* `TauCeti.normalizedHochschildChains.hochschildHomologySelfIso_hom_formsToHochschildCommHomology`:
  the two antisymmetrization maps agree.
* `TauCeti.normalizedHochschildChains.hkrAntisymmetrization_bijective_iff`: one is bijective exactly
  when the other is.

## References

* J.-L. Loday, *Cyclic Homology*, §1.3.
-/

public section

open CategoryTheory Function
open scoped KaehlerDifferential

namespace TauCeti

universe u

/-- Moving the coefficient to the zeroth slot turns the class of the antisymmetrized Hochschild
chain into the normalized antisymmetrized chain. -/
@[simp]
theorem normalizedBimoduleHochschildChainsSelfEquiv_mk_antisymmetrizedHochschildChain
    {k A : Type u} [CommRing k] [Ring A] [Algebra k A] {n : ℕ} (a₀ : A) (a : Fin n → A) :
    normalizedBimoduleHochschildChainsSelfEquiv k A n
        (Submodule.Quotient.mk (antisymmetrizedHochschildChain k A A n a₀ a)) =
      normalizedHochschildChains.antisymmetrizedChain k A n a₀ a := by
  rw [antisymmetrizedHochschildChain_apply, normalizedHochschildChains.antisymmetrizedChain_apply,
    ← Submodule.mkQ_apply, map_sum, map_sum]
  simp only [Units.smul_def, map_zsmul, Submodule.mkQ_apply,
    normalizedBimoduleHochschildChainsSelfEquiv_mk_tmul_tprod]

namespace normalizedHochschildChains

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}

/-- **The two antisymmetrization maps agree**: the identification of Hochschild homology with the
homology of the normalized chains carries `εₙ`, defined on the Hochschild complex, to
`hkrAntisymmetrization`. -/
theorem hochschildHomologySelfIso_hom_formsToHochschildCommHomology (ω : ⋀[A]^n (Ω[A⁄k])) :
    (hochschildHomologySelfIso k A n).hom ((hochschildCommHomologyRestrictScalarsIso k A A n).hom
      (formsToHochschildCommHomology k A n ω)) = hkrAntisymmetrization k A n ω := by
  let := zerothFactorHomologyModule k A n
  induction ω using DeRham.induction_elementary with
  | add ω η hω hη =>
    rw [map_add, hochschildCommHomologyRestrictScalarsIso_hom_add, map_add, hω, hη, map_add]
  | elem a₀ a =>
    obtain ⟨w, hw⟩ := exists_iCycles_hochschildChainComplex_eq
      (hochschildCommAntisymmetrizedCycle k a₀ a)
    rw [DeRham.elementary_def, hkrAntisymmetrization_smul_ιMulti,
      formsToHochschildCommHomology_smul_ιMulti,
      hochschildCommHomologyRestrictScalarsIso_hom_homologyπ _ w hw, hochschildHomologySelfIso_hom,
      HomologicalComplex.moduleCat_homologyMap_homologyπ]
    refine (antisymmetrizedClass_eq_homologyπ_of_chain k A ?_).symm
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, HomologicalComplex.comp_f,
      ModuleCat.comp_apply, normalizedBimoduleHochschildChainComplexSelfIso_hom_f_apply, hw,
      iCycles_hochschildCommAntisymmetrizedCycle]
    exact (congrArg _ (normalizedBimoduleHochschildChainComplexπ_f_apply k A A _)).trans
      (normalizedBimoduleHochschildChainsSelfEquiv_mk_antisymmetrizedHochschildChain a₀ a)

/-- The antisymmetrization map on normalized chains is bijective exactly when the one on the
Hochschild complex is. -/
theorem hkrAntisymmetrization_bijective_iff :
    Bijective (hkrAntisymmetrization k A n) ↔ Bijective (formsToHochschildCommHomology k A n) := by
  rw [show ⇑(hkrAntisymmetrization k A n) = (hochschildHomologySelfIso k A n).hom ∘
      (hochschildCommHomologyRestrictScalarsIso k A A n).hom ∘
        formsToHochschildCommHomology k A n from
    funext fun ω ↦ (hochschildHomologySelfIso_hom_formsToHochschildCommHomology ω).symm]
  exact (Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso _) _).trans
    (Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso _) _)

end normalizedHochschildChains

end TauCeti
