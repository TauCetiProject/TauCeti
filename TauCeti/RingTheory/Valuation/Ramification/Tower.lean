/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Extension

/-!
# Towers of valued fields

Restricting one valuation `w` on `Ω` along a scalar tower `A → B → Ω` gives an extension
`w|_A ⊆ w|_B` (`Valuation.HasExtension.comap_algebraMap`), so subfields of a common valued field
form towers of valued fields.

Let `vM` on `M` extend `vL` on `L`, which extends `vK` on `K`, in a tower of fields `M / L / K`
on which `vM` also extends `vK`. The valuation rings `K₀ ⊆ L₀ ⊆ M₀` form a scalar tower, and hence
so do the residue fields. The residue degree `f = [k_L : k_K]` is therefore multiplicative:
`[k_M : k_K] = [k_L : k_K] · [k_M : k_L]`, the companion of the tower law
`Valuation.ramificationIdx_tower` for the value-group ramification index `e`. Both sides are `0`
when the residue extension `k_M / k_K` is infinite.

## Main results

* `Valuation.HasExtension.comap_algebraMap`: restrictions of a valuation along a scalar tower are
  extensions of each other.
* `Valuation.HasExtension.comap_algebraMap_self`: a valuation extends its restriction.
* `Valuation.HasExtension.isScalarTower_integer`: the valuation integers of a tower of valued
  rings form a scalar tower.
* `Valuation.HasExtension.isScalarTower_valuationSubring`: the valuation rings of a tower of
  valued fields form a scalar tower.
* `Valuation.HasExtension.finrank_residueField_tower`: the residue degree is multiplicative in
  towers.
* `Valuation.HasExtension.finrank_residueField_eq_of_ringEquiv`,
  `Valuation.HasExtension.finrank_residueField_eq_of_isEquiv`: the residue degree is invariant under
  compatible isomorphisms of the valuation rings, and under equivalence of the valuations.

## References

* F.-V. Kuhlmann, *A classification of Artin–Schreier defect extensions and characterizations of
  defectless fields*, Illinois J. Math. 54 (2010), 397–448, (1.2).
-/

public section

open IsLocalRing Module

namespace Valuation.HasExtension

/-- **Restrictions of one valuation along a scalar tower are extensions**: for `A → B → Ω` and a
valuation `w` on `Ω`, the restriction of `w` to `B` extends its restriction to `A`. -/
instance comap_algebraMap {A B Ω Γ : Type*} [CommRing A] [CommRing B] [Ring Ω] [Algebra A B]
    [Algebra A Ω] [Algebra B Ω] [IsScalarTower A B Ω] [LinearOrderedCommMonoidWithZero Γ]
    (w : Valuation Ω Γ) :
    (w.comap (algebraMap A Ω)).HasExtension (w.comap (algebraMap B Ω)) :=
  ⟨by rw [← comap_comp, ← IsScalarTower.algebraMap_eq]⟩

/-- A valuation extends its restriction along an algebra map. -/
instance comap_algebraMap_self {A B Γ : Type*} [CommRing A] [Ring B] [Algebra A B]
    [LinearOrderedCommMonoidWithZero Γ] (w : Valuation B Γ) :
    (w.comap (algebraMap A B)).HasExtension w :=
  ⟨.refl⟩

/-- **The valuation integers of a tower of valued rings form a scalar tower** `R₀ → A₀ → B₀`. -/
instance isScalarTower_integer {R A B Γ₀ Γ₁ Γ₂ : Type*} [CommRing R] [CommRing A] [Ring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vR : Valuation R Γ₀) (vA : Valuation A Γ₁) (vB : Valuation B Γ₂)
    [vR.HasExtension vA] [vA.HasExtension vB] [vR.HasExtension vB] :
    IsScalarTower vR.integer vA.integer vB.integer :=
  .of_algebraMap_eq fun x ↦ Subtype.ext <| by
    simp only [val_algebraMap, ← IsScalarTower.algebraMap_apply]

variable {K L M Γ₀ Γ₁ Γ₂ : Type*} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  [LinearOrderedCommGroupWithZero Γ₂]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) (vM : Valuation M Γ₂)
  [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM]

/-- **The valuation rings of a tower of valued fields form a scalar tower** `K₀ → L₀ → M₀`. -/
instance isScalarTower_valuationSubring :
    IsScalarTower vK.valuationSubring vL.valuationSubring vM.valuationSubring :=
  inferInstanceAs (IsScalarTower vK.integer vL.integer vM.integer)

/-- **The residue degree is multiplicative in towers**:
`[k_M : k_K] = [k_L : k_K] · [k_M : k_L]`, with both sides `0` when `k_M / k_K` is infinite. -/
theorem finrank_residueField_tower :
    finrank (ResidueField vK.valuationSubring) (ResidueField vM.valuationSubring) =
      finrank (ResidueField vK.valuationSubring) (ResidueField vL.valuationSubring) *
        finrank (ResidueField vL.valuationSubring) (ResidueField vM.valuationSubring) :=
  (finrank_mul_finrank _ _ _).symm

section Congr

variable {K K' L L' Γ₀ Γ₀' Γ₁ Γ₁' : Type*} [Field K] [Field K'] [Field L] [Field L']
  [Algebra K L] [Algebra K' L']
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']
  [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₁']

/-- **Isomorphic extensions of valuation rings have the same residue degree**: isomorphisms `i` of
the valuation rings of the base fields and `j` of those of the extensions that commute with the
inclusions give `[k_w : k_v] = [k_w' : k_v']`. -/
theorem finrank_residueField_eq_of_ringEquiv {v : Valuation K Γ₀} {v' : Valuation K' Γ₀'}
    {w : Valuation L Γ₁} {w' : Valuation L' Γ₁'} [v.HasExtension w] [v'.HasExtension w']
    (i : v.valuationSubring ≃+* v'.valuationSubring)
    (j : w.valuationSubring ≃+* w'.valuationSubring)
    (h : ∀ x : v.valuationSubring,
      (j (algebraMap v.valuationSubring w.valuationSubring x) : L') = algebraMap K' L' (i x)) :
    finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) =
      finrank (ResidueField v'.valuationSubring) (ResidueField w'.valuationSubring) := by
  have hi (x) : ResidueField.mapEquiv i (residue _ x) = residue _ (i x) :=
    ResidueField.map_residue _ x
  have hj (x) : ResidueField.mapEquiv j (residue _ x) = residue _ (j x) :=
    ResidueField.map_residue _ x
  refine Algebra.finrank_eq_of_equiv_equiv (ResidueField.mapEquiv i) (ResidueField.mapEquiv j) ?_
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hi, hj,
    algebraMap_residue_eq_residue_algebraMap]
  congr 1
  ext
  rw [coe_algebraMap_valuationSubring_eq, h]

/-- **The residue degree only depends on the equivalence classes of the two valuations.** -/
theorem finrank_residueField_eq_of_isEquiv {v : Valuation K Γ₀}
    {v' : Valuation K Γ₀'} {w : Valuation L Γ₁} {w' : Valuation L Γ₁'} [v.HasExtension w]
    [v'.HasExtension w'] (hv : v.IsEquiv v') (hw : w.IsEquiv w') :
    finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) =
      finrank (ResidueField v'.valuationSubring) (ResidueField w'.valuationSubring) :=
  finrank_residueField_eq_of_ringEquiv
    (RingEquiv.subringCongr congr(($((isEquiv_iff_valuationSubring v v').1 hv)).toSubring))
    (RingEquiv.subringCongr congr(($((isEquiv_iff_valuationSubring w w').1 hw)).toSubring))
    fun x ↦ by
      rw [RingEquiv.coe_subringCongr_apply, RingEquiv.coe_subringCongr_apply,
        coe_algebraMap_valuationSubring_eq]

end Congr

end Valuation.HasExtension
