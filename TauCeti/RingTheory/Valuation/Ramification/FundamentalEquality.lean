/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.Valuation.Ramification.Idx
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Valuation.FiniteExtension
import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import TauCeti.RingTheory.Valuation.Ramification.InitialIndex
import TauCeti.RingTheory.Valuation.ValuationRing.Free
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The fundamental equality for a finite extension of valuation rings

Let `vL` be a valuation on a field `L` extending a valuation `vK` on a subfield `K`, with valuation
rings `𝒪_K ⊆ 𝒪_L`, ramification index `e` and residue degree `f`. For finite `L / K` the fundamental
inequality `e f ≤ [L : K]` holds
(`Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank`). If `𝒪_L` is a finite
`𝒪_K`-module, it is an equality: `𝒪_L` is then free over `𝒪_K` of rank `[L : K]`, and this rank
is `ε f` for the initial index `ε ≤ e` (`Valuation.initialIndex_le_ramificationIdx`).

## Main results

* `Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank`: `e f = [L : K]` if
  `𝒪_L` is a finite `𝒪_K`-module.
* `Valuation.HasExtension.ramificationIdx_eq_and_finrank_residueField_eq_of_coprime`: for valuations
  on `F ⊆ E ⊆ E'` and `F ⊆ F' ⊆ E'` with finite extensions of valuation rings, if
  `[E' : F'] = [E : F]` is prime to `[F' : F]`, then `e(E'/E) = e(F'/F)` and `f(E'/F') = f(E/F)`.
-/

public section

open IsLocalRing

namespace Valuation.HasExtension

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

/-- **The fundamental equality** `e f = [L : K]` when the valuation ring of `vL` is a finite module
over that of `vK`. The value groups are arbitrary, and neither `L / K` nor the extension of residue
fields needs to be separable. -/
theorem ramificationIdx_mul_finrank_residueField_eq_finrank
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    vL.ramificationIdx K * Module.finrank (ResidueField vK.valuationSubring)
      (ResidueField vL.valuationSubring) = Module.finrank K L := by
  have : Module.Finite K L := moduleFinite_of_moduleFinite_valuationSubring vK vL
  refine (ramificationIdx_mul_finrank_residueField_le_finrank vK vL).antisymm ?_
  -- `[L : K]` is the rank of the free module `𝒪_L` over `𝒪_K`, which is `ε f`, and `ε ≤ e`.
  rw [IsFractionRing.finrank_eq vK.valuationSubring K vL.valuationSubring L,
    ← TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_eq_finrank_of_isLocalRing,
    ← initialIndex_eq_ideal_ramificationIdx,
    TauCeti.IsLocalRing.inertiaDeg_maximalIdeal]
  exact Nat.mul_le_mul_right _ (vL.initialIndex_le_ramificationIdx K)

/-- **Ramification index and residue degree under a base change of coprime degree.** Let `w'` on
`E'` extend `w` on `E` and `v'` on `F'`, both of which extend `v` on `F`, and let the valuation
rings of `w` and `v'` be finite over that of `v`, and that of `w'` over that of `v'`. If
`[E' : F'] = [E : F]` is prime to `[F' : F]`, then `e(E'/E) = e(F'/F)` and
`f(E'/F') = f(E/F)`. -/
theorem ramificationIdx_eq_and_finrank_residueField_eq_of_coprime
    {F E F' E' Γ Δ Γ' Δ' : Type*} [Field F] [Field E] [Field F'] [Field E']
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    [LinearOrderedCommGroupWithZero Γ'] [LinearOrderedCommGroupWithZero Δ']
    [Algebra F E] [Algebra F F'] [Algebra F' E'] [Algebra E E'] [Algebra F E']
    [IsScalarTower F F' E'] [IsScalarTower F E E']
    (v : Valuation F Γ) (w : Valuation E Δ) (v' : Valuation F' Γ') (w' : Valuation E' Δ')
    [v.HasExtension w] [v.HasExtension v'] [v'.HasExtension w'] [w.HasExtension w']
    [Module.Finite v.valuationSubring w.valuationSubring]
    [Module.Finite v.valuationSubring v'.valuationSubring]
    [Module.Finite v'.valuationSubring w'.valuationSubring]
    (hcop : (Module.finrank F E).Coprime (Module.finrank F F'))
    (hE : Module.finrank F' E' = Module.finrank F E) :
    w'.ramificationIdx E = v'.ramificationIdx F ∧
      Module.finrank (ResidueField v'.valuationSubring) (ResidueField w'.valuationSubring) =
        Module.finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) := by
  have : Module.Finite F E := moduleFinite_of_moduleFinite_valuationSubring v w
  have hd : Module.finrank E E' = Module.finrank F F' := by
    have h := Module.finrank_mul_finrank F F' E'
    rw [← Module.finrank_mul_finrank F E E', hE, mul_comm] at h
    exact (Nat.eq_of_mul_eq_mul_left Module.finrank_pos h).symm
  have h₁ := ramificationIdx_mul_finrank_residueField_eq_finrank v w
  have h₂ := ramificationIdx_mul_finrank_residueField_eq_finrank v v'
  have h₃ := (ramificationIdx_mul_finrank_residueField_eq_finrank v' w').trans hE
  -- `𝒪_{w'}` is finite over `𝒪_v`, hence over `𝒪_w`.
  have : v.HasExtension w' := .comp v v' w'
  have : IsScalarTower v.valuationSubring v'.valuationSubring w'.valuationSubring :=
    .of_algebraMap_eq fun a ↦ Subtype.ext (by
      simpa using IsScalarTower.algebraMap_apply F F' E' (a : F))
  have : IsScalarTower v.valuationSubring w.valuationSubring w'.valuationSubring :=
    .of_algebraMap_eq fun a ↦ Subtype.ext (by
      simpa using IsScalarTower.algebraMap_apply F E E' (a : F))
  have : Module.Finite v.valuationSubring w'.valuationSubring := .trans v'.valuationSubring _
  have : Module.Finite w.valuationSubring w'.valuationSubring :=
    .of_restrictScalars_finite v.valuationSubring _ _
  have h₄ := (ramificationIdx_mul_finrank_residueField_eq_finrank w w').trans hd
  -- `e(E/F) e(E'/E) = e(F'/F) e(E'/F')`, where `e(E/F)` and `e(E'/F')` divide `[E : F]` and the two
  -- others divide `[F' : F]`.
  have htower : w.ramificationIdx F * w'.ramificationIdx E =
      v'.ramificationIdx F * w'.ramificationIdx F' := by
    rw [← ramificationIdx_tower F w w', ← ramificationIdx_tower F v' w']
  have he : w.ramificationIdx F = w'.ramificationIdx F' := Nat.dvd_antisymm
    ((Nat.Coprime.of_dvd ⟨_, h₁.symm⟩ ⟨_, h₂.symm⟩ hcop).dvd_of_dvd_mul_left ⟨_, htower.symm⟩)
    ((Nat.Coprime.of_dvd ⟨_, h₃.symm⟩ ⟨_, h₄.symm⟩ hcop).dvd_of_dvd_mul_right
      ⟨_, htower.trans (mul_comm _ _)⟩)
  have hpos : 0 < w'.ramificationIdx F' :=
    Nat.pos_of_mul_pos_right (h₃ ▸ Module.finrank_pos : 0 < _ * _)
  rw [he] at htower h₁
  exact ⟨Nat.eq_of_mul_eq_mul_left hpos (htower.trans (mul_comm _ _)),
    Nat.eq_of_mul_eq_mul_left hpos (h₃.trans h₁.symm)⟩

end Valuation.HasExtension
