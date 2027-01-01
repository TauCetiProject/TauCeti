/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.FieldTheory.Kummer.Radical.Tower
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.RingTheory.Derivation.Valuation.Kummer
import TauCeti.RingTheory.Valuation.AlgebraicExtension

/-!
# Logarithmic derivations along tame radical towers

Let `K / F` be a field extension and `W` a valuation ring of `K`, with valuation `w`, whose
restriction to `F` has an archimedean value group. Let `m` be a unit of `W`, and suppose that `F`
contains a primitive `ℓ`-th root of unity for every prime divisor `ℓ` of `m`. If a derivation `δ`
of `K` satisfies `w (δ x) ≤ w x` for all `x ∈ F`, then it does so on every radical tower of exponent
`m` over `F`
(`IntermediateField.IsRadicalTower`): each step of the tower is a tame Kummer extension, to which
`Derivation.valuation_apply_algebraMap_le_of_pow_eq` applies.

## Main results

* `Derivation.valuation_apply_le_of_isRadicalTower`: logarithmic derivations along radical towers of
  exponent prime to the residue characteristic.
-/

public section

open IntermediateField

namespace Derivation

variable {R F K : Type*} [CommRing R] [Field F] [Field K] [Algebra F K] [Algebra R K]
  {δ : Derivation R K K} {W : ValuationSubring K}

/-- One step `L = E(d)`, `d ^ n ∈ E`, of `Derivation.valuation_apply_le_of_isRadicalTower`. -/
private theorem valuation_apply_le_of_eq_sup {E L : IntermediateField F K}
    [MulArchimedean (W.comap (algebraMap L K)).ValueGroup] {n : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (hn : W.valuation (n : K) = 1) {d : K} (hd : d ^ n ∈ E)
    (hL : L = E ⊔ F⟮d⟯) (h : ∀ x ∈ E, W.valuation (δ x) ≤ W.valuation x) :
    ∀ x ∈ L, W.valuation (δ x) ≤ W.valuation x := by
  have hdL : d ∈ L := hL ▸ le_sup_right (a := E) (mem_adjoin_simple_self F d)
  let : Algebra E L := (inclusion (hL ▸ le_sup_left : E ≤ L)).toRingHom.toAlgebra
  have : IsScalarTower E L K := .of_algebraMap_eq fun _ ↦ rfl
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have hd' : (⟨d, hdL⟩ : L) ^ n = algebraMap E L ⟨_, hd⟩ := Subtype.ext rfl
  have htop := TauCeti.IntermediateField.adjoin_eq_top_of_eq_sup (E := E) (fun _ ↦ rfl)
    {(⟨d, hdL⟩ : L)} (by simpa using hL)
  have := TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top
    (hζ.map_of_injective (algebraMap F E).injective) hd' htop
  exact fun x hx ↦ valuation_apply_algebraMap_le_of_pow_eq (E := E) (L := L) hn hd' htop
    (fun x ↦ h _ x.property) ⟨x, hx⟩

/-- **Logarithmic derivations along tame radical towers.** Let `W` be a valuation ring of `K` whose
restriction to the subfield `F` has an archimedean value group, and let `m` be a unit of `W` such
that `F` contains a primitive `ℓ`-th root of unity for every prime divisor `ℓ` of `m`. If a
derivation `δ` of `K` satisfies `w (δ x) ≤ w x` for all `x ∈ F`, then it does so on every radical
tower of exponent `m` in `K`. For `m = 4`, for instance, only the root of unity `-1` is needed. -/
theorem valuation_apply_le_of_isRadicalTower {m : ℕ}
    [MulArchimedean (W.comap (algebraMap F K)).ValueGroup]
    (hζ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ∃ ζ : F, IsPrimitiveRoot ζ ℓ)
    (hm : W.valuation (m : K) = 1)
    (hδ : ∀ x : F, W.valuation (δ (algebraMap F K x)) ≤ W.valuation (algebraMap F K x))
    {E : IntermediateField F K} (hE : E.IsRadicalTower m) :
    ∀ x ∈ E, W.valuation (δ x) ≤ W.valuation x := by
  induction hE with
  | bot =>
    rintro _ ⟨x, rfl⟩
    exact hδ x
  | @sup_adjoin E hE ℓ hℓ hℓm d hd ih =>
    have := (hE.sup_adjoin hℓ hℓm hd).finiteDimensional
    have : MulArchimedean ((W.comap (algebraMap ↥(E ⊔ F⟮d⟯) K)).comap
        (algebraMap F ↥(E ⊔ F⟮d⟯))).ValueGroup := by
      rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    have := (W.comap (algebraMap ↥(E ⊔ F⟮d⟯) K)).mulArchimedean_valueGroup_of_isAlgebraic (K := F)
    obtain ⟨ζ, hζℓ⟩ := hζ ℓ hℓ hℓm
    obtain ⟨c, rfl⟩ := hℓm
    have hℓ1 : W.valuation (ℓ : K) = 1 := by
      have hle (a : ℕ) : W.valuation (a : K) ≤ 1 := (W.valuation_le_one_iff _).2 (natCast_mem W a)
      refine (hle ℓ).antisymm ?_
      rw [← hm, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right' (hle c)
    exact valuation_apply_le_of_eq_sup hζℓ hℓ1 hd rfl ih

end Derivation
