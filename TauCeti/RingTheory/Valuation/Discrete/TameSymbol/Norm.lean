/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.Basic
import TauCeti.RingTheory.Norm.Basic
import TauCeti.RingTheory.Valuation.Discrete.Basic
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Discrete.Norm

/-!
# The tame symbol of a norm

Let `w` be a valuation on `E` extending a valuation `v` on `F`, both surjective onto `ℤᵐ⁰`, such
that the valuation ring of `w` is a finite module over that of `v`; for instance let `E` be a finite
extension of a complete discretely valued field `F`. This file proves the projection formula

`∂_v{N_{E/F}(y), g} = N_{l/k}(∂_w{y, g})` for `y ∈ Eˣ` and `g ∈ Fˣ`

for the tame symbol, where `l / k` is the extension of residue fields. Neither `E / F` nor `l / k`
needs to be separable. When both `y` and `g` have odd order the formula contains the sign of the
leading coefficient of the norm of a uniformizer
(`Valuation.HasExtension.unitPartResidue_normUnits`), which cancels the difference between the
signs `(-1) ^ (ord y · ord g)` in the tame symbols at `v` and at `w`.

For a place of a function field and an entry of order zero, with a product over several places of
the extension, the formula is `TauCeti.Place.normUnits_tameValue_normUnits`.

## Main results

* `Valuation.tameSymbol_normUnits`: `∂_v{N y, g} = N_{l/k}(∂_w{y, g})`.
* `Valuation.tameSymbol_normUnits_right`: `∂_v{g, N y} = N_{l/k}(∂_w{g, y})`.

## References

* C. Weibel, *The K-book*, Corollary III.7.6.3 and Exercise III.7.8.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Lemma 7.3.10.
-/

public section

open IsLocalRing TauCeti

open scoped WithZero

namespace Valuation

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
  (w : Valuation E ℤᵐ⁰) [v.HasExtension w] [Module.Finite v.valuationSubring w.valuationSubring]

/-- **The projection formula for the tame symbol**: `∂_v{N y, g} = N_{l/k}(∂_w{y, g})` for `y ∈ Eˣ`
and `g ∈ Fˣ`, where `N` is the norm of `E / F` and `l / k` is the extension of residue fields. -/
theorem tameSymbol_normUnits (hv : Function.Surjective v) (hw : Function.Surjective w)
    (y : Eˣ) (g : Fˣ) :
    v.tameSymbol (Algebra.normUnits F y) g =
      Algebra.normUnits (ResidueField v.valuationSubring)
        (w.tameSymbol y (Units.map (algebraMap F E : F →* E) g)) := by
  have := IsRankOneDiscrete.of_surjective hv
  have := IsRankOneDiscrete.of_surjective hw
  obtain ⟨t, ht⟩ := v.surjective_iff_exists_ord_eq_one.1 hv
  obtain ⟨s, hs⟩ := w.surjective_iff_exists_ord_eq_one.1 hw
  have he : 0 < w.ramificationIdx F := HasExtension.ramificationIdx_pos v w
  have hg : w.ord ((Units.map (algebraMap F E : F →* E) g : Eˣ) : E) =
      w.ramificationIdx F * v.ord (g : F) := ord_algebraMap_of_surjective v w hv hw g
  have hneg : Algebra.normUnits (ResidueField v.valuationSubring)
      (-1 : (ResidueField w.valuationSubring)ˣ) = (-1) ^
        Module.finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) := by
    ext
    simp [Algebra.norm_neg_one]
  rw [v.tameSymbol_eq_unitPart t ht, w.tameSymbol_eq_unitPart s hs,
    HasExtension.unitPartResidue_normUnits v w t ht s hs,
    v.unitPartResidue_map_algebraMap w t ht s hs g, Algebra.coe_normUnits,
    HasExtension.ord_norm v w hv hw, hg]
  simp only [map_mul, map_zpow, hneg, Algebra.normUnits_unitsMap_algebraMap]
  generalize w.ramificationIdx F = e at he ⊢
  generalize Module.finrank (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) = f
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero he.ne'
  generalize w.ord (y : E) = m
  generalize v.ord (g : F) = n
  generalize Algebra.normUnits (ResidueField v.valuationSubring) (w.unitPartResidue s hs y) = A
  generalize Algebra.normUnits (ResidueField v.valuationSubring)
    (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t)) = C
  generalize v.unitPartResidue t ht g = B
  -- Both sides are now products of powers of `-1`, `A`, `B` and `C` with the same exponents.
  apply Additive.ofMul.injective
  simp only [Nat.add_sub_cancel, ofMul_mul, ofMul_zpow, ofMul_pow, ofMul_inv]
  module

/-- **The projection formula for the tame symbol**, with the norm on the right:
`∂_v{g, N y} = N_{l/k}(∂_w{g, y})` for `y ∈ Eˣ` and `g ∈ Fˣ`. -/
theorem tameSymbol_normUnits_right (hv : Function.Surjective v) (hw : Function.Surjective w)
    (g : Fˣ) (y : Eˣ) :
    v.tameSymbol g (Algebra.normUnits F y) =
      Algebra.normUnits (ResidueField v.valuationSubring)
        (w.tameSymbol (Units.map (algebraMap F E : F →* E) g) y) := by
  rw [tameSymbol_swap, tameSymbol_normUnits v w hv hw, ← _root_.map_inv, ← tameSymbol_swap]

end Valuation
