/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient

/-!
# The valuation on the residue field of the support

A valuation `w` on a commutative ring `R` vanishes on its support `𝔭 = supp w`, a prime ideal.
So `w` descends to the domain `R ⧸ 𝔭` (`Valuation.onQuot`), where its support is trivial
(`Valuation.onQuot_ne_zero`), and then extends to the fraction field `κ(𝔭) = 𝔭.ResidueField`
(`Valuation.extendToLocalization`). The result is `Valuation.residueFieldValuation`, valued in
the same group as `w`.

The prime `𝔭` is a parameter, together with a proof that it is the support of `w`, so that the
construction also applies to an ideal that is the support only propositionally, such as the
support of a point of the valuation spectrum.

## Main definitions

* `Valuation.residueFieldValuation`: the valuation induced by `w` on `κ(supp w)`.

## Main results

* `Valuation.onQuot_ne_zero`: on `R ⧸ supp w` the valuation has trivial support.
* `Valuation.exists_mul_algebraMap_residueField_eq`: every element of `κ(supp w)` is a fraction of
  elements of `R` whose denominator has nonzero value.
* `Valuation.residueFieldValuation_algebraMap_quotient`,
  `Valuation.residueFieldValuation_algebraMap`: the residue-field valuation restricts to the
  quotient valuation along `R ⧸ 𝔭 → κ(𝔭)`, and to `w` along `R → κ(𝔭)`.
* `Valuation.residueFieldValuation_mk'`: the value of a fraction.
* `Valuation.residueFieldValuation_comap_algebraMap`: `w` is the pullback of its residue-field
  valuation.
-/

public section

namespace Valuation

variable {R : Type*} [CommRing R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (w : Valuation R Γ₀) {𝔭 : Ideal R}

/-- **On the quotient by its support, a valuation has trivial support**: a nonzero class has
nonzero value. -/
theorem onQuot_ne_zero (h : 𝔭 = w.supp) {x : R ⧸ 𝔭} (hx : x ≠ 0) : w.onQuot h.le x ≠ 0 := by
  subst h
  rwa [Ne, ← mem_supp_iff, supp_quot_supp, Ideal.zero_eq_bot, Ideal.mem_bot]

variable [𝔭.IsPrime]

/-- Every element of the residue field `κ(𝔭)` at the support `𝔭` of `w` is a fraction `x / y` of
elements of `R` with `w y ≠ 0`. -/
theorem exists_mul_algebraMap_residueField_eq (h : 𝔭 = w.supp) (z : 𝔭.ResidueField) :
    ∃ x y : R, w y ≠ 0 ∧ z * algebraMap R 𝔭.ResidueField y = algebraMap R 𝔭.ResidueField x := by
  obtain ⟨⟨x, y, hy⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ 𝔭)) z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨x, y, ?_, by simpa only [Ideal.algebraMap_quotient_residueField_mk] using hxy⟩
  have hw := w.onQuot_ne_zero h (nonZeroDivisors.ne_zero hy)
  rwa [← comap_apply, onQuot_comap_eq] at hw

/-- The **residue-field valuation** of `w`: for `𝔭 = supp w`, the valuation `w` descended to
`R ⧸ 𝔭` and extended to its fraction field `κ(𝔭) = 𝔭.ResidueField`. -/
noncomputable def residueFieldValuation (h : 𝔭 = w.supp) : Valuation 𝔭.ResidueField Γ₀ :=
  (w.onQuot h.le).extendToLocalization
    (fun _ hs ↦ w.onQuot_ne_zero h (nonZeroDivisors.ne_zero hs)) 𝔭.ResidueField

/-- The residue-field valuation restricts to the quotient valuation along `R ⧸ 𝔭 → κ(𝔭)`. -/
@[simp]
theorem residueFieldValuation_algebraMap_quotient (h : 𝔭 = w.supp) (x : R ⧸ 𝔭) :
    w.residueFieldValuation h (algebraMap (R ⧸ 𝔭) 𝔭.ResidueField x) = w.onQuot h.le x :=
  (w.onQuot h.le).extendToLocalization_apply_map_apply _ _ x

/-- **The residue-field valuation restricts to `w`** along `R → κ(𝔭)`. -/
@[simp]
theorem residueFieldValuation_algebraMap (h : 𝔭 = w.supp) (r : R) :
    w.residueFieldValuation h (algebraMap R 𝔭.ResidueField r) = w r := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ 𝔭), residueFieldValuation_algebraMap_quotient]
  exact DFunLike.congr_fun (w.onQuot_comap_eq h.le) r

/-- **The residue-field valuation on a fraction**: the value of `x / s` is the quotient of the
values of `x` and `s` under the quotient valuation. -/
theorem residueFieldValuation_mk' (h : 𝔭 = w.supp) (x : R ⧸ 𝔭) (s : nonZeroDivisors (R ⧸ 𝔭)) :
    w.residueFieldValuation h (IsLocalization.mk' 𝔭.ResidueField x s) =
      w.onQuot h.le x / w.onQuot h.le s := by
  rw [div_eq_mul_inv]
  exact (w.onQuot h.le).extendToLocalization_mk' _ _ x s

/-- **`w` is the pullback of its residue-field valuation** along `R → κ(𝔭)`. -/
@[simp]
theorem residueFieldValuation_comap_algebraMap (h : 𝔭 = w.supp) :
    (w.residueFieldValuation h).comap (algebraMap R 𝔭.ResidueField) = w := by
  ext r
  exact w.residueFieldValuation_algebraMap h r

end Valuation
