/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# The symmetric-power series of a pre-λ structure

For a pre-λ structure `Λ` on a commutative ring `R`, the *symmetric-power series* of `x : R` is

`σ_t x = λ_{-t}(x)⁻¹ = λ_{-t}(-x)`,

the inverse of the total operation evaluated at `-t`. On the Grothendieck ring of vector bundles
with its exterior-power structure, the coefficient of `tⁿ` in `σ_t [V]` is the class of the `n`-th
symmetric power of `V`: the Koszul complex gives `∑_{i + j = n} (-1)ⁱ [Λⁱ V] [Symʲ V] = 0` for
`n ≥ 1`. Since `λ_{-t}` turns sums into products and is invertible, `σ_t` is defined on all
virtual classes, turns sums into products, and has constant coefficient `1` and linear
coefficient `x`.

On a line element `l`, that is `λ_t l = 1 + l t`, the series is the geometric series
`σ_t l = (1 - l t)⁻¹ = ∑ₙ lⁿ tⁿ`. When `1` is a line element, as for the trivial line bundle,
subtracting a rank `r` multiplies by `(1 - t)ʳ`: `σ_t (x - r) = σ_t x · (1 - t)ʳ`. In particular
`σ_t (1 - 1) = 1`, so trivial summands of a virtual class of rank zero contribute nothing. These
series are the building blocks of the characteristic series `Θ_q` of the Witten genus
(`TauCeti.PreLambdaStructure.wittenTheta`).

## Main definitions

* `TauCeti.PreLambdaStructure.symSeries`: the symmetric-power series `σ_t x = λ_{-t}(-x)`.

## Main results

* `TauCeti.PreLambdaStructure.symSeries_mul_rescale_totalSeries`: `σ_t x · λ_{-t} x = 1`.
* `TauCeti.PreLambdaStructure.symSeries_add`: `σ_t (x + y) = σ_t x · σ_t y`.
* `TauCeti.PreLambdaStructure.IsLine.symSeries_eq`: `σ_t l = ∑ₙ lⁿ tⁿ` for a line element `l`.
* `TauCeti.PreLambdaStructure.symSeries_sub_natCast`: `σ_t (x - r) = σ_t x · (1 - t)ʳ` when `1`
  is a line element.
* `TauCeti.PreLambdaStructure.IsLine.symSeries_add_sub_two_mul`: for line elements `l`, `m`,
  `σ_t(l + m - 2) (1 - l t) (1 - m t) = (1 - t)²`.
* `TauCeti.PreLambdaHom.map_symSeries`: morphisms of pre-λ structures preserve `σ_t`.

## References

* M. F. Atiyah, *K-theory*, W. A. Benjamin (1967), §3.1.
* D. Yau, *Lambda-rings*, World Scientific (2010), §1.1.
-/

public noncomputable section

open PowerSeries

namespace TauCeti

namespace PreLambdaStructure

variable {R : Type*} [CommRing R] (Λ : PreLambdaStructure R)

/-- The **symmetric-power series** `σ_t x = λ_{-t}(-x)` of a pre-λ structure, the inverse of the
total operation `λ_{-t} x` at `-t` (`TauCeti.PreLambdaStructure.symSeries_mul_rescale_totalSeries`).
On classes of vector bundles its coefficients are the classes of the symmetric powers. -/
def symSeries (x : R) : R⟦X⟧ :=
  rescale (-1) (Λ.totalSeries (-x))

theorem symSeries_def (x : R) : Λ.symSeries x = rescale (-1) (Λ.totalSeries (-x)) :=
  (rfl)

@[simp]
theorem coeff_symSeries (n : ℕ) (x : R) :
    coeff n (Λ.symSeries x) = (-1) ^ n * Λ.lambda n (-x) := by
  rw [symSeries_def, coeff_rescale, coeff_totalSeries]

@[simp]
theorem constantCoeff_symSeries (x : R) : constantCoeff (Λ.symSeries x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_symSeries]
  simp

theorem coeff_one_symSeries (x : R) : coeff 1 (Λ.symSeries x) = x := by
  simp

theorem isUnit_symSeries (x : R) : IsUnit (Λ.symSeries x) :=
  isUnit_iff_constantCoeff.2 (by simp)

/-- The symmetric-power series inverts the total operation at `-t`: `σ_t x · λ_{-t} x = 1`. -/
theorem symSeries_mul_rescale_totalSeries (x : R) :
    Λ.symSeries x * rescale (-1) (Λ.totalSeries x) = 1 := by
  rw [symSeries_def, ← map_mul, totalSeries_neg_mul, map_one]

theorem rescale_totalSeries_mul_symSeries (x : R) :
    rescale (-1) (Λ.totalSeries x) * Λ.symSeries x = 1 := by
  rw [mul_comm, symSeries_mul_rescale_totalSeries]

/-- The symmetric-power series is the inverse of the total operation at `-t`. -/
theorem symSeries_eq_invOfUnit (x : R) :
    Λ.symSeries x = invOfUnit (rescale (-1) (Λ.totalSeries x)) 1 := by
  have h : constantCoeff (rescale (-1) (Λ.totalSeries x)) = ((1 : Rˣ) : R) := by
    simp [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  rw [← mul_one (Λ.symSeries x), ← mul_invOfUnit (rescale (-1) (Λ.totalSeries x)) 1 h,
    ← mul_assoc, symSeries_mul_rescale_totalSeries, one_mul]

/-- The sum law: the symmetric-power series turns sums into products. -/
theorem symSeries_add (x y : R) : Λ.symSeries (x + y) = Λ.symSeries x * Λ.symSeries y := by
  rw [symSeries_def, neg_add, totalSeries_add, map_mul, ← symSeries_def, ← symSeries_def]

@[simp]
theorem symSeries_zero : Λ.symSeries 0 = 1 := by
  rw [symSeries_def, neg_zero, totalSeries_zero, map_one]

/-- On a virtual negative, the symmetric-power series is the total operation at `-t`. -/
theorem symSeries_neg (x : R) : Λ.symSeries (-x) = rescale (-1) (Λ.totalSeries x) := by
  rw [symSeries_def, neg_neg]

theorem symSeries_sub (x y : R) :
    Λ.symSeries (x - y) = Λ.symSeries x * rescale (-1) (Λ.totalSeries y) := by
  rw [sub_eq_add_neg, symSeries_add, symSeries_neg]

theorem symSeries_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    Λ.symSeries (∑ i ∈ s, f i) = ∏ i ∈ s, Λ.symSeries (f i) := by
  simp only [symSeries_def, ← Finset.sum_neg_distrib, totalSeries_sum, map_prod]

theorem symSeries_nsmul (n : ℕ) (x : R) : Λ.symSeries (n • x) = Λ.symSeries x ^ n := by
  rw [symSeries_def, ← smul_neg, totalSeries_nsmul, map_pow, ← symSeries_def]

/-! ### Line elements -/

variable {Λ}

/-- On a line element `l` the symmetric-power series is the geometric series `∑ₙ lⁿ tⁿ`. -/
theorem IsLine.symSeries_eq {l : R} (h : Λ.IsLine l) :
    Λ.symSeries l = PowerSeries.mk fun n => l ^ n := by
  ext n
  rw [coeff_symSeries, h.lambda_neg, coeff_mk, ← mul_pow, neg_one_mul, neg_neg]

/-- On a line element `l` the symmetric-power series inverts `1 - l t`. -/
theorem IsLine.symSeries_mul_one_sub {l : R} (h : Λ.IsLine l) :
    Λ.symSeries l * (1 - C l * X) = 1 := by
  rw [h.symSeries_eq, powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one]

/-- On the negative of a line element `l` the symmetric-power series is `1 - l t`. -/
theorem IsLine.symSeries_neg {l : R} (h : Λ.IsLine l) : Λ.symSeries (-l) = 1 - C l * X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [Λ.symSeries_neg, coeff_rescale]
  · simp [Λ.symSeries_neg, coeff_rescale, h.lambda_eq_zero (n := n + 2) (by omega)]

/-- **Subtracting a rank.** When `1` is a line element, `σ_t (x - r) = σ_t x · (1 - t)ʳ` for every
natural number `r`. -/
theorem symSeries_sub_natCast (h₁ : Λ.IsLine 1) (x : R) (r : ℕ) :
    Λ.symSeries (x - r) = Λ.symSeries x * (1 - X) ^ r := by
  rw [sub_eq_add_neg, symSeries_add, ← nsmul_one, ← smul_neg, symSeries_nsmul, h₁.symSeries_neg,
    map_one, one_mul]

/-- For line elements `l` and `m`, when `1` is also a line element,
`σ_t(l + m - 2) = (1 - t)² / ((1 - l t) (1 - m t))`. -/
theorem IsLine.symSeries_add_sub_two_mul {l m : R} (hl : Λ.IsLine l) (hm : Λ.IsLine m)
    (h₁ : Λ.IsLine 1) :
    Λ.symSeries (l + m - 2) * ((1 - C l * X) * (1 - C m * X)) = (1 - X) ^ 2 := by
  have h2 : (2 : R) = ((2 : ℕ) : R) := by norm_num
  rw [h2, symSeries_sub_natCast h₁, symSeries_add]
  linear_combination (Λ.symSeries m * (1 - C m * X) * (1 - X) ^ 2) * hl.symSeries_mul_one_sub +
    (1 - X) ^ 2 * hm.symSeries_mul_one_sub

end PreLambdaStructure

namespace PreLambdaHom

variable {R S : Type*} [CommRing R] [CommRing S]
variable {Λ : PreLambdaStructure R} {Λ' : PreLambdaStructure S}

/-- A morphism of pre-λ structures carries the symmetric-power series of `x` to that of its
image. -/
theorem map_symSeries (f : PreLambdaHom Λ Λ') (x : R) :
    PowerSeries.map (f : R →+* S) (Λ.symSeries x) = Λ'.symSeries (f x) := by
  ext n
  simp

end PreLambdaHom

end TauCeti
