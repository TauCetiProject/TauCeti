/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.QCalculus.Plethystic.Logarithm
import TauCeti.Algebra.Group.Units.Basic

/-!
# Plethystic coefficients and admissible power series

Let `R` be a commutative `ℚ`-algebra with an action `ψ : ℕ+ →* (R →+* R)`, and let `q : R` satisfy
`ψ_r q = q ^ r`. The main example is `R = ℚ(q)` with `ψ_r` the substitution `q ↦ q ^ r`. If
`q - 1` is a unit, a power series `F` with constant coefficient `1` has a unique family of
*plethystic coefficients* `L_n ∈ R`, for `n ≠ 0`, with

`log F = -∑ (n ≠ 0), ∑ (ℓ ≥ 1), ψ_ℓ(L_n) t ^ (ℓ n) / (ℓ (1 - q ^ ℓ))`.

They are `L_n = (q - 1) [t ^ n] Log F`, for the plethystic logarithm `Log`. The series `F` is
*admissible* if all of them lie in `ℤ[q, q⁻¹]`. This is the integrality condition on the exponents
of the expansion of `F` as a product of Pochhammer symbols `(q ^ i t ^ n; q)_∞`.

## Main definitions

* `MvPowerSeries.plethysticCoeff ψ q F n`: the plethystic coefficient `L_n` of `F`.
* `MvPowerSeries.IsPlethysticAdmissible ψ q F`: `F` has constant coefficient `1` and plethystic
  coefficients in `ℤ[q, q⁻¹]`.

## Main results

* `MvPowerSeries.plethysticCoeff_eq_iff`: the characterization of the family `L_n` by the displayed
  expansion of `log F`.
* `MvPowerSeries.plethysticCoeff_inj`: the family `L_n` determines `F`.
* `MvPowerSeries.plethysticCoeff_mul`, `MvPowerSeries.plethysticCoeff_prod`,
  `MvPowerSeries.plethysticCoeff_torusScale`: products give sums, and the `q`-shift by `a`
  multiplies `L_n` by `q ^ ⟨a, n⟩`.
* `MvPowerSeries.plethysticCoeff_one_sub_monomial`, `MvPowerSeries.plethysticCoeff_eq_mul_coeff`:
  the values at `1 - c t ^ k`, and the lowest terms.
* `MvPowerSeries.IsPlethysticAdmissible.mul`, `MvPowerSeries.IsPlethysticAdmissible.prod`,
  `MvPowerSeries.IsPlethysticAdmissible.of_mul_eq_one`,
  `MvPowerSeries.IsPlethysticAdmissible.torusScale`: closure under products, inverses and shifts.
* `MvPowerSeries.isPlethysticAdmissible_of_coeff_mem`: a series with constant coefficient `1` and
  coefficients in `ℤ[q, q⁻¹]` is admissible.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, Definition 1.7, (27)–(28), and §2.2, (60)–(64).
-/

public section

open Finset LaurentPolynomial

namespace MvPowerSeries

variable {σ R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  (ψ : ℕ+ →* (R →+* R))

/-! ### Plethystic coefficients -/

/-- The *plethystic coefficient* `L_n = (q - 1) [t ^ n] Log F` of a power series `F` with constant
coefficient `1`. When `q - 1` is a unit, `plethysticCoeff_eq_iff` characterizes the family. -/
noncomputable def plethysticCoeff (q : R) (F : MvPowerSeries σ R) (n : σ →₀ ℕ) : R :=
  (q - 1) * coeff n (plethysticLog ψ F)

theorem plethysticCoeff_def (q : R) (F : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    plethysticCoeff ψ q F n = (q - 1) * coeff n (plethysticLog ψ F) :=
  (rfl)

@[simp]
theorem plethysticCoeff_zero (q : R) (F : MvPowerSeries σ R) : plethysticCoeff ψ q F 0 = 0 := by
  simp [plethysticCoeff]

@[simp]
theorem plethysticCoeff_one (q : R) (n : σ →₀ ℕ) :
    plethysticCoeff ψ q (1 : MvPowerSeries σ R) n = 0 := by
  simp [plethysticCoeff]

/-- The plethystic coefficients of a product are the sums of those of the factors. -/
theorem plethysticCoeff_mul (q : R) {F G : MvPowerSeries σ R} (hF : constantCoeff F = 1)
    (hG : constantCoeff G = 1) (n : σ →₀ ℕ) :
    plethysticCoeff ψ q (F * G) n = plethysticCoeff ψ q F n + plethysticCoeff ψ q G n := by
  rw [plethysticCoeff, plethysticLog_mul ψ hF hG, map_add, mul_add, plethysticCoeff,
    plethysticCoeff]

/-- The plethystic coefficients of a finite product are the sums of those of the factors. -/
theorem plethysticCoeff_prod (q : R) {ι : Type*} {s : Finset ι} {F : ι → MvPowerSeries σ R}
    (hF : ∀ i ∈ s, constantCoeff (F i) = 1) (n : σ →₀ ℕ) :
    plethysticCoeff ψ q (∏ i ∈ s, F i) n = ∑ i ∈ s, plethysticCoeff ψ q (F i) n := by
  simp only [plethysticCoeff, plethysticLog_prod ψ hF, map_sum, mul_sum]

/-- The plethystic coefficients of the inverse are the negatives of those of the series. -/
theorem plethysticCoeff_eq_neg_of_mul_eq_one (q : R) {F G : MvPowerSeries σ R}
    (hF : constantCoeff F = 1) (h : F * G = 1) (n : σ →₀ ℕ) :
    plethysticCoeff ψ q G n = -plethysticCoeff ψ q F n := by
  have hG : constantCoeff G = 1 := by simpa [hF] using congrArg constantCoeff h
  rw [eq_neg_iff_add_eq_zero, add_comm, ← plethysticCoeff_mul ψ q hF hG, h, plethysticCoeff_one]

/-- The `q`-shift `t i ↦ q ^ a i * t i` multiplies `L_n` by `q ^ ⟨a, n⟩`. -/
theorem plethysticCoeff_torusScale {q : Rˣ} (hq : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ))
    (a : σ → ℤ) {F : MvPowerSeries σ R} (hF : constantCoeff F = 1) (n : σ →₀ ℕ) :
    plethysticCoeff ψ q (torusScale q a F) n =
      ((q ^ n.sum fun i m ↦ a i * (m : ℤ) : Rˣ) : R) * plethysticCoeff ψ q F n := by
  rw [plethysticCoeff, plethysticLog_torusScale ψ hq a hF, coeff_torusScale, plethysticCoeff,
    mul_left_comm]

variable {ψ} in
/-- The plethystic coefficients commute with ring homomorphisms that commute with the actions. -/
theorem map_plethysticCoeff {ψ' : ℕ+ →* (S →+* S)} {φ : R →+* S}
    (hφ : ∀ r x, φ (ψ r x) = ψ' r (φ x)) (q : R) {F : MvPowerSeries σ R}
    (hF : constantCoeff F = 1) (n : σ →₀ ℕ) :
    φ (plethysticCoeff ψ q F n) = plethysticCoeff ψ' (φ q) (map φ F) n := by
  rw [plethysticCoeff, plethysticCoeff, ← map_plethysticLog hφ hF, coeff_map, map_mul, map_sub,
    map_one]

/-- If `ψ_r c = c ^ r` for all `r`, then the only nonzero plethystic coefficient of `1 - c t ^ k` is
`L_k = (1 - q) c`. -/
theorem plethysticCoeff_one_sub_monomial (q : R) {k : σ →₀ ℕ} (hk : k ≠ 0) {c : R}
    (hc : ∀ r : ℕ+, ψ r c = c ^ (r : ℕ)) (n : σ →₀ ℕ) :
    plethysticCoeff ψ q (1 - monomial k c) n = (1 - q) * coeff n (monomial k c) := by
  rw [plethysticCoeff, plethysticLog_one_sub_monomial ψ hk hc, map_neg, mul_neg, ← neg_mul, neg_sub]

/-- **Lowest terms.** If `q - 1` is not a zero divisor and the plethystic coefficients of `F` below
`n` vanish, then `L_n = (q - 1) [t ^ n] F`. -/
theorem plethysticCoeff_eq_mul_coeff {q : R} (hq : IsLeftRegular (q - 1)) {F : MvPowerSeries σ R}
    (hF : constantCoeff F = 1) {n : σ →₀ ℕ} (hn : n ≠ 0)
    (h : ∀ k < n, plethysticCoeff ψ q F k = 0) :
    plethysticCoeff ψ q F n = (q - 1) * coeff n F := by
  rw [plethysticCoeff, coeff_plethysticLog_eq_coeff ψ hF hn fun k hk ↦
    hq.mul_left_eq_zero_iff.1 (h k hk)]

/-- If `q - 1` is not a zero divisor, then a power series with constant coefficient `1` is
determined by its plethystic coefficients. -/
theorem plethysticCoeff_inj {q : R} (hq : IsLeftRegular (q - 1)) {F G : MvPowerSeries σ R}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    plethysticCoeff ψ q F = plethysticCoeff ψ q G ↔ F = G := by
  rw [← plethysticLog_inj ψ hF hG, funext_iff, MvPowerSeries.ext_iff]
  exact forall_congr' fun n ↦ hq.eq_iff

/-- **Characterization of the plethystic coefficients.** If `q - 1` is a unit and `ψ_r q = q ^ r`,
then the plethystic coefficients of `F`, collected in the power series `L = ∑ L_n t ^ n`, are the
only series without constant term such that `log F = ∑ (ℓ ≥ 1), (ψ_ℓ L) / (ℓ (q ^ ℓ - 1))`. Here
`ψ_ℓ` also replaces every variable by its `ℓ`-th power, and only the divisors `ℓ` of `|n|`
contribute to the coefficient of `t ^ n`. -/
theorem plethysticCoeff_eq_iff {q : R} (hq1 : IsUnit (q - 1))
    (hq : ∀ r : ℕ+, ψ r q = q ^ (r : ℕ)) {F L : MvPowerSeries σ R} (hF : constantCoeff F = 1) :
    (∀ n, plethysticCoeff ψ q F n = coeff n L) ↔ constantCoeff L = 0 ∧
      ∀ n, coeff n (logOf F) = ∑ r ∈ n.degree.divisors,
        (r : ℚ)⁻¹ • (Ring.inverse (q ^ r - 1) * coeff n (adamsExpand ψ r.toPNat' L)) := by
  obtain ⟨u, hu⟩ := hq1
  have hinv {r : ℕ} (hr : 0 < r) :
      ψ r.toPNat' ((u⁻¹ : Rˣ) : R) = Ring.inverse (q ^ r - 1) := by
    rw [← Ring.inverse_unit, u.isUnit.map_ringInverse, hu, map_sub, map_one, hq,
      PNat.toPNat'_coe hr]
  have hC : (∀ n, plethysticCoeff ψ q F n = coeff n L) ↔
      plethysticLog ψ F = C ((u⁻¹ : Rˣ) : R) * L := by
    simp only [MvPowerSeries.ext_iff, coeff_C_mul, plethysticCoeff, ← hu,
      Units.eq_inv_mul_iff_mul_eq]
  rw [hC, plethysticLog_eq_iff ψ hF, map_mul, constantCoeff_C, Units.mul_right_eq_zero,
    MvPowerSeries.ext_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ?_
  rw [eq_comm, coeff_adamsSum_zeta]
  refine Eq.congr_right (sum_congr rfl fun r hr ↦ ?_)
  rw [map_mul, adamsExpand_C, coeff_C_mul, hinv (Nat.pos_of_mem_divisors hr)]

/-! ### Admissibility -/

/-- A power series `F` over `R` is *admissible* with respect to the action `ψ` and the unit `q` if
it has constant coefficient `1` and all its plethystic coefficients `L_n = (q - 1) [t ^ n] Log F`
lie in the subring `ℤ[q, q⁻¹]` of `R`. The definition is meant for `ψ_r q = q ^ r` and `q - 1` a
unit. -/
structure IsPlethysticAdmissible (q : Rˣ) (F : MvPowerSeries σ R) : Prop where
  /-- The constant coefficient is `1`. -/
  constantCoeff_eq_one : constantCoeff F = 1
  /-- The plethystic coefficients are integral Laurent polynomials in `q`. -/
  plethysticCoeff_mem (n : σ →₀ ℕ) :
    plethysticCoeff ψ (q : R) F n ∈ (LaurentPolynomial.eval₂ (Int.castRingHom R) q).range

namespace IsPlethysticAdmissible

variable {ψ} {q : Rˣ} {F G : MvPowerSeries σ R}

/-- The series `1` is admissible. -/
theorem one : IsPlethysticAdmissible ψ q (1 : MvPowerSeries σ R) :=
  ⟨map_one _, fun n ↦ by rw [plethysticCoeff_one]; exact zero_mem _⟩

/-- Products of admissible series are admissible. -/
theorem mul (hF : IsPlethysticAdmissible ψ q F) (hG : IsPlethysticAdmissible ψ q G) :
    IsPlethysticAdmissible ψ q (F * G) where
  constantCoeff_eq_one := by
    rw [map_mul, hF.constantCoeff_eq_one, hG.constantCoeff_eq_one, one_mul]
  plethysticCoeff_mem n := by
    rw [plethysticCoeff_mul ψ _ hF.constantCoeff_eq_one hG.constantCoeff_eq_one]
    exact add_mem (hF.plethysticCoeff_mem n) (hG.plethysticCoeff_mem n)

/-- Finite products of admissible series are admissible. -/
theorem prod {ι : Type*} {s : Finset ι} {F : ι → MvPowerSeries σ R}
    (hF : ∀ i ∈ s, IsPlethysticAdmissible ψ q (F i)) :
    IsPlethysticAdmissible ψ q (∏ i ∈ s, F i) :=
  prod_induction _ _ (fun _ _ ↦ mul) one hF

/-- Inverses of admissible series are admissible. -/
theorem of_mul_eq_one (hF : IsPlethysticAdmissible ψ q F) (h : F * G = 1) :
    IsPlethysticAdmissible ψ q G where
  constantCoeff_eq_one := by
    simpa [hF.constantCoeff_eq_one] using congrArg constantCoeff h
  plethysticCoeff_mem n := by
    rw [plethysticCoeff_eq_neg_of_mul_eq_one ψ _ hF.constantCoeff_eq_one h]
    exact neg_mem (hF.plethysticCoeff_mem n)

/-- Admissibility is preserved by the `q`-shifts of the variables. -/
theorem torusScale (hq : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ)) (hF : IsPlethysticAdmissible ψ q F)
    (a : σ → ℤ) : IsPlethysticAdmissible ψ q (torusScale q a F) where
  constantCoeff_eq_one := by rw [constantCoeff_torusScale, hF.constantCoeff_eq_one]
  plethysticCoeff_mem n := by
    rw [plethysticCoeff_torusScale ψ hq a hF.constantCoeff_eq_one]
    exact mul_mem ⟨T _, LaurentPolynomial.eval₂_T _ _ _⟩ (hF.plethysticCoeff_mem n)

end IsPlethysticAdmissible

/-- The plethystic logarithm of a series with constant coefficient `1` and coefficients in
`ℤ[q, q⁻¹]` has coefficients in `ℤ[q, q⁻¹]`. -/
theorem coeff_plethysticLog_mem_range_eval₂ {q : Rˣ}
    (hq : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ)) {F : MvPowerSeries σ R} (hF : constantCoeff F = 1)
    (h : ∀ n, coeff n F ∈ (LaurentPolynomial.eval₂ (Int.castRingHom R) q).range) (n : σ →₀ ℕ) :
    coeff n (plethysticLog ψ F) ∈ (LaurentPolynomial.eval₂ (Int.castRingHom R) q).range := by
  -- The subring `ℤ[q, q⁻¹]` is generated by the powers of `q`, and `ψ_r (q ^ k) = (q ^ k) ^ r`.
  have hle : Subring.closure (Set.range fun k : ℤ ↦ ((q ^ k : Rˣ) : R)) ≤
      (LaurentPolynomial.eval₂ (Int.castRingHom R) q).range :=
    Subring.closure_le.2 <| Set.range_subset_iff.2 fun k ↦ ⟨T k, LaurentPolynomial.eval₂_T _ _ _⟩
  refine hle (coeff_plethysticLog_mem ψ (Set.forall_mem_range.2 fun k r ↦ ?_) hF (fun n ↦ ?_) n)
  · rw [Units.map_val_zpow (v := q ^ (r : ℕ)) (by rw [hq, Units.val_pow_eq_pow_val]),
      ← zpow_natCast, zpow_comm, zpow_natCast, Units.val_pow_eq_pow_val]
  · obtain ⟨p, hp⟩ := h n
    rw [← hp]
    clear hp
    induction p using LaurentPolynomial.induction_on' with
    | add p p' hp hp' => rw [map_add]; exact add_mem hp hp'
    | C_mul_T k c =>
      rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
      exact mul_mem (by simp) (Subring.subset_closure ⟨k, rfl⟩)

/-- A series with constant coefficient `1` and coefficients in `ℤ[q, q⁻¹]` is admissible. The
converse fails: the coefficients of an admissible series can have the denominators `1 - q ^ n`. -/
theorem isPlethysticAdmissible_of_coeff_mem {q : Rˣ} (hq : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ))
    {F : MvPowerSeries σ R} (hF : constantCoeff F = 1)
    (h : ∀ n, coeff n F ∈ (LaurentPolynomial.eval₂ (Int.castRingHom R) q).range) :
    IsPlethysticAdmissible ψ q F where
  constantCoeff_eq_one := hF
  plethysticCoeff_mem n := mul_mem (sub_mem ⟨T 1, by simp⟩ (one_mem _))
    (coeff_plethysticLog_mem_range_eval₂ ψ hq hF h n)

end MvPowerSeries
