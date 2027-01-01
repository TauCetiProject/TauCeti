/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.MvPowerSeries.Expand

/-!
# The action of the positive integers on multivariate power series

Let `ψ : ℕ+ →* (R →+* R)` be an action of the multiplicative monoid of positive integers on a
commutative ring `R` by ring endomorphisms, such as the Adams operations of a `ℚ`-algebra with
λ-structure or the substitutions `q ↦ q ^ r`. It extends to power series over `R`: the integer `r`
acts on the coefficients by `ψ_r` and replaces every variable by its `r`-th power.

`PowerSeries.adamsExpand` is the case of one variable and of the substitutions `q ↦ q ^ r` on
Laurent series.

## Main definitions

* `MvPowerSeries.adamsExpand ψ`: the action of `ℕ+` on power series.

## Main results

* `MvPowerSeries.coeff_adamsExpand_nsmul`, `MvPowerSeries.coeff_adamsExpand_eq_zero`: the
  coefficients of `ψ_r f` at the multiples of `r` and elsewhere.
* `MvPowerSeries.coeff_adamsExpand_congr`: for `r > 1` and `n ≠ 0`, the coefficient of `ψ_r f` at
  `t ^ n` depends only on coefficients of `f` at smaller exponents.
* `MvPowerSeries.adamsExpand_one_left`: the trivial action on the coefficients.
* `MvPowerSeries.adamsExpand_C`, `MvPowerSeries.adamsExpand_X`,
  `MvPowerSeries.adamsExpand_monomial`: the values on constants, variables and monomials.
* `MvPowerSeries.map_adamsExpand`: compatibility with equivariant ring homomorphisms.
-/

public section

namespace MvPowerSeries

variable {σ R S : Type*} [CommRing R] [CommRing S] (ψ : ℕ+ →* (R →+* R))

/-- The action of the positive integers on power series: `r` acts on the coefficients by `ψ_r` and
replaces every variable by its `r`-th power. -/
noncomputable def adamsExpand : ℕ+ →* (MvPowerSeries σ R →+* MvPowerSeries σ R) where
  toFun r := ((expand (r : ℕ) r.ne_zero : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) :
    MvPowerSeries σ R →+* MvPowerSeries σ R).comp (map (ψ r))
  map_one' := by ext; simp
  map_mul' r s := by
    refine RingHom.ext fun f ↦ ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe, map_mul, RingHom.mul_def, map_expand,
      PNat.mul_coe, map_comp]
    exact expand_mul _ r.ne_zero _ s.ne_zero _

theorem adamsExpand_apply (r : ℕ+) (f : MvPowerSeries σ R) :
    adamsExpand ψ r f = expand (r : ℕ) r.ne_zero (map (ψ r) f) :=
  (rfl)

/-- For the trivial action on the coefficients, `r` only replaces every variable by its `r`-th
power. -/
theorem adamsExpand_one_left (r : ℕ+) (f : MvPowerSeries σ R) :
    adamsExpand 1 r f = expand (r : ℕ) r.ne_zero f := by
  rw [adamsExpand_apply, one_apply, RingHom.one_def, map_id, RingHom.id_apply]

@[simp]
theorem coeff_adamsExpand_nsmul (r : ℕ+) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff ((r : ℕ) • n) (adamsExpand ψ r f) = ψ r (coeff n f) := by
  rw [adamsExpand_apply, coeff_expand_smul, coeff_map]

/-- The coefficients of `ψ_r f` vanish away from the multiples of `r`. -/
theorem coeff_adamsExpand_eq_zero {r : ℕ+} {n : σ →₀ ℕ} (h : ∀ k, (r : ℕ) • k ≠ n)
    (f : MvPowerSeries σ R) : coeff n (adamsExpand ψ r f) = 0 := by
  by_contra hne
  rw [adamsExpand_apply, coeff_apply] at hne
  obtain ⟨k, _, hk⟩ := support_expand_subset _ r.ne_zero _ (Function.mem_support.2 hne)
  exact h k hk

/-- Either `n` is a multiple `r k`, and `coeff_adamsExpand_nsmul` computes the coefficient of
`ψ_r f` at `t ^ n`, or this coefficient vanishes for every `f`. -/
theorem exists_nsmul_eq_or_coeff_adamsExpand_eq_zero (r : ℕ+) (n : σ →₀ ℕ) :
    (∃ k, (r : ℕ) • k = n) ∨ ∀ f : MvPowerSeries σ R, coeff n (adamsExpand ψ r f) = 0 :=
  or_iff_not_imp_left.2 fun h ↦ coeff_adamsExpand_eq_zero ψ (not_exists.1 h)

/-- The case distinction `exists_nsmul_eq_or_coeff_adamsExpand_eq_zero` for `r > 1` and `n ≠ 0`,
where `n = r k` implies `k < n`. -/
theorem exists_lt_nsmul_eq_or_coeff_adamsExpand_eq_zero {r : ℕ+} (hr : 1 < (r : ℕ)) {n : σ →₀ ℕ}
    (hn : n ≠ 0) :
    (∃ k < n, (r : ℕ) • k = n) ∨ ∀ f : MvPowerSeries σ R, coeff n (adamsExpand ψ r f) = 0 := by
  refine (exists_nsmul_eq_or_coeff_adamsExpand_eq_zero ψ r n).imp_left ?_
  rintro ⟨k, rfl⟩
  exact ⟨k, lt_smul_of_one_lt_left (pos_iff_ne_zero.2 (right_ne_zero_of_smul hn)) hr, rfl⟩

/-- For `r > 1` and `n ≠ 0`, the coefficient of `ψ_r f` at `t ^ n` depends only on the coefficients
of `f` at the `t ^ k` with `0 < k < n`. -/
theorem coeff_adamsExpand_congr {r : ℕ+} (hr : 1 < (r : ℕ)) {n : σ →₀ ℕ} {f g : MvPowerSeries σ R}
    (h : ∀ k < n, k ≠ 0 → coeff k f = coeff k g) (hn : n ≠ 0) :
    coeff n (adamsExpand ψ r f) = coeff n (adamsExpand ψ r g) := by
  obtain ⟨k, hk, rfl⟩ | h0 := exists_lt_nsmul_eq_or_coeff_adamsExpand_eq_zero ψ hr hn
  · rw [coeff_adamsExpand_nsmul, coeff_adamsExpand_nsmul, h k hk (right_ne_zero_of_smul hn)]
  · rw [h0, h0]

@[simp]
theorem constantCoeff_adamsExpand (r : ℕ+) (f : MvPowerSeries σ R) :
    constantCoeff (adamsExpand ψ r f) = ψ r (constantCoeff f) := by
  rw [adamsExpand_apply, constantCoeff_expand, constantCoeff_map]

@[simp]
theorem adamsExpand_monomial (r : ℕ+) (n : σ →₀ ℕ) (c : R) :
    adamsExpand ψ r (monomial n c) = monomial ((r : ℕ) • n) (ψ r c) := by
  rw [adamsExpand_apply, map_monomial, expand_monomial]

@[simp]
theorem adamsExpand_C (r : ℕ+) (c : R) :
    adamsExpand ψ r (C c : MvPowerSeries σ R) = C (ψ r c) := by
  rw [adamsExpand_apply, map_C, expand_C]

@[simp]
theorem adamsExpand_X (r : ℕ+) (i : σ) :
    adamsExpand ψ r (X i : MvPowerSeries σ R) = X i ^ (r : ℕ) := by
  rw [adamsExpand_apply, map_X, expand_X]

variable {ψ} in
/-- A ring homomorphism that commutes with the actions on the coefficients commutes with the
actions on power series. -/
theorem map_adamsExpand {ψ' : ℕ+ →* (S →+* S)} {φ : R →+* S} (hφ : ∀ r x, φ (ψ r x) = ψ' r (φ x))
    (r : ℕ+) (f : MvPowerSeries σ R) :
    map φ (adamsExpand ψ r f) = adamsExpand ψ' r (map φ f) := by
  rw [adamsExpand_apply, adamsExpand_apply, map_expand, ← RingHom.comp_apply, ← RingHom.comp_apply,
    ← map_comp, ← map_comp, RingHom.ext (hφ r) (g := (ψ' r).comp φ) (f := φ.comp (ψ r))]

end MvPowerSeries
