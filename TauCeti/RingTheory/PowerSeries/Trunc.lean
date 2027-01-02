/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.RingTheory.MvPowerSeries.Inverse
import Mathlib.Algebra.Ring.Identities

/-!
# Truncations and finite expansions of power series

This file collects facts used to compare power series to a finite order `m`:
* the truncation `trunc m φ` vanishes exactly when `φ` has order at least `m`,
* two power series have equal `m`-truncations if and only if their coefficients agree below `m`,
  and they are equal once they agree modulo every power of `X`; a series is congruent to its
  `m`-truncation modulo `X ^ m`, and truncation commutes with the Euler operator `X * d⁄dX`,
* the `m`-truncations of products, finite products, powers, `inv.aux a φ`, `invOfUnit φ u`, `φ⁻¹`,
  integer powers `u ^ k`, and products `(u ^ k) * d⁄dX u` of a unit `u : R⟦X⟧ˣ` depend only on a
  finite truncation of the input,
* equality of coefficients through degree `n` is preserved by multiplication and reflected
  by multiplication by a unit denominator,
* the coefficients of a finite expansion `∑_{i < m} aᵢ Xⁱ` are the `aᵢ`, read as zero from degree
  `m` on,
* the coefficients of a polynomial times a power series expand along the polynomial monomials,
  and
* evaluating the `n`-truncation at an element with `x ^ n = 0` sees only the coefficients
  below `n`.

## Main results

* `PowerSeries.trunc_eq_zero_iff_le_order`: `trunc m φ = 0 ↔ m ≤ order φ`.
* `PowerSeries.trunc_eq_trunc_iff`: `trunc m φ = trunc m ψ ↔ ∀ n < m, coeff n φ = coeff n ψ`.
* `PowerSeries.trunc_mk_natCard_congr`: the `m`-truncation of a series counting the elements with
  a property `p n` in degree `n` depends only on the properties `p n` with `n < m`.
* `PowerSeries.coe_trunc_eq_self_of_coeff_eq_zero`: a series vanishing from degree `m` on is its
  `m`-truncation.
* `PowerSeries.exists_coe_eq_iff`: a series is a polynomial exactly when its coefficients vanish
  from some degree on.
* `PowerSeries.coeff_mul_coe_eq_zero`: if the coefficients of `φ` vanish from degree `b` on and
  `p` is a polynomial of degree at most `c`, those of `φ * p` vanish from degree `b + c` on.
* `PowerSeries.coeff_mul_eq_of_coeff_eq`: equality of coefficients through degree `n` implies
  equality of the product coefficients in degree `n`.
* `PowerSeries.coeff_eq_of_coeff_mul_eq_of_isUnit`: cancel a unit denominator from equality
  of product coefficients through degree `n`.
* `PowerSeries.trunc_mul_eq_of_trunc_eq`, `PowerSeries.trunc_pow_eq_of_trunc_eq`,
  `PowerSeries.trunc_prod_eq_of_trunc_eq`: the `m`-th truncation of a product, power, or finite
  product depends only on `trunc m` of the factors.
* `PowerSeries.trunc_inv_aux_eq_of_trunc_eq`, `PowerSeries.trunc_invOfUnit_eq_of_trunc_eq`,
  `PowerSeries.trunc_inv_eq_of_trunc_eq`, `PowerSeries.trunc_val_inv_eq_of_trunc_eq`: the `m`-th
  truncation of an inverse power series depends only on `trunc m`.
* `PowerSeries.eq_of_forall_X_pow_dvd_sub`: two power series that agree modulo every `X ^ (n + 1)`
  are equal.
* `PowerSeries.X_pow_dvd_sub_trunc`: a power series is congruent to its `n`-truncation modulo
  `X ^ n`.
* `PowerSeries.X_mul_derivative_trunc`: truncation commutes with the Euler operator `X * d⁄dX`.
* `PowerSeries.constantCoeff_val_zpow`: the constant coefficient of `u ^ k` for a unit
  `u : R⟦X⟧ˣ` and `k : ℤ` is the `k`-th power of the constant coefficient of `u`.
* `PowerSeries.trunc_val_zpow_eq_of_trunc_eq` and
  `PowerSeries.trunc_val_zpow_mul_derivative_eq_of_trunc_eq`: the finite jets of `u ^ k` and
  `(u ^ k) * d⁄dX u` for a unit `u : R⟦X⟧ˣ` depend only on `trunc m u` and `trunc (m + 1) u`.
* `PowerSeries.coeff_sum_C_mul_X_pow`: the coefficients of `∑ i : Fin m, C (a i) * X ^ i`.
* `PowerSeries.coeff_sum_finset_C_mul_X_pow`: the coefficients of `∑ j ∈ s, C (c j) * X ^ j`.
* `PowerSeries.trunc_eq_trunc_sum_C_mul_X_pow`: a series has the `m`-truncation of its finite
  expansion along its own coefficients.
* `PowerSeries.trunc_map_sum_mul_eq`: the truncation of a combination of finite expansions, under
  a ring homomorphism to power series.
* `PowerSeries.coeff_coe_mul_eq_sum`: `coeff n (p * g) = ∑_{i < N} pᵢ coeff n (Xⁱ g)` for a
  polynomial `p` of degree less than `N`.
* `PowerSeries.mk_span_X_pow_eq_sum`: modulo `X ^ n`, a series is `∑_{k < n} cₖ Xᵏ`.
* `PowerSeries.eval_trunc`, `PowerSeries.aeval_trunc`: the value of the truncation below `n` at
  `x` is the partial sum `∑_{i < n} cᵢ xⁱ`.
* `Polynomial.exists_natDegree_le_forall_coeff_eq`: every polynomial agrees up to index `m` with
  one of degree at most `m`.
* `PowerSeries.aeval_trunc_eq_aeval_of_pow_eq_zero`: at an element with a vanishing `n`th power,
  the truncation below `n` evaluates like any polynomial with the same coefficients below `n`.
* `PowerSeries.coeff_eval_trunc`: low coefficients of `Q.eval (trunc N f)` agree with those of
  `Polynomial.aeval f Q`.
* `PowerSeries.coeff_add_X_pow_mul_pow_mul`: for `n ≠ 0`, the coefficient of degree `n` of
  `(x + X ^ n * u) ^ m * h` is that of `x ^ m * h` plus `m x(0) ^ (m - 1) u(0) h(0)`.
* `PowerSeries.coeff_pow_eq_coeff_trunc_pow_add`: the coefficient of degree `n ≠ 0` of `f ^ m`
  through the truncation of `f` below `n`.
* `PowerSeries.coeff_eq_of_eq_trunc_add_X_pow_mul`: coefficient formula for a truncation-plus-tail
  decomposition `f = trunc N f + X ^ N * (C g₀ + u)`.
* `PowerSeries.sum_coeff_mul_eq_zero_of_forall_X_pow`: a functional
  `F ↦ ∑ₚ coeff p.2 (F * q p.1) * h p` vanishes if it vanishes on the powers of `X`.
* `PowerSeries.eq_zero_of_forall_sum_coeff_X_pow_mul_ite_eq_zero`: if moreover `q` is supported at
  one index, with constant term not a zero divisor, then the corresponding `h p` vanish.
* `PowerSeries.exists_mul_toPowerSeries_shift`: shifting the starting index of a generating series
  preserves polynomiality after right multiplication by a fixed polynomial.
-/

public section

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- The truncation below degree `m` of a power series vanishes exactly when the series has
order at least `m`. -/
theorem trunc_eq_zero_iff_le_order {m : ℕ} {φ : R⟦X⟧} : trunc m φ = 0 ↔ (m : ℕ∞) ≤ φ.order := by
  rw [nat_le_order_iff]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_⟩
  · simpa [coeff_trunc, hi] using congrArg (fun p : Polynomial R ↦ p.coeff i) h
  · rw [coeff_trunc, Polynomial.coeff_zero]
    split_ifs with hi
    exacts [h i hi, rfl]

/-- Two power series with the same `m`-truncation have the same `n`-th coefficient for every
`n < m`. -/
theorem coeff_eq_of_trunc_eq {n m : ℕ} {φ ψ : R⟦X⟧} (h : trunc m φ = trunc m ψ) (hn : n < m) :
    coeff n φ = coeff n ψ := by
  have hc := congrArg (fun p : Polynomial R ↦ p.coeff n) h
  rwa [coeff_trunc, coeff_trunc, ite_eq_left hn, ite_eq_left hn] at hc

/-- Two power series have the same `m`-truncation if and only if their coefficients agree in all
degrees `< m`. -/
theorem trunc_eq_trunc_iff {m : ℕ} {φ ψ : R⟦X⟧} :
    trunc m φ = trunc m ψ ↔ ∀ n < m, coeff n φ = coeff n ψ := by
  refine ⟨fun h n hn ↦ coeff_eq_of_trunc_eq h hn,
    fun h ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_⟩
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hn
  exacts [h n hn, rfl]

/-- The `m`-truncation of a series whose coefficient of `X ^ n` is the number of elements of `α`
with a property `p n` depends only on the properties `p n` with `n < m`. -/
theorem trunc_mk_natCard_congr {α : Type*} {m : ℕ} {p q : ℕ → α → Prop}
    (h : ∀ n < m, ∀ a, p n a ↔ q n a) :
    trunc m (mk fun n ↦ (Nat.card {a // p n a} : R)) =
      trunc m (mk fun n ↦ (Nat.card {a // q n a} : R)) :=
  trunc_eq_trunc_iff.mpr fun n hn ↦ by
    rw [coeff_mk, coeff_mk, Nat.card_congr (Equiv.subtypeEquivRight (h n hn))]

/-- A power series whose coefficients vanish from degree `m` on is its `m`-truncation. -/
theorem coe_trunc_eq_self_of_coeff_eq_zero {m : ℕ} {φ : R⟦X⟧} (h : ∀ n, m ≤ n → coeff n φ = 0) :
    (trunc m φ : R⟦X⟧) = φ := by
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hn
  exacts [rfl, (h n (not_lt.mp hn)).symm]

/-- A power series is (the image of) a polynomial exactly when its coefficients vanish from some
degree on. -/
theorem exists_coe_eq_iff {φ : R⟦X⟧} :
    (∃ p : Polynomial R, (p : R⟦X⟧) = φ) ↔ ∃ m, ∀ n, m ≤ n → coeff n φ = 0 := by
  refine ⟨?_, fun ⟨m, h⟩ ↦ ⟨trunc m φ, coe_trunc_eq_self_of_coeff_eq_zero h⟩⟩
  rintro ⟨p, rfl⟩
  exact ⟨p.natDegree + 1, fun n hn ↦ by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩

/-- If the coefficients of `φ` vanish from degree `b` on and the polynomial `p` has degree at
most `c`, then the coefficients of `φ * p` vanish from degree `b + c` on. -/
theorem coeff_mul_coe_eq_zero {φ : R⟦X⟧} {p : Polynomial R} {b c n : ℕ}
    (hφ : ∀ k, b ≤ k → coeff k φ = 0) (hp : p.natDegree ≤ c) (hn : b + c ≤ n) :
    coeff n (φ * (p : R⟦X⟧)) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases hj : c < ij.2
  · rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj),
      mul_zero]
  · rw [hφ ij.1 (by omega), zero_mul]

/-- Equality of truncations at `m` implies equality of truncations at any `n ≤ m`. -/
theorem trunc_eq_of_trunc_eq_of_le {n m : ℕ} {φ ψ : R⟦X⟧} (h : trunc m φ = trunc m ψ)
    (hnm : n ≤ m) : trunc n φ = trunc n ψ :=
  trunc_eq_trunc_iff.mpr fun _ hi ↦ coeff_eq_of_trunc_eq h (hi.trans_le hnm)

/-- The `m`-truncation of a product depends only on the `m`-truncations of the factors. -/
theorem trunc_mul_eq_of_trunc_eq {m : ℕ} {f₁ f₂ g₁ g₂ : R⟦X⟧} (hf : trunc m f₁ = trunc m f₂)
    (hg : trunc m g₁ = trunc m g₂) : trunc m (f₁ * g₁) = trunc m (f₂ * g₂) := by
  rw [trunc_eq_trunc_iff]
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_eq_of_trunc_eq hf ((Nat.le_add_right x.1 x.2).trans_lt (hx ▸ hn)),
    coeff_eq_of_trunc_eq hg ((Nat.le_add_left x.2 x.1).trans_lt (hx ▸ hn))]

/-- Equal coefficients through degree `n` give equal coefficients of products in degree `n`. -/
theorem coeff_mul_eq_of_coeff_eq
    {C I D : PowerSeries R} (n : ℕ)
    (h : ∀ k ≤ n, coeff k C = coeff k I) : coeff n (C * D) = coeff n (I * D) := by
  exact coeff_eq_of_trunc_eq
    (trunc_mul_eq_of_trunc_eq
      (trunc_eq_trunc_iff.mpr fun k hk ↦ h k (Nat.lt_succ_iff.mp hk)) rfl)
    (Nat.lt_succ_self n)

/-- A unit denominator may be cancelled from equality of coefficients through a finite degree. -/
theorem coeff_eq_of_coeff_mul_eq_of_isUnit
    {C I D : PowerSeries R} (n : ℕ) (hD : IsUnit D)
    (h : ∀ k ≤ n, coeff k (C * D) = coeff k (I * D)) : coeff n C = coeff n I := by
  rcases hD with ⟨u, rfl⟩
  have hc := coeff_mul_eq_of_coeff_eq (D := (↑u⁻¹ : PowerSeries R)) n h
  simpa only [mul_assoc, u.mul_inv, mul_one] using hc

/-- The `m`-truncation of a power depends only on the `m`-truncation of the base. -/
theorem trunc_pow_eq_of_trunc_eq {m : ℕ} {f g : R⟦X⟧} (h : trunc m f = trunc m g) (k : ℕ) :
    trunc m (f ^ k) = trunc m (g ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, trunc_mul_eq_of_trunc_eq ih h]

/-- The coefficients of the finite expansion `∑_{i < m} aᵢ Xⁱ` are the `aᵢ`, and vanish from
degree `m` on. -/
theorem coeff_sum_C_mul_X_pow {m : ℕ} (a : Fin m → R) (n : ℕ) :
    coeff n (∑ i : Fin m, C (a i) * X ^ (i : ℕ)) = if h : n < m then a ⟨n, h⟩ else 0 := by
  simp only [map_sum, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨n, h⟩ fun i hi ↦ by
      have hni : n ≠ (i : ℕ) := fun hn ↦ hi (Fin.ext hn.symm)
      simp [hni]]
    simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hni : n ≠ (i : ℕ) := (i.isLt.trans_le (not_lt.mp h)).ne'
    simp [hni]

/-- The coefficients of the finite expansion `∑ j ∈ s, C (c j) * X ^ j` are `c a` for `a ∈ s`,
and vanish outside `s`. -/
theorem coeff_sum_finset_C_mul_X_pow (s : Finset ℕ) (c : ℕ → R) (a : ℕ) :
    coeff a (∑ j ∈ s, C (c j) * X ^ j) = if a ∈ s then c a else 0 := by
  classical
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  exact Finset.sum_ite_eq s a c

/-- A power series has the same `m`-truncation as its finite expansion `∑_{i < m} aᵢ Xⁱ` along its
own coefficients `aᵢ`. -/
theorem trunc_eq_trunc_sum_C_mul_X_pow (m : ℕ) (φ : R⟦X⟧) :
    trunc m φ = trunc m (∑ i : Fin m, C (coeff i φ) * X ^ (i : ℕ)) := by
  ext n
  rw [coeff_trunc, coeff_trunc, coeff_sum_C_mul_X_pow]
  split_ifs <;> rfl

/-- The coefficients of the product of a polynomial `p` and a power series `g`, expanded along the
monomials of `p` below any bound `N` on its degree. -/
theorem coeff_coe_mul_eq_sum (p : Polynomial R) (g : R⟦X⟧) {N : ℕ} (hN : p.natDegree < N)
    (n : ℕ) : coeff n ((p : R⟦X⟧) * g) = ∑ i ∈ Finset.range N, p.coeff i * coeff n (X ^ i * g) := by
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_eq_sum_range' _ hN, Finset.sum_mul,
    map_sum]
  simp [mul_assoc, coeff_C_mul]

section Relations

variable {κ : Type*} {S : Finset (κ × ℕ)} {h : κ × ℕ → R}

/-- A linear functional `F ↦ ∑ p ∈ S, coeff p.2 (F * q p.1) * h p` on power series that vanishes on
the powers of the variable vanishes. -/
theorem sum_coeff_mul_eq_zero_of_forall_X_pow {q : κ → R⟦X⟧}
    (hq : ∀ n : ℕ, ∑ p ∈ S, coeff p.2 (X ^ n * q p.1) * h p = 0) (F : R⟦X⟧) :
    ∑ p ∈ S, coeff p.2 (F * q p.1) * h p = 0 := by
  let N := S.sup Prod.snd + 1
  have hF (p) (hp : p ∈ S) : coeff p.2 (F * q p.1) =
      ∑ n ∈ Finset.range N, coeff n F * coeff p.2 (X ^ n * q p.1) := by
    rw [coeff_mul_eq_of_coeff_eq (I := (trunc N F : R⟦X⟧)) p.2 fun k hk ↦ by
        rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_left]
        exact Nat.lt_succ_of_le (hk.trans (Finset.le_sup (f := Prod.snd) hp)),
      coeff_coe_mul_eq_sum _ _ (natDegree_trunc_lt F _)]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [coeff_trunc, ite_eq_left (Finset.mem_range.1 hn)]
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [hF p hp, Finset.sum_mul], Finset.sum_comm]
  exact Finset.sum_eq_zero fun n _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum, hq n, mul_zero]

/-- If the functional `F ↦ ∑ p ∈ S, coeff p.2 (F * q p.1) * h p` vanishes on the powers of the
variable, for a family `q` that is `g` at one index `j` and zero elsewhere, and the constant term of
`g` is not a zero divisor, then the coefficients `h (j, k)` vanish. -/
theorem eq_zero_of_forall_sum_coeff_X_pow_mul_ite_eq_zero [DecidableEq κ] {j : κ} {g : R⟦X⟧}
    (hg : constantCoeff g ∈ nonZeroDivisors R)
    (hq : ∀ n : ℕ, ∑ p ∈ S, coeff p.2 (X ^ n * if p.1 = j then g else 0) * h p = 0)
    {k : ℕ} (hk : (j, k) ∈ S) : h (j, k) = 0 := by
  classical
  by_contra hne
  -- The relation for `X ^ l`, with `l` maximal such that `h (j, l) ≠ 0`, reads
  -- `constantCoeff g * h (j, l) = 0`.
  obtain ⟨⟨i, l⟩, hp, hmax⟩ :=
    Finset.exists_max_image {p ∈ S | p.1 = j ∧ h p ≠ 0} Prod.snd ⟨(j, k), by simp [hk, hne]⟩
  simp only [Finset.mem_filter] at hp hmax
  obtain ⟨hpS, rfl, hpne⟩ := hp
  have := hq l
  rw [Finset.sum_eq_single (i, l)] at this
  · exact hpne (hg.1 _
      (by simpa [coeff_X_pow_mul'] using this))
  · rintro ⟨i', m⟩ hm hne'
    by_cases hi : i' = i
    · subst hi
      by_cases hh : h (i', m) = 0
      · simp [hh]
      · have hml : m < l := lt_of_le_of_ne (hmax (i', m) ⟨hm, rfl, hh⟩) fun h ↦ hne' (by rw [h])
        simp [coeff_X_pow_mul', hml.not_ge]
    · simp [hi]
  · exact fun h ↦ absurd hpS h

end Relations

/-- The constant coefficient of an integer power of a unit `u` of `R⟦X⟧` is the same power of
the constant coefficient of `u`, as a unit of `R`. -/
theorem constantCoeff_val_zpow (u : R⟦X⟧ˣ) (k : ℤ) :
    constantCoeff (↑(u ^ k) : R⟦X⟧) =
      (↑(Units.map ((constantCoeff : R⟦X⟧ →+* R) : R⟦X⟧ →* R) u ^ k) : R) := by
  rw [← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

/-- The value at `x` of the truncation below degree `n` is the partial sum of the series. -/
theorem eval_trunc (n : ℕ) (f : R⟦X⟧) (x : R) :
    (trunc n f).eval x = ∑ i ∈ Finset.range n, coeff i f * x ^ i := by
  simp only [Polynomial.eval, eval₂_trunc_eq_sum_range, RingHom.id_apply]

/-- Coefficient formula for `f = (trunc N f : R⟦X⟧) + X ^ N * (C g₀ + u)` with `coeff 0 u = 0`. -/
theorem coeff_eq_of_eq_trunc_add_X_pow_mul {f u : R⟦X⟧} {N : ℕ} {g₀ : R}
    (hfg : f = (trunc N f : R⟦X⟧) + X ^ N * (C g₀ + u)) (hu₀ : coeff 0 u = 0) (n : ℕ) :
    coeff n f = if n < N then (trunc N f).coeff n else if n = N then g₀ else coeff (n - N) u := by
  conv_lhs => rw [hfg]
  rw [map_add, Polynomial.coeff_coe, coeff_X_pow_mul']
  by_cases hlt : n < N
  · rw [ite_eq_left hlt, ite_eq_right (not_le.mpr hlt), add_zero]
  · have hle : N ≤ n := not_lt.mp hlt
    rw [ite_eq_right hlt, coeff_trunc, ite_eq_right hlt, zero_add, ite_eq_left hle,
      map_add, coeff_C]
    rcases eq_or_ne n N with rfl | hne
    · simp [hu₀]
    · rw [ite_eq_right hne, ite_eq_right (by omega), zero_add]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- For `n < m`, the `n`-th coefficient of `PowerSeries.inv.aux a φ` depends only on `trunc m φ`. -/
theorem coeff_inv_aux_eq_of_trunc_eq {n m : ℕ} (a : R) {φ ψ : R⟦X⟧} (h : trunc m φ = trunc m ψ)
    (hn : n < m) : coeff n (PowerSeries.inv.aux a φ) = coeff n (PowerSeries.inv.aux a ψ) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  rw [coeff_inv_aux, coeff_inv_aux]
  split_ifs with hn0
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    split_ifs with hlt
    · have hx1 : x.1 < m := (Nat.le_add_right x.1 x.2).trans_lt (hx ▸ hn)
      rw [coeff_eq_of_trunc_eq h hx1, ih x.2 hlt (hlt.trans hn)]
    · rfl

/-- The `m`-truncation of `PowerSeries.inv.aux a φ` depends only on `trunc m φ`. -/
theorem trunc_inv_aux_eq_of_trunc_eq {m : ℕ} (a : R) {φ ψ : R⟦X⟧} (h : trunc m φ = trunc m ψ) :
    trunc m (PowerSeries.inv.aux a φ) = trunc m (PowerSeries.inv.aux a ψ) :=
  trunc_eq_trunc_iff.mpr fun _ hn ↦ coeff_inv_aux_eq_of_trunc_eq a h hn

/-- The `m`-truncation of `invOfUnit φ u` depends only on `trunc m φ`. -/
theorem trunc_invOfUnit_eq_of_trunc_eq {m : ℕ} {φ ψ : R⟦X⟧} (u : Rˣ) (h : trunc m φ = trunc m ψ) :
    trunc m (invOfUnit φ u) = trunc m (invOfUnit ψ u) :=
  trunc_inv_aux_eq_of_trunc_eq (↑u⁻¹ : R) h

/-- The `m`-truncation of the inverse of a unit power series depends only on the `m`-truncation of
the unit. -/
theorem trunc_val_inv_eq_of_trunc_eq {m : ℕ} {u v : R⟦X⟧ˣ}
    (h : trunc m (u : R⟦X⟧) = trunc m (v : R⟦X⟧)) :
    trunc m (↑u⁻¹ : R⟦X⟧) = trunc m (↑v⁻¹ : R⟦X⟧) := by
  rcases m with _ | m
  · simp
  · have h0 : constantCoeff (u : R⟦X⟧) = constantCoeff (v : R⟦X⟧) := by
      simpa using coeff_eq_of_trunc_eq h (Nat.zero_lt_succ m)
    have hu : Units.map (constantCoeff (R := R)).toMonoidHom u =
        Units.map (constantCoeff (R := R)).toMonoidHom v := Units.ext h0
    rw [val_inv_eq_invOfUnit, val_inv_eq_invOfUnit, hu]
    exact trunc_invOfUnit_eq_of_trunc_eq _ h

/-- The `m`-truncation of an integer power `u ^ k` of a unit `u : R⟦X⟧ˣ` depends only on
`trunc m u`. -/
theorem trunc_val_zpow_eq_of_trunc_eq {m : ℕ} {u v : R⟦X⟧ˣ}
    (h : trunc m (u : R⟦X⟧) = trunc m (v : R⟦X⟧)) (k : ℤ) :
    trunc m (↑(u ^ k) : R⟦X⟧) = trunc m (↑(v ^ k) : R⟦X⟧) := by
  rcases k with n | n
  · simpa using trunc_pow_eq_of_trunc_eq h n
  · rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
    exact trunc_pow_eq_of_trunc_eq (trunc_val_inv_eq_of_trunc_eq h) (n + 1)

/-- Two power series that agree modulo every power of `X` are equal. -/
theorem eq_of_forall_X_pow_dvd_sub {a b : R⟦X⟧} (h : ∀ n : ℕ, X ^ (n + 1) ∣ a - b) : a = b := by
  ext n
  rw [← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.1 (h n) n (Nat.lt_succ_self n)

/-- Shifting the starting index of a generating series preserves polynomiality after right
multiplication by any fixed polynomial `q`. -/
theorem exists_mul_toPowerSeries_shift {f : ℤ → R} (q : Polynomial R) {d₁ : ℤ} {h : Polynomial R}
    (hh : (mk fun n : ℕ ↦ f (d₁ + n)) * q.toPowerSeries = h.toPowerSeries) (d₀ : ℤ) :
    ∃ h' : Polynomial R, (mk fun n : ℕ ↦ f (d₀ + n)) * q.toPowerSeries = h'.toPowerSeries := by
  have hshift (a b : ℤ) (hab : a ≤ b) :
      (mk fun i : ℕ ↦ coeff (i + (b - a).toNat) (mk fun n : ℕ ↦ f (a + n))) =
        mk fun n : ℕ ↦ f (b + n) := by
    ext i
    simp only [coeff_mk]
    congr 1
    omega
  have hsub (p₁ p₂ : Polynomial R) :
      (p₁ - p₂).toPowerSeries = p₁.toPowerSeries - p₂.toPowerSeries :=
    map_sub Polynomial.coeToPowerSeries.ringHom p₁ p₂
  rcases le_total d₀ d₁ with hle | hle
  · let k : ℕ := (d₁ - d₀).toNat
    let φ := mk fun n : ℕ ↦ f (d₀ + n)
    refine ⟨trunc k φ * q + Polynomial.X ^ k * h, ?_⟩
    have hsplit : φ = (trunc k φ).toPowerSeries + X ^ k * (mk fun n : ℕ ↦ f (d₁ + n)) := by
      conv_lhs => rw [eq_X_pow_mul_shift_add_trunc k φ, add_comm, hshift d₀ d₁ hle]
    dsimp only [φ] at hsplit
    conv_lhs => rw [hsplit, add_mul, mul_assoc, hh]
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X]
  · let k : ℕ := (d₀ - d₁).toNat
    let φ := mk fun n : ℕ ↦ f (d₁ + n)
    let r : Polynomial R := h - trunc k φ * q
    let S : R⟦X⟧ := (mk fun n : ℕ ↦ f (d₀ + n)) * q.toPowerSeries
    have hXS : X ^ k * S = r.toPowerSeries := by
      have hsplit : φ = (trunc k φ).toPowerSeries + X ^ k * (mk fun n : ℕ ↦ f (d₀ + n)) := by
        conv_lhs => rw [eq_X_pow_mul_shift_add_trunc k φ, add_comm, hshift d₁ d₀ hle]
      have h1 : (trunc k φ).toPowerSeries * q.toPowerSeries + X ^ k * S = h.toPowerSeries := by
        calc
          (trunc k φ).toPowerSeries * q.toPowerSeries + X ^ k * S
              = ((trunc k φ).toPowerSeries + X ^ k * (mk fun n : ℕ ↦ f (d₀ + n))) *
                  q.toPowerSeries := by simp [S, add_mul, mul_assoc]
          _ = φ * q.toPowerSeries := by rw [← hsplit]
          _ = h.toPowerSeries := hh
      simpa [r, hsub] using eq_sub_of_add_eq' h1
    refine ⟨trunc (r.natDegree + 1) S, (coe_trunc_eq_self_of_coeff_eq_zero fun n hn ↦ ?_).symm⟩
    have hcoeff : coeff n S = r.coeff (n + k) := by
      have h1 := congrArg (coeff (n + k)) hXS
      rwa [coeff_X_pow_mul, Polynomial.coeff_coe] at h1
    rw [hcoeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- A power series is congruent to its truncation below degree `n` modulo `X ^ n`. -/
theorem X_pow_dvd_sub_trunc (n : ℕ) (φ : R⟦X⟧) : X ^ n ∣ φ - (trunc n φ : R⟦X⟧) :=
  ⟨_, sub_eq_iff_eq_add.2 (eq_X_pow_mul_shift_add_trunc n φ)⟩

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The `m`-truncation of a finite product depends only on the `m`-truncations of the factors. -/
theorem trunc_prod_eq_of_trunc_eq {ι : Type*} (s : Finset ι) {m : ℕ} {f g : ι → R⟦X⟧}
    (h : ∀ i ∈ s, trunc m (f i) = trunc m (g i)) :
    trunc m (∏ i ∈ s, f i) = trunc m (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact trunc_mul_eq_of_trunc_eq (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The value of the truncation below degree `n` at an element `x` of an `R`-algebra is the
partial sum `∑_{i < n} cᵢ • xⁱ` of the series. -/
theorem aeval_trunc {A : Type*} [Semiring A] [Algebra R A] (n : ℕ) (f : R⟦X⟧) (x : A) :
    Polynomial.aeval x (trunc n f) = ∑ i ∈ Finset.range n, coeff i f • x ^ i := by
  simp [Polynomial.aeval_def, eval₂_trunc_eq_sum_range, Algebra.smul_def]

/-- Evaluation at an element `x` of a possibly noncommutative `R`-algebra with `x ^ n = 0` sees a
power series only through its coefficients below `n`: any polynomial with the same coefficients
below `n` has the same value as the truncation. -/
theorem aeval_trunc_eq_aeval_of_pow_eq_zero {A : Type*} [Semiring A] [Algebra R A] {x : A}
    {n : ℕ} (hx : x ^ n = 0) {f : R⟦X⟧} {p : Polynomial R}
    (h : ∀ d < n, coeff d f = p.coeff d) :
    Polynomial.aeval x (trunc n f) = Polynomial.aeval x p := by
  have key (P : Polynomial R) :
      Polynomial.aeval x P = ∑ i ∈ Finset.range n, P.coeff i • x ^ i := by
    rw [Polynomial.aeval_eq_sum_range' (n := max n (P.natDegree + 1))
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))]
    refine (Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_).symm
    rw [Finset.mem_range, not_lt] at hi
    rw [pow_eq_zero_of_le hi hx, smul_zero]
  rw [key, key]
  exact Finset.sum_congr rfl fun d hd => by
    rw [Finset.mem_range] at hd
    simp [coeff_trunc, hd, h d hd]

/-- Truncation commutes with the Euler operator `θ = X d/dX`. -/
theorem X_mul_derivative_trunc (n : ℕ) (φ : R⟦X⟧) :
    Polynomial.X * Polynomial.derivative (trunc n φ) = trunc n (X * d⁄dX φ) := by
  ext (_ | m)
  · simp [coeff_trunc]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, coeff_trunc, coeff_trunc,
      coeff_succ_X_mul, coeff_derivative]
    split_ifs <;> simp

/-- For `n ≠ 0`, perturbing `x` by `X ^ n * u` changes the coefficient of degree `n` of `x ^ m * h`
by `m x(0) ^ (m - 1) u(0) h(0)`. -/
theorem coeff_add_X_pow_mul_pow_mul (x u h : R⟦X⟧) {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    coeff n ((x + X ^ n * u) ^ m * h) = coeff n (x ^ m * h) +
      m * constantCoeff x ^ (m - 1) * constantCoeff u * constantCoeff h := by
  obtain ⟨k, hk⟩ := add_pow_expansion x (X ^ n * u) m
  -- The remainder `k * (X ^ n * u) ^ 2` is divisible by `X ^ (2 * n)`.
  have hexp : (x + X ^ n * u) ^ m * h = x ^ m * h +
      X ^ n * ((m : R⟦X⟧) * x ^ (m - 1) * u * h) + X ^ (2 * n) * (k * u ^ 2 * h) := by
    rw [hk]
    ring
  simp [hexp, coeff_X_pow_mul', show ¬2 * n ≤ n by omega]

/-- For `n ≠ 0`, the coefficient of degree `n` of `f ^ m` is that of `t ^ m`, where `t` is the
truncation of `f` below `n`, plus `m f(0) ^ (m - 1)` times the coefficient of degree `n` of `f`. -/
theorem coeff_pow_eq_coeff_trunc_pow_add (f : R⟦X⟧) {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    coeff n (f ^ m) = coeff n (((trunc n f : Polynomial R) : R⟦X⟧) ^ m) +
      m * constantCoeff f ^ (m - 1) * coeff n f := by
  have ht₀ : constantCoeff ((trunc n f : Polynomial R) : R⟦X⟧) = constantCoeff f := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_coe_trunc_of_lt (Nat.pos_of_ne_zero hn)]
  have h := coeff_add_X_pow_mul_pow_mul ((trunc n f : Polynomial R) : R⟦X⟧)
    (mk fun i ↦ coeff (i + n) f) 1 hn m
  rw [add_comm (_ : R⟦X⟧) (X ^ n * _), ← eq_X_pow_mul_shift_add_trunc] at h
  simpa [ht₀] using h

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The `m`-truncation of `(u ^ k) * d⁄dX u` for a unit `u : R⟦X⟧ˣ` depends only on
`trunc (m + 1) u`. -/
theorem trunc_val_zpow_mul_derivative_eq_of_trunc_eq {m : ℕ} {u v : R⟦X⟧ˣ}
    (h : trunc (m + 1) (u : R⟦X⟧) = trunc (m + 1) (v : R⟦X⟧)) (k : ℤ) :
    trunc m ((↑(u ^ k) : R⟦X⟧) * d⁄dX (u : R⟦X⟧)) =
      trunc m ((↑(v ^ k) : R⟦X⟧) * d⁄dX (v : R⟦X⟧)) :=
  trunc_mul_eq_of_trunc_eq
    (trunc_val_zpow_eq_of_trunc_eq (trunc_eq_of_trunc_eq_of_le h (Nat.le_succ m)) k)
    (by rw [trunc_derivative, trunc_derivative, h])

/-- Modulo `X ^ n`, a power series is the sum of its first `n` monomials. -/
theorem mk_span_X_pow_eq_sum (n : ℕ) (p : R⟦X⟧) :
    Ideal.Quotient.mk (Ideal.span {(X ^ n : R⟦X⟧)}) p =
      ∑ k : Fin n, coeff k p • Ideal.Quotient.mk _ (X ^ (k : ℕ)) := by
  simp only [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, ← map_sum]
  simp only [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro m hm
  simp [Fin.sum_univ_eq_sum_range (fun k ↦ coeff k p • (X ^ k : R⟦X⟧)), coeff_X_pow, hm]

/-- Low coefficients of `Q.eval (trunc N f)` agree with those of `Polynomial.aeval f Q` for
`i < N`. -/
theorem coeff_eval_trunc (Q : Polynomial (Polynomial R)) (f : R⟦X⟧) {N i : ℕ} (hi : i < N) :
    (Q.eval (trunc N f)).coeff i = coeff i (Polynomial.aeval f Q) := by
  have hdvd : X ^ N ∣ Polynomial.aeval f Q - ((Q.eval (trunc N f) : Polynomial R) : R⟦X⟧) := by
    refine (X_pow_dvd_sub_trunc N f).trans ?_
    have hsub := Polynomial.sub_dvd_eval_sub f (trunc N f : R⟦X⟧)
      (Q.map (algebraMap (Polynomial R) R⟦X⟧))
    have hQb : ((Q.eval (trunc N f) : Polynomial R) : R⟦X⟧) =
        Polynomial.aeval (trunc N f : R⟦X⟧) Q := by
      have heval :=
        (Polynomial.eval₂_hom (algebraMap (Polynomial R) R⟦X⟧) (trunc N f) (p := Q)).symm
      simpa [PowerSeries.algebraMap_apply', Polynomial.aeval_def] using heval
    simpa only [Polynomial.eval_map, ← Polynomial.aeval_def, ← hQb] using hsub
  have h0 := X_pow_dvd_iff.mp hdvd i hi
  rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at h0
  exact h0.symm

end CommRing

section Field

variable {k : Type*} [Field k]

/-- Over a field, the `m`-truncation of `φ⁻¹` depends only on `trunc m φ`. -/
theorem trunc_inv_eq_of_trunc_eq {m : ℕ} {φ ψ : k⟦X⟧} (h : trunc m φ = trunc m ψ) :
    trunc m φ⁻¹ = trunc m ψ⁻¹ := by
  rcases m with _ | m
  · simp
  · have h0 : constantCoeff φ = constantCoeff ψ := by
      simpa using coeff_eq_of_trunc_eq h (Nat.zero_lt_succ m)
    rw [inv_eq_inv_aux, inv_eq_inv_aux, h0]
    exact trunc_inv_aux_eq_of_trunc_eq _ h

end Field

section Expansion

variable {k A S K : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring S] [CommSemiring K]
  [Algebra k A] [Algebra A S] [Algebra k K]

/-- **Truncation of a combination of finite expansions.** Let `Φ : S →+* K⟦X⟧` send the constants
`c : k` to `C c` and an element `x` to `X`. If `b j` has the `m`-truncation of the constant `β j`,
then the combination `∑ j, (∑ i, cⱼᵢ xⁱ) b j` with `cⱼᵢ : k` has the `m`-truncation of the finite
expansion `∑ i, (∑ j, cⱼᵢ βⱼ) Xⁱ`. -/
theorem trunc_map_sum_mul_eq (Φ : S →+* K⟦X⟧) {x : A}
    (hΦk : ∀ c : k, Φ (algebraMap A S (algebraMap k A c)) = C (algebraMap k K c))
    (hΦx : Φ (algebraMap A S x) = X) {m n : ℕ} {b : Fin n → S} {β : Fin n → K}
    (hb : ∀ j, trunc m (Φ (b j)) = trunc m (C (β j))) (c : Fin n → Fin m → k) :
    trunc m (Φ (∑ j, algebraMap A S (∑ i : Fin m, algebraMap k A (c j i) * x ^ (i : ℕ)) * b j)) =
      trunc m (∑ i : Fin m, C (∑ j, c j i • β j) * X ^ (i : ℕ)) := by
  have hj (j) : trunc m (Φ (algebraMap A S (∑ i : Fin m, algebraMap k A (c j i) * x ^ (i : ℕ)) *
      b j)) = trunc m ((∑ i : Fin m, C (algebraMap k K (c j i)) * X ^ (i : ℕ)) * C (β j)) := by
    rw [map_mul, ← trunc_mul_trunc, hb j, trunc_mul_trunc]
    simp only [map_sum, map_mul, map_pow, hΦk, hΦx]
  rw [map_sum, map_sum, Finset.sum_congr rfl fun j _ ↦ hj j, ← map_sum]
  congr 1
  ext n
  rw [coeff_sum_C_mul_X_pow, map_sum]
  simp_rw [coeff_mul_C, coeff_sum_C_mul_X_pow]
  split_ifs with hn
  · simp [Algebra.smul_def]
  · simp

end Expansion

end PowerSeries

namespace Polynomial

/-- Every polynomial agrees up to index `m` with one of degree at most `m`. -/
theorem exists_natDegree_le_forall_coeff_eq {R : Type*} [Semiring R] (B : R[X]) (m : ℕ) :
    ∃ B' : R[X], B'.natDegree ≤ m ∧ ∀ i ≤ m, B.coeff i = B'.coeff i :=
  ⟨PowerSeries.trunc (m + 1) (B : PowerSeries R),
    Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ _), fun i hi ↦ by
      simp [PowerSeries.coeff_trunc, Nat.lt_succ_of_le hi]⟩

end Polynomial
