/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Series
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Root values and Taylor coefficients of factorial series

At a root `ζ` of `Φ_n`, the value and every Taylor coefficient of a factorial series `∑ b_m P_m`
(`TauCeti.CycloCompletion.factorialSeries`) are finite computations. Whenever `Φ_n ^ k` divides
`P_N`, the series agrees modulo `Φ_n ^ k` with its truncation `∑_{m < N} b_m P_m`. This holds once
`n k ≤ N`, and in positive characteristic it can hold for smaller `N`: over `𝔽_2`, `Φ_2 = q + 1`
divides `P_1 = 1 - q`. So:

* the value at `ζ` is `∑_{m < N} b_m(ζ) P_m(ζ)` whenever `Φ_n ∣ P_N`, for instance for every
  `N ≥ n`, and in particular it is the finite sum `∑_{m < n} b_m(ζ) P_m(ζ)`;
* the `k`th Taylor coefficient at `ζ` is that of the truncation at any `N` with
  `Φ_n ^ (k + 1) ∣ P_N`, for instance at any `N ≥ n (k + 1)`: the terms with `m < n (k + 1)`
  suffice to compute it, and extending the truncation does not change it.

The coefficients `b_m` are arbitrary polynomials: they need not be normalized digits. Kontsevich's
element `F = ∑ P_n` takes the values `F(1) = 1` and `F(-1) = 3` in every ring.

## Main results

* `TauCeti.CycloCompletion.evalRoot_factorialSeries`: the value of a factorial series at a root of
  `Φ_n` is the finite sum of its first `n` terms; `evalRoot_factorialSeries_of_dvd` allows any
  truncation `N` with `Φ_n ∣ P_N`, and `evalRoot_factorialSeries_of_le` any `N ≥ n`.
* `TauCeti.CycloCompletion.coeff_taylorAt_factorialSeries`,
  `TauCeti.CycloCompletion.trunc_taylorAt_factorialSeries`: its Taylor coefficients and Taylor
  truncations at a root of `Φ_n` are those of finite truncations, at the cutoffs `n (k + 1)` and
  `n k`; the `_of_dvd` forms allow any truncation `N` with `Φ_n ^ (k + 1) ∣ P_N`, respectively
  `Φ_n ^ k ∣ P_N`, and the `_of_le` forms any longer truncation.
* `TauCeti.CycloCompletion.evalRoot_one_kontsevich`,
  `TauCeti.CycloCompletion.evalRoot_neg_one_kontsevich`: `F(1) = 1` and `F(-1) = 3`.
* `TauCeti.CycloCompletion.evalRoot_factorialSeries_eq_aeval`: if `Φ_n ∣ P_N` and
  `∑_{m < N} b_m P_m = r + c Φ_n`, the value at a root of `Φ_n` is `r(ζ)`; and
  `TauCeti.CycloCompletion.evalRoot_kontsevich_of_cyclotomic_three`,
  `evalRoot_kontsevich_of_cyclotomic_four`, `evalRoot_kontsevich_of_cyclotomic_five`,
  `evalRoot_kontsevich_of_cyclotomic_six`: the values of `F` at the roots of `Φ_3`, `Φ_4`, `Φ_5`
  and `Φ_6`.
* `TauCeti.CycloCompletion.coeff_taylorAt_factorialSeries_eq_coeff_taylor_of_le`: the Taylor
  coefficient at a root of `Φ_n` is that of the Taylor shift of the truncation for `N ≥ n (k + 1)`;
  and `TauCeti.CycloCompletion.coeff_two_taylorAt_one_kontsevich`,
  `coeff_three_taylorAt_one_kontsevich`, `coeff_four_taylorAt_one_kontsevich`: the coefficients
  `2`, `-5` and `15` of `X ^ 2`, `X ^ 3` and `X ^ 4` in the Taylor expansion of `F` at `1`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1.
* D. Zagier, *Vassiliev invariants and a strange identity related to the Dedekind eta-function*,
  Topology **40** (2001), 945–960, §2, (24) (the expansion of `F` at `1`) and §5 (the values of `F`
  at roots of unity).
* The On-Line Encyclopedia of Integer Sequences, A022493 (the Fishburn numbers).
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*}

/-- **Values of factorial series at roots.** At a root `ζ` of `Φ_n`, the factorial series
`∑ b_m P_m` takes the value `∑_{m < N} b_m(ζ) P_m(ζ)` whenever `Φ_n` divides `P_N`. -/
theorem evalRoot_factorialSeries_of_dvd [Semiring B] [Algebra R B] (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {N : ℕ}
    (hN : cyclotomic n R ∣ factorialPoly R N) :
    evalRoot (S := {m | 0 < m}) hn ζ hζ (factorialSeries b) =
      ∑ m ∈ range N, aeval ζ (b m) * aeval ζ (factorialPoly R m) := by
  rw [evalRoot_eq_aeval_of_proj_eq_mk hn ζ hζ (dvd_factorialIndex_iff.2 hN)
    (proj_factorialIndex_factorialSeries b N)]
  simp only [map_sum, map_mul]

/-- At a root `ζ` of `Φ_n`, the factorial series `∑ b_m P_m` takes the value
`∑_{m < N} b_m(ζ) P_m(ζ)` for every `N ≥ n`. -/
theorem evalRoot_factorialSeries_of_le [Semiring B] [Algebra R B] (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {N : ℕ} (hN : n ≤ N) :
    evalRoot (S := {m | 0 < m}) hn ζ hζ (factorialSeries b) =
      ∑ m ∈ range N, aeval ζ (b m) * aeval ζ (factorialPoly R m) :=
  evalRoot_factorialSeries_of_dvd hn ζ hζ b
    (pow_one (cyclotomic n R) ▸ cyclotomic_pow_dvd_factorialPoly (n.mul_one.trans_le hN))

/-- At a root `ζ` of `Φ_n`, the factorial series `∑ b_m P_m` takes the value
`∑_{m < n} b_m(ζ) P_m(ζ)`. -/
@[simp]
theorem evalRoot_factorialSeries [Semiring B] [Algebra R B] (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) :
    evalRoot (S := {m | 0 < m}) hn ζ hζ (factorialSeries b) =
      ∑ m ∈ range n, aeval ζ (b m) * aeval ζ (factorialPoly R m) :=
  evalRoot_factorialSeries_of_le hn ζ hζ b le_rfl

/-- **Values of factorial series from a polynomial identity.** At a root `ζ` of `Φ_n`, if
`Φ_n ∣ P_N` and the truncation `∑_{m < N} b_m P_m` is `r` plus a multiple of `Φ_n`, then the
factorial series `∑ b_m P_m` takes the value `r(ζ)`. -/
theorem evalRoot_factorialSeries_eq_aeval [Semiring B] [Algebra R B] (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {N : ℕ}
    (hN : cyclotomic n R ∣ factorialPoly R N) {r c : R[X]}
    (h : ∑ m ∈ range N, b m * factorialPoly R m = r + c * cyclotomic n R) :
    evalRoot (S := {m | 0 < m}) hn ζ hζ (factorialSeries b) = aeval ζ r := by
  rw [evalRoot_factorialSeries_of_dvd hn ζ hζ b hN]
  simp only [← map_mul, ← map_sum]
  rw [h]
  simp only [map_add, map_mul, hζ, mul_zero, add_zero]

/-- **Kontsevich's element at `1`.** `F(1) = 1` at the root `1` of `Φ_1`, in every ring: the sum
has the single term `P_0 = 1`. -/
theorem evalRoot_one_kontsevich [Semiring B] [Algebra R B] :
    evalRoot (S := {m | 0 < m}) (n := 1) (by simp) (1 : B) (by
      rw [← map_one (algebraMap R B), aeval_algebraMap_apply_eq_algebraMap_eval]
      simp) (kontsevich R) = 1 := by
  rw [kontsevich_def, evalRoot_factorialSeries]
  simp

/-- **Kontsevich's element at `-1`.** `F(-1) = 3` at the root `-1` of `Φ_2`, in every ring:
`P_0 + P_1 = 1 + (1 - q)` at `q = -1`. -/
theorem evalRoot_neg_one_kontsevich [Ring B] [Algebra R B] :
    evalRoot (S := {m | 0 < m}) (n := 2) (by simp) (-1 : B) (by simp) (kontsevich R) = 3 := by
  rw [kontsevich_def, evalRoot_factorialSeries]
  norm_num [sum_range_succ]

/-- **Kontsevich's element at the roots of `Φ_3`.** `F(ζ) = 5 - ζ` at every root `ζ` of `Φ_3` in
any `R`-algebra: `P_0 + P_1 + P_2 = 5 - q + (q - 2) Φ_3`. -/
theorem evalRoot_kontsevich_of_cyclotomic_three [Ring B] [Algebra R B] (ζ : B)
    (hζ : aeval ζ (cyclotomic 3 R) = 0) :
    evalRoot (S := {m | 0 < m}) (n := 3) (by simp) ζ hζ (kontsevich R) = 5 - ζ := by
  have hd : cyclotomic 3 R ∣ factorialPoly R 3 := by
    simpa using cyclotomic_pow_dvd_factorialPoly (R := R) (d := 3) (k := 1) (N := 3) le_rfl
  have h : ∑ m ∈ range 3, 1 * factorialPoly R m = 5 - X + (X - 2) * cyclotomic 3 R := by
    simp only [one_mul, sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_three]
    ring
  rw [kontsevich_def, evalRoot_factorialSeries_eq_aeval (by simp) ζ hζ _ hd h]
  simp [map_ofNat]

/-- **Kontsevich's element at the roots of `Φ_4`.** `F(ζ) = 8 - 3ζ` at every root `ζ` of `Φ_4` in
any `R`-algebra: `P_0 + P_1 + P_2 + P_3 = 8 - 3q + (-q⁴ + q³ + 2q² - 4) Φ_4`. -/
theorem evalRoot_kontsevich_of_cyclotomic_four [Ring B] [Algebra R B] (ζ : B)
    (hζ : aeval ζ (cyclotomic 4 R) = 0) :
    evalRoot (S := {m | 0 < m}) (n := 4) (by simp) ζ hζ (kontsevich R) = 8 - 3 * ζ := by
  have hd : cyclotomic 4 R ∣ factorialPoly R 4 := by
    simpa using cyclotomic_pow_dvd_factorialPoly (R := R) (d := 4) (k := 1) (N := 4) le_rfl
  have h4 : cyclotomic 4 R = X ^ 2 + 1 := by
    simpa [cyclotomic_two] using
      (cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_refl 2) R).symm
  have h : ∑ m ∈ range 4, 1 * factorialPoly R m = 8 - 3 * X +
      (-X ^ 4 + X ^ 3 + 2 * X ^ 2 - 4) * cyclotomic 4 R := by
    simp only [one_mul, sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, h4]
    ring
  rw [kontsevich_def, evalRoot_factorialSeries_eq_aeval (by simp) ζ hζ _ hd h]
  simp [map_ofNat]

/-- **Kontsevich's element at the roots of `Φ_5`.** `F(ζ) = 9 - 5ζ - 3ζ²` at every root `ζ` of
`Φ_5` in any `R`-algebra: `P_0 + ⋯ + P_4 = 9 - 5q - 3q² + (q⁶ - 2q⁵ + q³ - q² + 5q - 4) Φ_5`. -/
theorem evalRoot_kontsevich_of_cyclotomic_five [Ring B] [Algebra R B] (ζ : B)
    (hζ : aeval ζ (cyclotomic 5 R) = 0) :
    evalRoot (S := {m | 0 < m}) (n := 5) (by simp) ζ hζ (kontsevich R) =
      9 - 5 * ζ - 3 * ζ ^ 2 := by
  have hd : cyclotomic 5 R ∣ factorialPoly R 5 := by
    simpa using cyclotomic_pow_dvd_factorialPoly (R := R) (d := 5) (k := 1) (N := 5) le_rfl
  have h : ∑ m ∈ range 5, 1 * factorialPoly R m = 9 - 5 * X - 3 * X ^ 2 +
      (X ^ 6 - 2 * X ^ 5 + X ^ 3 - X ^ 2 + 5 * X - 4) * cyclotomic 5 R := by
    simp only [one_mul, sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_five]
    ring
  rw [kontsevich_def, evalRoot_factorialSeries_eq_aeval (by simp) ζ hζ _ hd h]
  simp [map_ofNat]

/-- **Kontsevich's element at the roots of `Φ_6`.** `F(ζ) = 17 - 13ζ` at every root `ζ` of `Φ_6` in
any `R`-algebra: `P_0 + ⋯ + P_5` is `17 - 13q` modulo `Φ_6 = q² - q + 1`. -/
theorem evalRoot_kontsevich_of_cyclotomic_six [Ring B] [Algebra R B] (ζ : B)
    (hζ : aeval ζ (cyclotomic 6 R) = 0) :
    evalRoot (S := {m | 0 < m}) (n := 6) (by simp) ζ hζ (kontsevich R) = 17 - 13 * ζ := by
  have hd : cyclotomic 6 R ∣ factorialPoly R 6 := by
    simpa using cyclotomic_pow_dvd_factorialPoly (R := R) (d := 6) (k := 1) (N := 6) le_rfl
  have h : ∑ m ∈ range 6, 1 * factorialPoly R m = 17 - 13 * X +
      (-X ^ 13 + 2 * X ^ 11 + 2 * X ^ 10 - 2 * X ^ 8 - 4 * X ^ 7 - 4 * X ^ 6 + X ^ 5 +
        5 * X ^ 4 + 8 * X ^ 3 + 4 * X ^ 2 - 3 * X - 11) * cyclotomic 6 R := by
    simp only [one_mul, sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_six]
    ring
  rw [kontsevich_def, evalRoot_factorialSeries_eq_aeval (by simp) ζ hζ _ hd h]
  simp [map_ofNat]

section Taylor

variable [CommRing B] [Algebra R B]

/-- **Taylor coefficients of factorial series.** At a root `ζ` of `Φ_n`, the `k`th Taylor
coefficient of the factorial series `∑ b_m P_m` is that of its truncation `∑_{m < N} b_m P_m`
whenever `Φ_n ^ (k + 1)` divides `P_N`. -/
theorem coeff_taylorAt_factorialSeries_of_dvd (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {k N : ℕ}
    (hN : cyclotomic n R ^ (k + 1) ∣ factorialPoly R N) :
    PowerSeries.coeff k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      aeval ζ (hasseDeriv k (∑ m ∈ range N, b m * factorialPoly R m)) :=
  coeff_taylorAt_of_proj_eq_mk hn ζ hζ (dvd_factorialIndex_iff.2 hN)
    (proj_factorialIndex_factorialSeries b N)

/-- At a root `ζ` of `Φ_n`, the `k`th Taylor coefficient of the factorial series `∑ b_m P_m` is
that of its truncation `∑_{m < N} b_m P_m` for every `N ≥ n (k + 1)`. -/
theorem coeff_taylorAt_factorialSeries_of_le (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {k N : ℕ} (hN : n * (k + 1) ≤ N) :
    PowerSeries.coeff k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      aeval ζ (hasseDeriv k (∑ m ∈ range N, b m * factorialPoly R m)) :=
  coeff_taylorAt_factorialSeries_of_dvd hn ζ hζ b (cyclotomic_pow_dvd_factorialPoly hN)

/-- At a root `ζ` of `Φ_n`, the `k`th Taylor coefficient of the factorial series `∑ b_m P_m` is
that of its truncation `∑_{m < n (k + 1)} b_m P_m`. -/
@[simp]
theorem coeff_taylorAt_factorialSeries (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) (k : ℕ) :
    PowerSeries.coeff k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      aeval ζ (hasseDeriv k (∑ m ∈ range (n * (k + 1)), b m * factorialPoly R m)) :=
  coeff_taylorAt_factorialSeries_of_le hn ζ hζ b le_rfl

/-- At a root `ζ` of `Φ_n`, the Taylor expansion of the factorial series `∑ b_m P_m` below degree
`k` is that of its truncation `∑_{m < N} b_m P_m` whenever `Φ_n ^ k` divides `P_N`. -/
theorem trunc_taylorAt_factorialSeries_of_dvd (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {k N : ℕ}
    (hN : cyclotomic n R ^ k ∣ factorialPoly R N) :
    PowerSeries.trunc k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      PowerSeries.trunc k
        (taylor ζ ((∑ m ∈ range N, b m * factorialPoly R m).map (algebraMap R B)) : B⟦X⟧) :=
  trunc_taylorAt_of_proj_eq_mk hn ζ hζ (dvd_factorialIndex_iff.2 hN)
    (proj_factorialIndex_factorialSeries b N)

/-- At a root `ζ` of `Φ_n`, the Taylor expansion of the factorial series `∑ b_m P_m` below degree
`k` is that of its truncation `∑_{m < N} b_m P_m` for every `N ≥ n k`. -/
theorem trunc_taylorAt_factorialSeries_of_le (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {k N : ℕ} (hN : n * k ≤ N) :
    PowerSeries.trunc k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      PowerSeries.trunc k
        (taylor ζ ((∑ m ∈ range N, b m * factorialPoly R m).map (algebraMap R B)) : B⟦X⟧) :=
  trunc_taylorAt_factorialSeries_of_dvd hn ζ hζ b (cyclotomic_pow_dvd_factorialPoly hN)

/-- At a root `ζ` of `Φ_n`, the Taylor expansion of the factorial series `∑ b_m P_m` below degree
`k` is that of its truncation `∑_{m < n k} b_m P_m`. -/
@[simp]
theorem trunc_taylorAt_factorialSeries (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) (k : ℕ) :
    PowerSeries.trunc k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      PowerSeries.trunc k
        (taylor ζ ((∑ m ∈ range (n * k), b m * factorialPoly R m).map (algebraMap R B)) : B⟦X⟧) :=
  trunc_taylorAt_factorialSeries_of_le hn ζ hζ b le_rfl

/-- At a root `ζ` of `Φ_n`, the `k`th Taylor coefficient of the factorial series `∑ b_m P_m` is the
`k`th coefficient of the Taylor shift at `ζ` of the truncation `∑_{m < N} b_m P_m`, whenever
`Φ_n ^ (k + 1)` divides `P_N`. -/
theorem coeff_taylorAt_factorialSeries_eq_coeff_taylor_of_dvd (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {k N : ℕ}
    (hN : cyclotomic n R ^ (k + 1) ∣ factorialPoly R N) :
    PowerSeries.coeff k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      (taylor ζ ((∑ m ∈ range N, b m * factorialPoly R m).map (algebraMap R B))).coeff k := by
  rw [coeff_taylorAt_factorialSeries_of_dvd hn ζ hζ b hN, coeff_taylor_map_algebraMap]

/-- At a root `ζ` of `Φ_n`, the `k`th Taylor coefficient of the factorial series `∑ b_m P_m` is the
`k`th coefficient of the Taylor shift at `ζ` of the truncation `∑_{m < N} b_m P_m`, for every
`N ≥ n (k + 1)`. -/
theorem coeff_taylorAt_factorialSeries_eq_coeff_taylor_of_le (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {k N : ℕ} (hN : n * (k + 1) ≤ N) :
    PowerSeries.coeff k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      (taylor ζ ((∑ m ∈ range N, b m * factorialPoly R m).map (algebraMap R B))).coeff k :=
  coeff_taylorAt_factorialSeries_eq_coeff_taylor_of_dvd hn ζ hζ b
    (cyclotomic_pow_dvd_factorialPoly hN)

/-- The shift at `1` of the image in `B[X]` of the truncation `P_0 + ⋯ + P_4` of Kontsevich's
element. -/
private theorem taylor_one_sum_range_five :
    taylor (1 : B) ((∑ m ∈ range 5, (1 : R[X]) * factorialPoly R m).map (algebraMap R B)) =
      1 - X + 2 * X ^ 2 - 5 * X ^ 3 + 15 * X ^ 4 +
        X ^ 5 * (X ^ 5 + 9 * X ^ 4 + 35 * X ^ 3 + 76 * X ^ 2 + 97 * X + 67) := by
  rw [Polynomial.map_sum]
  simp only [one_mul, map_factorialPoly, sum_range_succ, sum_range_zero, factorialPoly_succ,
    factorialPoly_zero, zero_add, map_add, map_sub, taylor_mul, taylor_one, taylor_X_pow, C_1]
  ring

/-- **Taylor coefficients of Kontsevich's element at `1`.** The coefficient of `X ^ 2` is `2`, in
every commutative `R`-algebra: the Taylor expansion at `1` begins
`1 - X + 2 X ^ 2 - 5 X ^ 3 + 15 X ^ 4`, whose coefficients in degrees `2` through `4` are the
signed Fishburn numbers. The terms `P_m` with `m ≤ 4` give the coefficients up to degree `4`, as
`P_0 + ⋯ + P_4` is the displayed polynomial plus `X ^ 5` times a polynomial at `q = X + 1`. -/
theorem coeff_two_taylorAt_one_kontsevich :
    PowerSeries.coeff 2
      (taylorAt (S := {m | 0 < m}) (n := 1) (by simp) (1 : B) (by simp) (kontsevich R)) = 2 := by
  rw [kontsevich_def, coeff_taylorAt_factorialSeries_eq_coeff_taylor_of_le (N := 5) (by simp) 1
    (by simp) _ (by norm_num)]
  simp only [taylor_one_sum_range_five]
  simp [coeff_X, coeff_one, coeff_X_pow, coeff_X_pow_mul']

/-- The coefficient of `X ^ 3` in the Taylor expansion of Kontsevich's element at `1` is `-5`;
see `TauCeti.CycloCompletion.coeff_two_taylorAt_one_kontsevich`. -/
theorem coeff_three_taylorAt_one_kontsevich :
    PowerSeries.coeff 3
      (taylorAt (S := {m | 0 < m}) (n := 1) (by simp) (1 : B) (by simp) (kontsevich R)) = -5 := by
  rw [kontsevich_def, coeff_taylorAt_factorialSeries_eq_coeff_taylor_of_le (N := 5) (by simp) 1
    (by simp) _ (by norm_num)]
  simp only [taylor_one_sum_range_five]
  simp [coeff_X, coeff_one, coeff_X_pow, coeff_X_pow_mul']

/-- The coefficient of `X ^ 4` in the Taylor expansion of Kontsevich's element at `1` is `15`;
see `TauCeti.CycloCompletion.coeff_two_taylorAt_one_kontsevich`. -/
theorem coeff_four_taylorAt_one_kontsevich :
    PowerSeries.coeff 4
      (taylorAt (S := {m | 0 < m}) (n := 1) (by simp) (1 : B) (by simp) (kontsevich R)) = 15 := by
  rw [kontsevich_def, coeff_taylorAt_factorialSeries_eq_coeff_taylor_of_le (N := 5) (by simp) 1
    (by simp) _ (by norm_num)]
  simp only [taylor_one_sum_range_five]
  simp [coeff_X, coeff_one, coeff_X_pow, coeff_X_pow_mul']

end Taylor

end CycloCompletion

end TauCeti
