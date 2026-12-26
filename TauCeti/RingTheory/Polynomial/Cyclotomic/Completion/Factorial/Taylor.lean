/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Series
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial.Computable
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.List.GetD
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

The coefficients `b_m` are arbitrary polynomials: they need not be normalized digits. When they and
`ζ` come from a ring `A` whose operations reduce in the kernel, such as `ℤ` or `ℤ[ω]`, the Taylor
coefficients are computed there by the list recursion `TauCeti.factorialTaylorList`.

Kontsevich's element `F = ∑ P_n` takes the values `F(1) = 1` and `F(-1) = 3` in every ring. Its
Taylor expansions at `1`, at `-1` and at the roots of `Φ_3` are computed below the degrees `10`, `7`
and `3`.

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
* `TauCeti.CycloCompletion.trunc_taylorAt_factorialSeries_eq_map_ofCoeffList`: the Taylor
  truncation of a factorial series is the image of the polynomial whose coefficient list
  `TauCeti.factorialTaylorList` computes.
* `TauCeti.CycloCompletion.trunc_taylorAt_one_kontsevich`: the Taylor expansion of `F` at `1` has
  the coefficients `1, -1, 2, -5, 15, -53, 217, -1014, 5335, -31240` below degree `10`.
* `TauCeti.CycloCompletion.trunc_taylorAt_neg_one_kontsevich`: at `-1` it has the coefficients
  `3, 11, 72, 635, 7085, 95911, 1528541` below degree `7`.
* `TauCeti.CycloCompletion.trunc_taylorAt_kontsevich_of_cyclotomic_three`: at a root `ζ` of `Φ_3`
  it begins `(5 - ζ) + (49 + 40 ζ) X + (128 + 693 ζ) X ^ 2`.
* `TauCeti.CycloCompletion.coeff_taylorAt_one_kontsevich`, `coeff_taylorAt_neg_one_kontsevich`,
  `coeff_taylorAt_kontsevich_of_cyclotomic_three`: the same expansions, coefficient by coefficient.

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
@[simp]
theorem evalRoot_kontsevich_of_cyclotomic_three [Ring B] [Algebra R B] (ζ : B)
    (hζ : aeval ζ (cyclotomic 3 R) = 0) :
    evalRoot (S := {m | 0 < m}) (n := 3) (by simp) ζ hζ (kontsevich R) = 5 - ζ := by
  have h : ∑ m ∈ range 3, 1 * factorialPoly R m = 5 - X + (X - 2) * cyclotomic 3 R := by
    simp only [one_mul, sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_three]
    ring
  rw [kontsevich_def,
    evalRoot_factorialSeries_eq_aeval (by simp) ζ hζ _ (cyclotomic_dvd_factorialPoly le_rfl) h]
  simp [map_ofNat]

/-- **Kontsevich's element at the roots of `Φ_4`.** `F(ζ) = 8 - 3ζ` at every root `ζ` of `Φ_4` in
any `R`-algebra: `P_0 + P_1 + P_2 + P_3 = 8 - 3q + (-q⁴ + q³ + 2q² - 4) Φ_4`. -/
@[simp]
theorem evalRoot_kontsevich_of_cyclotomic_four [Ring B] [Algebra R B] (ζ : B)
    (hζ : aeval ζ (cyclotomic 4 R) = 0) :
    evalRoot (S := {m | 0 < m}) (n := 4) (by simp) ζ hζ (kontsevich R) = 8 - 3 * ζ := by
  have h : ∑ m ∈ range 4, 1 * factorialPoly R m = 8 - 3 * X +
      (-X ^ 4 + X ^ 3 + 2 * X ^ 2 - 4) * cyclotomic 4 R := by
    simp only [one_mul, sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_four]
    ring
  rw [kontsevich_def,
    evalRoot_factorialSeries_eq_aeval (by simp) ζ hζ _ (cyclotomic_dvd_factorialPoly le_rfl) h]
  simp [map_ofNat]

/-- **Kontsevich's element at the roots of `Φ_5`.** `F(ζ) = 9 - 5ζ - 3ζ²` at every root `ζ` of
`Φ_5` in any `R`-algebra: `P_0 + ⋯ + P_4 = 9 - 5q - 3q² + (q⁶ - 2q⁵ + q³ - q² + 5q - 4) Φ_5`. -/
@[simp]
theorem evalRoot_kontsevich_of_cyclotomic_five [Ring B] [Algebra R B] (ζ : B)
    (hζ : aeval ζ (cyclotomic 5 R) = 0) :
    evalRoot (S := {m | 0 < m}) (n := 5) (by simp) ζ hζ (kontsevich R) =
      9 - 5 * ζ - 3 * ζ ^ 2 := by
  have h : ∑ m ∈ range 5, 1 * factorialPoly R m = 9 - 5 * X - 3 * X ^ 2 +
      (X ^ 6 - 2 * X ^ 5 + X ^ 3 - X ^ 2 + 5 * X - 4) * cyclotomic 5 R := by
    simp only [one_mul, sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_five]
    ring
  rw [kontsevich_def,
    evalRoot_factorialSeries_eq_aeval (by simp) ζ hζ _ (cyclotomic_dvd_factorialPoly le_rfl) h]
  simp [map_ofNat]

/-- **Kontsevich's element at the roots of `Φ_6`.** `F(ζ) = 17 - 13ζ` at every root `ζ` of `Φ_6` in
any `R`-algebra: `P_0 + ⋯ + P_5` is `17 - 13q` modulo `Φ_6 = q² - q + 1`. -/
@[simp]
theorem evalRoot_kontsevich_of_cyclotomic_six [Ring B] [Algebra R B] (ζ : B)
    (hζ : aeval ζ (cyclotomic 6 R) = 0) :
    evalRoot (S := {m | 0 < m}) (n := 6) (by simp) ζ hζ (kontsevich R) = 17 - 13 * ζ := by
  have h : ∑ m ∈ range 6, 1 * factorialPoly R m = 17 - 13 * X +
      (-X ^ 13 + 2 * X ^ 11 + 2 * X ^ 10 - 2 * X ^ 8 - 4 * X ^ 7 - 4 * X ^ 6 + X ^ 5 +
        5 * X ^ 4 + 8 * X ^ 3 + 4 * X ^ 2 - 3 * X - 11) * cyclotomic 6 R := by
    simp only [one_mul, sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_six]
    ring
  rw [kontsevich_def,
    evalRoot_factorialSeries_eq_aeval (by simp) ζ hζ _ (cyclotomic_dvd_factorialPoly le_rfl) h]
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

/-- **Taylor truncations of factorial series, computably.** Let `ζ = φ z` be a root of `Φ_n`, for a
ring homomorphism `φ : A →+* B`, and let `b_m`, `m < N`, have the same image in `B[X]` as the
polynomial over `A` with coefficient list `l m`. If `Φ_n ^ k` divides `P_N`, the Taylor expansion at
`ζ` of `∑ b_m P_m` below degree `k` is the image of the polynomial with coefficient list
`TauCeti.factorialTaylorList z k N l`, which can be computed in `A`. -/
theorem trunc_taylorAt_factorialSeries_eq_map_ofCoeffList {A : Type*} [CommRing A] (φ : A →+* B)
    {z : A} {ζ : B} (hz : φ z = ζ) (hn : 0 < n) (hζ : aeval ζ (cyclotomic n R) = 0)
    {b : ℕ → R[X]} {l : ℕ → List A} {k N : ℕ} (hN : cyclotomic n R ^ k ∣ factorialPoly R N)
    (hb : ∀ m < N, (b m).map (algebraMap R B) = (ofCoeffList (l m)).map φ) :
    PowerSeries.trunc k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      (ofCoeffList (factorialTaylorList z k N l)).map φ := by
  subst hz
  have hsum : (∑ m ∈ range N, b m * factorialPoly R m).map (algebraMap R B) =
      (∑ m ∈ range N, ofCoeffList (l m) * factorialPoly A m).map φ := by
    simp only [Polynomial.map_sum, Polynomial.map_mul, map_factorialPoly]
    exact sum_congr rfl fun m hm ↦ by rw [hb m (mem_range.1 hm)]
  rw [trunc_taylorAt_factorialSeries_of_dvd hn _ hζ b hN, hsum, ← map_taylor]
  ext i
  rw [PowerSeries.coeff_trunc, Polynomial.coeff_coe, coeff_map, coeff_map, coeff_ofCoeffList,
    factorialTaylorList_eq_map_coeff]
  split_ifs with hi
  · simp [hi]
  · rw [List.getD_eq_default _ _ (by simpa using hi), map_zero]

/-- The Taylor expansion of Kontsevich's element below degree `k` at a root `ζ = φ z` of `Φ_n`, from
the coefficient list `L` computed over `A`. -/
private theorem trunc_taylorAt_kontsevich {A : Type*} [CommRing A] (φ : A →+* B) {z : A} {ζ : B}
    (hz : φ z = ζ) (hn : 0 < n) (hζ : aeval ζ (cyclotomic n R) = 0) {k : ℕ} {L : List A}
    (hL : factorialTaylorList z k (n * k) (fun _ ↦ [1]) = L) :
    PowerSeries.trunc k (taylorAt (S := {m | 0 < m}) hn ζ hζ (kontsevich R)) =
      (ofCoeffList L).map φ := by
  rw [kontsevich_def, trunc_taylorAt_factorialSeries_eq_map_ofCoeffList φ hz hn hζ
    (cyclotomic_pow_dvd_factorialPoly le_rfl) (l := fun _ ↦ [1]) fun _ _ ↦ by
      simp [ofCoeffList_cons], hL]

/-- The coefficients below degree `k` of the Taylor expansion of Kontsevich's element at a root
`ζ = φ z` of `Φ_n`, from the coefficient list `L` computed over `A`. -/
private theorem coeff_taylorAt_kontsevich {A : Type*} [CommRing A] (φ : A →+* B) {z : A} {ζ : B}
    (hz : φ z = ζ) (hn : 0 < n) (hζ : aeval ζ (cyclotomic n R) = 0) {k : ℕ} {L : List A}
    (hL : factorialTaylorList z k (n * k) (fun _ ↦ [1]) = L) {i : ℕ} (hi : i < k) :
    PowerSeries.coeff i (taylorAt (S := {m | 0 < m}) hn ζ hζ (kontsevich R)) =
      φ (L.getD i 0) := by
  rw [← coeff_ofCoeffList, ← coeff_map, ← trunc_taylorAt_kontsevich φ hz hn hζ hL,
    PowerSeries.coeff_trunc, ite_eq_left hi]

/-- The Taylor coefficients of Kontsevich's element at `1` below degree `10`, over `ℤ`. -/
private theorem factorialTaylorList_one : factorialTaylorList (1 : ℤ) 10 (1 * 10) (fun _ ↦ [1]) =
    [1, -1, 2, -5, 15, -53, 217, -1014, 5335, -31240] := by
  decide +kernel

/-- The Taylor coefficients of Kontsevich's element at `-1` below degree `7`, over `ℤ`. -/
private theorem factorialTaylorList_neg_one :
    factorialTaylorList (-1 : ℤ) 7 (2 * 7) (fun _ ↦ [1]) =
      [3, 11, 72, 635, 7085, 95911, 1528541] := by
  decide +kernel

/-- **Taylor expansion of Kontsevich's element at `1`.** In every commutative `R`-algebra, the
Taylor expansion of `F` at `1` has the coefficients
`1, -1, 2, -5, 15, -53, 217, -1014, 5335, -31240` below degree `10`: the Fishburn numbers up to
sign. The terms `P_m` with `m < 10` suffice to compute them. -/
theorem trunc_taylorAt_one_kontsevich :
    PowerSeries.trunc 10
        (taylorAt (S := {m | 0 < m}) (n := 1) (by simp) (1 : B) (by simp) (kontsevich R)) =
      1 - X + 2 * X ^ 2 - 5 * X ^ 3 + 15 * X ^ 4 - 53 * X ^ 5 + 217 * X ^ 6 - 1014 * X ^ 7 +
        5335 * X ^ 8 - 31240 * X ^ 9 := by
  rw [trunc_taylorAt_kontsevich (Int.castRingHom B) (map_one _) _ _ factorialTaylorList_one]
  simp only [ofCoeffList_cons, ofCoeffList_nil, map_ofNat, map_neg, map_one, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_one,
    Polynomial.map_zero, map_X]
  ring

/-- The coefficients below degree `10` of the Taylor expansion of Kontsevich's element at `1`; see
`TauCeti.CycloCompletion.trunc_taylorAt_one_kontsevich`. -/
@[simp]
theorem coeff_taylorAt_one_kontsevich {k : ℕ} (hk : k < 10) :
    PowerSeries.coeff k
        (taylorAt (S := {m | 0 < m}) (n := 1) (by simp) (1 : B) (by simp) (kontsevich R)) =
      (([1, -1, 2, -5, 15, -53, 217, -1014, 5335, -31240].getD k 0 : ℤ) : B) :=
  coeff_taylorAt_kontsevich (Int.castRingHom B) (map_one _) _ _ factorialTaylorList_one hk

/-- **Taylor expansion of Kontsevich's element at `-1`.** In every commutative `R`-algebra, the
Taylor expansion of `F` at `-1` has the coefficients `3, 11, 72, 635, 7085, 95911, 1528541` below
degree `7`. The terms `P_m` with `m < 14` suffice to compute them. -/
theorem trunc_taylorAt_neg_one_kontsevich :
    PowerSeries.trunc 7
        (taylorAt (S := {m | 0 < m}) (n := 2) (by simp) (-1 : B) (by simp) (kontsevich R)) =
      3 + 11 * X + 72 * X ^ 2 + 635 * X ^ 3 + 7085 * X ^ 4 + 95911 * X ^ 5 +
        1528541 * X ^ 6 := by
  rw [trunc_taylorAt_kontsevich (Int.castRingHom B) (by simp) _ _ factorialTaylorList_neg_one]
  simp only [ofCoeffList_cons, ofCoeffList_nil, map_ofNat, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_zero, map_X]
  ring

/-- The coefficients below degree `7` of the Taylor expansion of Kontsevich's element at `-1`; see
`TauCeti.CycloCompletion.trunc_taylorAt_neg_one_kontsevich`. -/
@[simp]
theorem coeff_taylorAt_neg_one_kontsevich {k : ℕ} (hk : k < 7) :
    PowerSeries.coeff k
        (taylorAt (S := {m | 0 < m}) (n := 2) (by simp) (-1 : B) (by simp) (kontsevich R)) =
      (([3, 11, 72, 635, 7085, 95911, 1528541].getD k 0 : ℤ) : B) :=
  coeff_taylorAt_kontsevich (Int.castRingHom B) (by simp) _ _ factorialTaylorList_neg_one hk

/-- **Taylor expansion of Kontsevich's element at the roots of `Φ_3`.** At every root `ζ` of `Φ_3`
in a commutative `R`-algebra, the Taylor expansion of `F` begins
`(5 - ζ) + (49 + 40 ζ) X + (128 + 693 ζ) X ^ 2`. The terms `P_m` with `m < 9` suffice to compute
it; the computation takes place in `ℤ[ω]`, `ω ^ 2 = -1 - ω`. -/
theorem trunc_taylorAt_kontsevich_of_cyclotomic_three (ζ : B)
    (hζ : aeval ζ (cyclotomic 3 R) = 0) :
    PowerSeries.trunc 3
        (taylorAt (S := {m | 0 < m}) (n := 3) (by simp) ζ hζ (kontsevich R)) =
      C (5 - ζ) + C (49 + 40 * ζ) * X + C (128 + 693 * ζ) * X ^ 2 := by
  have hω : ζ * ζ = (-1 : ℤ) • 1 + (-1 : ℤ) • ζ := by
    rw [cyclotomic_three] at hζ
    simp only [map_add, map_pow, aeval_X, map_one] at hζ
    linear_combination hζ
  rw [trunc_taylorAt_kontsevich (A := QuadraticAlgebra ℤ (-1) (-1))
    (QuadraticAlgebra.lift ⟨ζ, hω⟩).toRingHom (z := ⟨0, 1⟩) (by simp) _ _
    (L := [⟨5, -1⟩, ⟨49, 40⟩, ⟨128, 693⟩]) (by decide +kernel)]
  simp [ofCoeffList_cons]
  ring

/-- The coefficients below degree `3` of the Taylor expansion of Kontsevich's element at a root of
`Φ_3`; see `TauCeti.CycloCompletion.trunc_taylorAt_kontsevich_of_cyclotomic_three`. -/
@[simp]
theorem coeff_taylorAt_kontsevich_of_cyclotomic_three (ζ : B)
    (hζ : aeval ζ (cyclotomic 3 R) = 0) {k : ℕ} (hk : k < 3) :
    PowerSeries.coeff k
        (taylorAt (S := {m | 0 < m}) (n := 3) (by simp) ζ hζ (kontsevich R)) =
      [5 - ζ, 49 + 40 * ζ, 128 + 693 * ζ].getD k 0 := by
  have h := congrArg (fun p ↦ p.coeff k) (trunc_taylorAt_kontsevich_of_cyclotomic_three ζ hζ)
  simp only [PowerSeries.coeff_trunc, ite_eq_left hk] at h
  rw [h]
  interval_cases k <;> simp [coeff_X, coeff_C, coeff_X_pow, -map_add, -map_sub]

end Taylor

end CycloCompletion

end TauCeti
