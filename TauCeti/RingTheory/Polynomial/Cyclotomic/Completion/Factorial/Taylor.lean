/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Series
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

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
* `TauCeti.CycloCompletion.evalRoot_kontsevich_eq_aeval`,
  `TauCeti.CycloCompletion.coeff_taylorAt_kontsevich_eq_taylor`: over `ℤ`, the value of `F` at a
  root of `Φ_n` is `r(ζ)` when `P_0 + ⋯ + P_{n-1} = r + c Φ_n`, and the Taylor coefficient of `F`
  at an integer root of `Φ_n` is that of the Taylor shift of the truncation `P_0 + ⋯ + P_{N-1}`
  for `N ≥ n (k + 1)`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1.
* D. Zagier, *Vassiliev invariants and a strange identity related to the Dedekind eta-function*,
  Topology **40** (2001), 945–960, §5 (the values of `F` at roots of unity).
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

/-- Root values of Kontsevich's element from a finite polynomial identity: if the first `n` terms
`P_0 + ⋯ + P_{n-1}` are `r` plus a multiple of `Φ_n` over `ℤ`, then `F(ζ) = r(ζ)` at every root `ζ`
of `Φ_n` in any ring. -/
theorem evalRoot_kontsevich_eq_aeval [Ring B] (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n ℤ) = 0) {r c : ℤ[X]}
    (h : ∑ m ∈ range n, factorialPoly ℤ m = r + c * cyclotomic n ℤ) :
    evalRoot (S := {m | 0 < m}) hn ζ hζ (kontsevich ℤ) = aeval ζ r := by
  rw [kontsevich_def, evalRoot_factorialSeries]
  simp only [map_one, one_mul]
  rw [← map_sum, h]
  simp only [map_add, map_mul, hζ, mul_zero, add_zero]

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

/-- Taylor coefficients of Kontsevich's element at an integer root of `Φ_n`: the `k`th coefficient
is that of the Taylor shift of the truncation `P_0 + ⋯ + P_{N-1}`, for every `N ≥ n (k + 1)`. -/
theorem coeff_taylorAt_kontsevich_eq_taylor (hn : 0 < n) (a : ℤ)
    (ha : aeval a (cyclotomic n ℤ) = 0) {k N : ℕ} (hN : n * (k + 1) ≤ N) :
    PowerSeries.coeff k (taylorAt (S := {m | 0 < m}) hn a ha (kontsevich ℤ)) =
      (taylor a (∑ m ∈ range N, 1 * factorialPoly ℤ m)).coeff k := by
  rw [kontsevich_def, coeff_taylorAt_factorialSeries_of_le hn a ha _ hN, taylor_coeff,
    coe_aeval_eq_eval]

end Taylor

end CycloCompletion

end TauCeti
