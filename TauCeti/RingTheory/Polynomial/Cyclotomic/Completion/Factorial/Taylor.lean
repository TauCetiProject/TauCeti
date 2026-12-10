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
(`TauCeti.CycloCompletion.factorialSeries`) are finite computations. `Φ_n ^ k` divides `P_N` once
`n k ≤ N`, so modulo `Φ_n ^ k` the series agrees with its truncation `∑_{m < N} b_m P_m`:

* the value at `ζ` is `∑_{m < N} b_m(ζ) P_m(ζ)` for every `N ≥ n`, in particular the finite sum
  `∑_{m < n} b_m(ζ) P_m(ζ)`;
* the `k`th Taylor coefficient at `ζ` is that of the truncation at any `N ≥ n (k + 1)`: the terms
  with `m < n (k + 1)` suffice to compute it, and extending the truncation does not change it.

The coefficients `b_m` are arbitrary polynomials: they need not be normalized digits.

## Main results

* `TauCeti.CycloCompletion.evalRoot_factorialSeries`: the value of a factorial series at a root of
  `Φ_n` is the finite sum of its first `n` terms; `evalRoot_factorialSeries_of_le` allows any
  longer truncation.
* `TauCeti.CycloCompletion.coeff_taylorAt_factorialSeries`,
  `TauCeti.CycloCompletion.trunc_taylorAt_factorialSeries`: its Taylor coefficients and Taylor
  truncations at a root of `Φ_n` are those of finite truncations, at the cutoffs `n (k + 1)` and
  `n k`; the `_of_le` forms allow any longer truncation.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*}

/-- **Values of factorial series at roots.** At a root `ζ` of `Φ_n`, the factorial series
`∑ b_m P_m` takes the value `∑_{m < N} b_m(ζ) P_m(ζ)` for every `N ≥ n`. -/
theorem evalRoot_factorialSeries_of_le [Semiring B] [Algebra R B] (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {N : ℕ} (hN : n ≤ N) :
    evalRoot (S := {m | 0 < m}) hn ζ hζ (factorialSeries b) =
      ∑ m ∈ range N, aeval ζ (b m) * aeval ζ (factorialPoly R m) := by
  rw [evalRoot_eq_aeval_of_proj_eq_mk hn ζ hζ
    (dvd_factorialIndex_iff.2
      (pow_one (cyclotomic n R) ▸ cyclotomic_pow_dvd_factorialPoly (n.mul_one.trans_le hN)))
    (proj_factorialIndex_factorialSeries b N)]
  simp only [map_sum, map_mul]

/-- At a root `ζ` of `Φ_n`, the factorial series `∑ b_m P_m` takes the value
`∑_{m < n} b_m(ζ) P_m(ζ)`. -/
@[simp]
theorem evalRoot_factorialSeries [Semiring B] [Algebra R B] (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) :
    evalRoot (S := {m | 0 < m}) hn ζ hζ (factorialSeries b) =
      ∑ m ∈ range n, aeval ζ (b m) * aeval ζ (factorialPoly R m) :=
  evalRoot_factorialSeries_of_le hn ζ hζ b le_rfl

section Taylor

variable [CommRing B] [Algebra R B]

/-- **Taylor coefficients of factorial series.** At a root `ζ` of `Φ_n`, the `k`th Taylor
coefficient of the factorial series `∑ b_m P_m` is that of its truncation `∑_{m < N} b_m P_m` for
every `N ≥ n (k + 1)`. -/
theorem coeff_taylorAt_factorialSeries_of_le (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {k N : ℕ} (hN : n * (k + 1) ≤ N) :
    PowerSeries.coeff k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      aeval ζ (hasseDeriv k (∑ m ∈ range N, b m * factorialPoly R m)) :=
  coeff_taylorAt_of_proj_eq_mk hn ζ hζ
    (dvd_factorialIndex_iff.2 (cyclotomic_pow_dvd_factorialPoly hN))
    (proj_factorialIndex_factorialSeries b N)

/-- At a root `ζ` of `Φ_n`, the `k`th Taylor coefficient of the factorial series `∑ b_m P_m` is
that of its truncation `∑_{m < n (k + 1)} b_m P_m`. -/
@[simp]
theorem coeff_taylorAt_factorialSeries (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) (k : ℕ) :
    PowerSeries.coeff k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      aeval ζ (hasseDeriv k (∑ m ∈ range (n * (k + 1)), b m * factorialPoly R m)) :=
  coeff_taylorAt_factorialSeries_of_le hn ζ hζ b le_rfl

/-- At a root `ζ` of `Φ_n`, the Taylor expansion of the factorial series `∑ b_m P_m` below degree
`k` is that of its truncation `∑_{m < N} b_m P_m` for every `N ≥ n k`. -/
theorem trunc_taylorAt_factorialSeries_of_le (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) {k N : ℕ} (hN : n * k ≤ N) :
    PowerSeries.trunc k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      PowerSeries.trunc k
        (taylor ζ ((∑ m ∈ range N, b m * factorialPoly R m).map (algebraMap R B)) : B⟦X⟧) :=
  trunc_taylorAt_of_proj_eq_mk hn ζ hζ
    (dvd_factorialIndex_iff.2 (cyclotomic_pow_dvd_factorialPoly hN))
    (proj_factorialIndex_factorialSeries b N)

/-- At a root `ζ` of `Φ_n`, the Taylor expansion of the factorial series `∑ b_m P_m` below degree
`k` is that of its truncation `∑_{m < n k} b_m P_m`. -/
@[simp]
theorem trunc_taylorAt_factorialSeries (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n R) = 0) (b : ℕ → R[X]) (k : ℕ) :
    PowerSeries.trunc k (taylorAt (S := {m | 0 < m}) hn ζ hζ (factorialSeries b)) =
      PowerSeries.trunc k
        (taylor ζ ((∑ m ∈ range (n * k), b m * factorialPoly R m).map (algebraMap R B)) : B⟦X⟧) :=
  trunc_taylorAt_factorialSeries_of_le hn ζ hζ b le_rfl

end Taylor

end CycloCompletion

end TauCeti
