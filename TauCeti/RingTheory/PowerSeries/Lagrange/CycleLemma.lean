/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import TauCeti.Combinatorics.Tree.Plane.WeightedCycleLemma
import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# The weighted cycle lemma for the coefficients of a power series

Give a word `v` of natural numbers the weight `∏ i, [X^(vᵢ)] φ`, for a power series `φ`. The total
weight of all words of length `n` with sum `m` is the coefficient of `Xᵐ` in `φⁿ`, so the weighted
cycle lemma evaluates the total weight of the forest codes for `k` of length `n`: multiplied by `n`,
it is `k` times the coefficient of `Xⁿ⁻ᵏ` in `φⁿ`.

This is the counting step in the combinatorial proof of Lagrange inversion for powers. The forest
codes for `k` of length `n` are the words of numbers of children of the plane forests of `k` trees
with `n` vertices, and for the solution `f` of `f = X φ(f)` their total weight is the coefficient of
`Xⁿ` in `fᵏ`.

## Main results

* `PowerSeries.natCast_mul_finsum_isForestCode_prod_map_coeff`: `n` times the total weight of the
  forest codes for `k` of length `n` is `k` times the coefficient of `Xⁿ⁻ᵏ` in `φⁿ`, for `k ≤ n`.

## References

* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), §4.5, pp. 243–244.
* B. Braams, *lean-COMB* (<https://github.com/bjbraams/lean-COMB>, Apache 2.0), commit
  `fcb7c575fc4c3e1db7d1c084842192aa65fff46b`, module `COMB.LagrangeInversion.CycleLemmaWeighted`,
  theorem `COMB.PowerSeries.nsmul_coeff_pow_eq_nsmul_sum_filter_partialSumsPos`: the same identity
  for finite sequences with positive partial sums, deduced in the same way.
-/

public section

namespace PowerSeries

/-- **The weighted cycle lemma for the coefficients of a power series** (Gessel, §4.5): for `k ≤ n`,
`n` times the sum of `∏ i, [X^(vᵢ)] φ` over the forest codes `v` for `k` of length `n` is `k` times
the coefficient of `Xⁿ⁻ᵏ` in `φⁿ`. -/
theorem natCast_mul_finsum_isForestCode_prod_map_coeff {R : Type*} [CommSemiring R] (φ : R⟦X⟧)
    {k n : ℕ} (hkn : k ≤ n) :
    (n : R) * ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.IsForestCode k},
        (v.map fun d ↦ coeff d φ).prod =
      k * coeff (n - k) (φ ^ n) := by
  rw [coeff_pow_eq_finsum_prod_map, ← nsmul_eq_mul, ← nsmul_eq_mul]
  simp only [eq_tsub_iff_add_eq_of_le hkn]
  exact TauCeti.nsmul_finsum_isForestCode_of_forall_rotate fun v _ _ i ↦
    ((v.rotate_perm i).map _).prod_eq

end PowerSeries
