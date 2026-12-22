/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.GL2

/-!
# Irreducibility of the discrete series of `GL₂(ℝ)`

The `𝔤𝔩₂(ℂ)`-module `D_k(μ)` (`TauCeti.discreteSeries k μ`), `k ≥ 1`, is irreducible for the full
group `GL₂(ℝ)`: its only Lie submodules stable under the reflection `A = diag(1, -1)` of `O(2)`
are `⊥` and `D_k(μ)` (`TauCeti.eq_bot_or_eq_discreteSeries`). As a `𝔤𝔩₂(ℂ)`-module alone it is the
sum of the two rays `D_k^±(μ)`, which the reflection interchanges.

The proof has two steps. First, every Lie submodule `N` of the module of all compact weights is
spanned by weight vectors (`TauCeti.CompactWeightModule.smul_weightVector_mem`). Second, the
coefficients `(k + ℓ) / 2` of `X_c` and `(k - ℓ) / 2` of `Y_c` vanish on a ray only at its end, so
one weight vector of a ray generates every weight vector of that ray, and the reflection passes
from one ray to the other.

## Main results

* `TauCeti.eq_bot_or_eq_discreteSeries`: for `k ≥ 1`, a reflection-stable Lie submodule of
  `D_k(μ)` is `⊥` or `D_k(μ)`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open CompactWeightModule

variable {μ : ℂ}

/-- One weight vector of the positive ray generates every weight vector of the positive ray, for
`k ≥ 1`: lowering reaches `v_k` and raising then reaches every `v_{k + 2t}`. -/
private theorem weightVector_mem_of_positive {k : ℕ} (hk : 1 ≤ k)
    {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule (k : ℂ) μ)} {ℓ : ℤ}
    (hℓ : ℓ ∈ positiveDiscreteSeriesWeights k) (hN : weightVector (k : ℂ) μ ℓ ∈ N)
    {j : ℤ} (hj : j ∈ positiveDiscreteSeriesWeights k) : weightVector (k : ℂ) μ j ∈ N := by
  rw [mem_positiveDiscreteSeriesWeights] at hℓ hj
  -- Lower from `v_ℓ` to `v_k`: the coefficients `k - (ℓ - 2s)` are negative.
  have hk' : weightVector (k : ℂ) μ k ∈ N := by
    have := weightVector_sub_two_mul_mem (t := ((ℓ - k) / 2).toNat) (fun s hs h0 ↦ by
      have : (k : ℤ) - (ℓ - 2 * s) = 0 := by exact_mod_cast h0
      omega) hN
    rwa [show ℓ - 2 * (((ℓ - k) / 2).toNat : ℤ) = k by omega] at this
  -- Raise from `v_k` to `v_j`: the coefficients `k + (k + 2s)` are positive.
  have := weightVector_add_two_mul_mem (t := ((j - k) / 2).toNat) (fun s _ h0 ↦ by
    have : (k : ℤ) + (k + 2 * s) = 0 := by exact_mod_cast h0
    omega) hk'
  rwa [show (k : ℤ) + 2 * (((j - k) / 2).toNat : ℤ) = j by omega] at this

/-- **Irreducibility of `D_k(μ)` for the full group.** For `k ≥ 1`, a Lie submodule of `D_k(μ)`
stable under the reflection `A = diag(1, -1)` is `⊥` or `D_k(μ)`. -/
theorem eq_bot_or_eq_discreteSeries {k : ℕ} (hk : 1 ≤ k)
    {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule (k : ℂ) μ)}
    (hN : N ≤ discreteSeries k μ) (hrefl : ∀ v ∈ N, reflection (k : ℂ) μ v ∈ N) :
    N = ⊥ ∨ N = discreteSeries k μ := by
  refine eq_bot_or_eq_of_forall_weightVector_mem (fun _ ↦ mem_discreteSeries_iff) hN
    fun ℓ hℓw j hj hvℓ ↦ ?_
  -- Some weight vector of the positive ray lies in `N`.
  obtain ⟨ℓ', hℓ', hNℓ'⟩ : ∃ ℓ' ∈ positiveDiscreteSeriesWeights k,
      weightVector (k : ℂ) μ ℓ' ∈ N := by
    rw [discreteSeriesWeights_eq_union] at hℓw
    rcases hℓw with h | h
    · exact ⟨ℓ, h, hvℓ⟩
    · exact ⟨-ℓ, neg_mem_positiveDiscreteSeriesWeights_iff.mpr h, by simpa using hrefl _ hvℓ⟩
  -- Hence every weight vector of `D_k(μ)` lies in `N`.
  rw [discreteSeriesWeights_eq_union] at hj
  rcases hj with h | h
  · exact weightVector_mem_of_positive hk hℓ' hNℓ' h
  · simpa using hrefl _ (weightVector_mem_of_positive hk hℓ' hNℓ'
      (neg_mem_positiveDiscreteSeriesWeights_iff.mpr h))

end TauCeti
