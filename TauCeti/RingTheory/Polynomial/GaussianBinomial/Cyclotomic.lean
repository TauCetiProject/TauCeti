/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot

/-!
# Gaussian binomials at roots of cyclotomic polynomials

At a root `ζ` of the cyclotomic polynomial `Φ_n` in any commutative ring, the Gaussian binomial
coefficients `[n k]_ζ` with `0 < k < n` vanish. The proof computes at the root of `Φ_n` in the
domain `ℤ[X]/(Φ_n)`, which is a primitive `n`-th root of unity, and specializes to `ζ`.

## Main results

* `TauCeti.gaussianBinomial_eq_zero_of_isRoot_cyclotomic`: `[n k]_ζ = 0` for `0 < k < n` at a root
  `ζ` of `Φ_n`.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- At a root `ζ` of the cyclotomic polynomial `Φ_n` in any commutative ring, `[n k]_ζ = 0` for
`0 < k < n`. In a domain every primitive `n`-th root of unity is such a root
(`IsPrimitiveRoot.isRoot_cyclotomic`). -/
theorem gaussianBinomial_eq_zero_of_isRoot_cyclotomic {R : Type*} [CommRing R] {ζ : R} {n k : ℕ}
    (hζ : (cyclotomic n R).IsRoot ζ) (hk : k ≠ 0) (hkn : k < n) : gaussianBinomial ζ n k = 0 := by
  have : NeZero n := ⟨by omega⟩
  -- In the domain `ℤ[X]/(Φ_n)` the root `z` of `Φ_n` is primitive, so `(z; z)_k ≠ 0`.
  have hz := isPrimitiveRoot_root_adjoinRoot_cyclotomic_int (n := n)
  have h := gaussianBinomial_mul_qPochhammer (AdjoinRoot.root (cyclotomic n ℤ)) n k
  rw [prod_eq_zero (mem_range.2 (Nat.pos_of_ne_zero hk)) (by simp [hz.pow_eq_one])] at h
  have h0 := (mul_eq_zero.1 h).resolve_right fun h0 ↦ by
    obtain ⟨i, hi, hi1⟩ := qPochhammer_eq_zero_iff.1 h0
    exact hz.pow_ne_one_of_pos_of_lt i.succ_ne_zero (by have := hi; omega) (by rwa [pow_succ'])
  -- Specialize along `z ↦ ζ`.
  have hζ' : (cyclotomic n ℤ).eval₂ (Int.castRingHom R) ζ = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic, hζ.eq_zero]
  simpa using congrArg (AdjoinRoot.lift (Int.castRingHom R) ζ hζ') h0

end TauCeti
