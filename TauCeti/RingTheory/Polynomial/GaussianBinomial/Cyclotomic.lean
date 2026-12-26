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

At a root `ζ` of the cyclotomic polynomial `Φ_l` in any commutative ring, the Gaussian binomial
coefficient `[n k]_ζ` vanishes when `l` divides `n` but not `k`; in particular `[l k]_ζ = 0` for
`0 < k < l`. The proof computes at the root of `Φ_l` in the domain `ℤ[X]/(Φ_l)`, which is a
primitive `l`-th root of unity for `l ≠ 0`, and specializes to `ζ`.

The analogue for the symmetric quantum binomials over a field is
`TauCeti.quantumBinomial_eq_zero_of_dvd_of_not_dvd`.

## Main results

* `TauCeti.gaussianBinomial_eq_zero_of_isRoot_cyclotomic`: `[n k]_ζ = 0` for `l ∣ n` and `¬ l ∣ k`
  at a root `ζ` of `Φ_l`.
-/

public section

open Polynomial

namespace TauCeti

/-- At a root `ζ` of the cyclotomic polynomial `Φ_l` in any commutative ring, `[n k]_ζ = 0` when
`l` divides `n` but not `k`. In a domain every primitive `l`-th root of unity with `l > 0` is such a
root (`IsPrimitiveRoot.isRoot_cyclotomic`). -/
theorem gaussianBinomial_eq_zero_of_isRoot_cyclotomic {R : Type*} [CommRing R] {ζ : R} {l n k : ℕ}
    (hζ : (cyclotomic l R).IsRoot ζ) (hn : l ∣ n) (hk : ¬ l ∣ k) : gaussianBinomial ζ n k = 0 := by
  rcases eq_or_ne l 0 with rfl | hl
  · exact gaussianBinomial_eq_zero_of_lt ζ (by simp_all [Nat.pos_iff_ne_zero])
  have : NeZero l := ⟨hl⟩
  -- The root `z` of `Φ_l` in the domain `ℤ[X]/(Φ_l)` is primitive, so `1 - z ^ k ≠ 0`.
  have hz := isPrimitiveRoot_root_adjoinRoot_cyclotomic_int (n := l)
  have h : gaussianBinomial (AdjoinRoot.root (cyclotomic l ℤ)) n k = 0 := by
    induction k with
    | zero => exact absurd (dvd_zero l) hk
    | succ k ih =>
      refine (mul_eq_zero.1 ?_).resolve_left
        (sub_ne_zero_of_ne fun h ↦ hk ((hz.pow_eq_one_iff_dvd _).1 h.symm))
      rw [gaussianBinomial_succ_right_eq]
      by_cases hlk : l ∣ k
      · rw [(hz.pow_eq_one_iff_dvd _).2 (Nat.dvd_sub hn hlk), sub_self, zero_mul]
      · rw [ih hlk, mul_zero]
  -- Specialize along `z ↦ ζ`.
  have hζ' : (cyclotomic l ℤ).eval₂ (Int.castRingHom R) ζ = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic, hζ.eq_zero]
  simpa using congrArg (AdjoinRoot.lift (Int.castRingHom R) ζ hζ') h

end TauCeti
