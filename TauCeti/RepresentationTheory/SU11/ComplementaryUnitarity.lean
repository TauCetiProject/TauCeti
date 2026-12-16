/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
public import TauCeti.RepresentationTheory.SU11.ComplementaryWeight
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Symmetry
import TauCeti.Analysis.SpecialFunctions.SU11.GeneratingFunction
import TauCeti.Analysis.SpecialFunctions.SU11.Unitarity

/-!
# Weighted unitarity of the matrix elements of the complementary series of `SU(1,1)`

For real `-1 < τ < 0` the principal series representation of `SU(1,1)` of degree `τ` and even
parity leaves invariant the positive form `∑ₙ w(n) conj(aₙ) bₙ` in the Fourier coefficients, with
the weights `w(n) = Γ(τ - n + 1) / Γ(-τ - n)` (`TauCeti.complementaryWeight`). This is the
complementary series, and in the orthonormal basis `eₙ / w(n)^{1/2}` the columns of its matrices
have norm `1`:

`∑_{k ∈ ℤ} w(k) / w(n) |𝔓^τ_{kn}(cosh t)|² = 1`.

This file proves the relation directly from the functions `𝔓^τ_{mn}`, without the representation.
The composition of the degrees `τ` and `-τ - 1` (`TauCeti.SU11.hasSum_boostMatrixElement_degree`)
gives `∑ₖ 𝔓^τ_{kn} 𝔓^{-τ-1}_{kn} = 𝔓^{-1}_{00} = 1`, and the reflection of the degree reads
`𝔓^{-τ-1}_{kn} = (w(k) / w(n)) 𝔓^τ_{kn}` in terms of the weights. Since `𝔓^τ_{kn}` is real for real
`τ`, this is the relation. The argument only needs that the weights are finite and nonzero, so it
holds for every real `τ` that is not an integer; for `-1 < τ < 0` the weights are positive, every
term is at most `1`, and the matrix elements are bounded.

At `τ = -1/2` all weights are `1`, and the relation is the case `τ = -1/2` of the unitarity of the
principal series (`TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_row`).

## Main results

* `TauCeti.SU11.boostMatrixElement_reflect_complementaryWeight`: the reflection of the degree in
  terms of the weights.
* `TauCeti.SU11.hasSum_complementarySeries_weighted_norm_sq`: the weighted unitarity relation.
* `TauCeti.SU11.sqrt_complementaryWeight_div_mul_norm_boostMatrixElement_le_one`: the resulting
  bound of the matrix elements for `-1 < τ < 0`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.1 (8), p. 312.
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, (5.168)–(5.170), p. 233.

The reflection and the weighted relation are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/SU11/MatrixElements.lean`
(`boostMatrixElement_complementary_weight`, `hasSum_complementarySeries_weighted_norm_sq`).
-/

public section

open Complex
open scoped ComplexConjugate Real

namespace TauCeti

/-- The Gamma factors in the reflection `τ ↦ -τ - 1` of the matrix elements in terms of the
weights: `Γ(τ - k + 1) Γ(τ + k + 1) = (-1)ᵏ w(k) π / sin (π (τ + 1))` for `τ` not an integer. -/
private theorem Gamma_mul_Gamma_eq_complementaryWeight {τ : ℝ} (hτ : ∀ m : ℤ, τ ≠ m) (k : ℤ) :
    Real.Gamma (τ - k + 1) * Real.Gamma (τ + k + 1) =
      (-1) ^ k * complementaryWeight τ k * (π / Real.sin (π * (τ + 1))) := by
  have hw := complementaryWeight_ne_zero hτ k
  rw [complementaryWeight_def, div_ne_zero_iff] at hw
  -- the reflection formula of `Γ` at `τ + k + 1`
  have h := Real.Gamma_mul_Gamma_one_sub (τ + k + 1)
  rw [show 1 - (τ + k + 1) = -τ - k by ring, show π * (τ + k + 1) = π * (τ + 1) + k * π by ring,
    Real.sin_add_int_mul_pi, mul_comm ((-1 : ℝ) ^ k), ← div_div, div_eq_mul_inv _ ((-1 : ℝ) ^ k),
    ← inv_zpow, inv_neg_one] at h
  rw [complementaryWeight_def]
  refine mul_right_cancel₀ hw.2 ?_
  linear_combination Real.Gamma (τ - k + 1) * h -
    (-1) ^ k * (π / Real.sin (π * (τ + 1))) * div_mul_cancel₀ (Real.Gamma (τ - k + 1)) hw.2

namespace SU11

/-- **The reflection of the degree in terms of the weights.** For real `τ` not an integer,
integers `m`, `n` and real `t`, `𝔓^{-τ-1}_{mn}(cosh t) = (w(m) / w(n)) 𝔓^τ_{mn}(cosh t)`, with
`w = complementaryWeight τ`. -/
theorem boostMatrixElement_reflect_complementaryWeight {τ : ℝ} (hτ : ∀ m : ℤ, τ ≠ m)
    (m n : ℤ) (t : ℝ) :
    boostMatrixElement (-τ - 1) m n t =
      ((complementaryWeight τ m / complementaryWeight τ n : ℝ) : ℂ) *
        boostMatrixElement τ m n t := by
  have h := boostMatrixElement_reflect τ n (m - n) t
  have hmn : (n : ℝ) + ((m - n : ℤ) : ℝ) = m := by push_cast; ring
  have hG (k : ℤ) : Gamma ((τ : ℂ) - (k : ℝ) + 1) * Gamma ((τ : ℂ) + (k : ℝ) + 1) =
      (-1) ^ k * complementaryWeight τ k * ((π / Real.sin (π * (τ + 1)) : ℝ) : ℂ) := by
    have h := congrArg ofReal (Gamma_mul_Gamma_eq_complementaryWeight hτ k)
    rw [ofReal_mul, ← Gamma_ofReal, ← Gamma_ofReal] at h
    push_cast at h ⊢
    exact h
  have hsin : ((π / Real.sin (π * (τ + 1)) : ℝ) : ℂ) ≠ 0 := by
    refine ofReal_ne_zero.2 (div_ne_zero Real.pi_ne_zero fun h => ?_)
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h
    refine hτ (j - 1) ?_
    push_cast
    linear_combination -(mul_left_cancel₀ Real.pi_ne_zero ((mul_comm _ _).trans hj))
  have hw (k : ℤ) : (complementaryWeight τ k : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (complementaryWeight_ne_zero hτ k)
  have hs (k : ℤ) : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k (neg_ne_zero.2 one_ne_zero)
  have hA (k : ℤ) : (-1 : ℂ) ^ k * complementaryWeight τ k *
      ((π / Real.sin (π * (τ + 1)) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hs k) (hw k)) hsin
  have hsign : (-1 : ℂ) ^ (m - n) * (-1) ^ m = (-1) ^ n := by
    rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero), show m - n + m = 2 * (m - n) + n by ring,
      zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_mul]
    simp
  rw [hmn, ← mul_inv, ← mul_inv, hG, hG, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_div_iff (hA m) (hA n)] at h
  rw [ofReal_div, div_mul_eq_mul_div, eq_div_iff (hw n)]
  refine mul_right_cancel₀ (mul_ne_zero (hs n) hsin) ?_
  linear_combination h + boostMatrixElement τ m n t * complementaryWeight τ m *
    ((π / Real.sin (π * (τ + 1)) : ℝ) : ℂ) * hsign

/-- **Weighted unitarity of the complementary series** (Vilenkin–Klimyk, §6.5.1 (8)): for an integer
`n`, real `t` and `w = complementaryWeight τ`, `∑_{k ∈ ℤ} w(k) / w(n) |𝔓^τ_{kn}(cosh t)|² = 1`. The
complementary series is the case `-1 < τ < 0`, where the weights are positive; the identity holds
for every real `τ` that is not an integer, with weights of both signs when `τ ∉ [-1, 0]`. -/
theorem hasSum_complementarySeries_weighted_norm_sq {τ : ℝ} (hτ : ∀ m : ℤ, τ ≠ m) (n : ℤ)
    (t : ℝ) :
    HasSum (fun k : ℤ => complementaryWeight τ k / complementaryWeight τ n *
        ‖boostMatrixElement τ k n t‖ ^ 2) 1 := by
  -- the composition of the degrees `τ` and `-τ - 1` at the weights `n` and `-n`
  have h := hasSum_boostMatrixElement_degree τ (-(τ : ℂ) - 1) n (-n) 0 t
  have hsum : (τ : ℂ) + (-τ - 1) = -1 := by ring
  rw [hsum, Int.cast_zero, add_zero, add_neg_cancel, boostMatrixElement_neg_one_zero_zero,
    ← (Equiv.subRight n).hasSum_iff] at h
  rw [← hasSum_ofReal, ofReal_one]
  refine h.congr_fun fun k => ?_
  have hk : (n : ℝ) + ((k - n : ℤ) : ℝ) = k := by push_cast; ring
  have hk' : -(n : ℝ) + ((0 - (k - n) : ℤ) : ℝ) = -(n + ((k - n : ℤ) : ℝ)) := by push_cast; ring
  have hconj := conj_boostMatrixElement τ n (k - n) t
  rw [hk, conj_ofReal] at hconj
  rw [Function.comp_apply, Equiv.subRight_apply, hk', boostMatrixElement_neg_neg, hk,
    boostMatrixElement_reflect_complementaryWeight hτ, mul_left_comm, ofReal_mul, ofReal_pow,
    ← mul_conj', hconj]

/-- **The bound of the complementary series**: for real `-1 < τ < 0`, integers `m`, `n` and real
`t`, `(w(m) / w(n))^{1/2} |𝔓^τ_{mn}(cosh t)| ≤ 1` with `w = complementaryWeight τ`. It says that
the matrix elements in the orthonormal basis `e_n / w(n)^{1/2}` have modulus at most `1`. -/
theorem sqrt_complementaryWeight_div_mul_norm_boostMatrixElement_le_one {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (-1) 0) (m n : ℤ) (t : ℝ) :
    √(complementaryWeight τ m / complementaryWeight τ n) * ‖boostMatrixElement τ m n t‖ ≤ 1 := by
  have hw (k : ℤ) : 0 < complementaryWeight τ k := (complementaryWeight_pos τ hτ k).1
  have hq (k : ℤ) : 0 ≤ complementaryWeight τ k / complementaryWeight τ n :=
    (div_pos (hw k) (hw n)).le
  have h := le_hasSum (hasSum_complementarySeries_weighted_norm_sq
    (ne_intCast_of_mem_Ioo_neg_one_zero hτ) n t) m fun k _ =>
    mul_nonneg (hq k) (sq_nonneg _)
  rw [← sq_le_one_iff₀ (by positivity), mul_pow, Real.sq_sqrt (hq m)]
  exact h

end SU11

end TauCeti
