/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Waring
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.Algebra.BigOperators.Multiset.PowSum
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.PowerSum

/-!
# Waring's formula

**Waring's formula** expresses the power sum `pₖ` through the elementary symmetric polynomials:
for `k ≥ 1`, in any number of variables and over every commutative ring,
`pₖ = ∑_μ (-1)^(k + ℓ(μ)) waringCoeff μ · e_μ`, the sum over the partitions `μ` of `k`, where
`ℓ(μ)` is the number of parts, `e_μ` is the product of the `eᵢ` over the parts of `μ` (Mathlib's
`MvPolynomial.esymmPart`) and `waringCoeff μ = k (ℓ - 1)!/∏ᵢ mᵢ!` with `mᵢ` the number of parts
equal to `i` (`Nat.Partition.waringCoeff`). In the complete homogeneous symmetric polynomials it
reads `pₖ = ∑_μ (-1)^(ℓ(μ) + 1) waringCoeff μ · h_μ`. At `k = 0` both formulas fail exactly when
`(Fintype.card σ : R) ≠ 0`: `p₀` is the number of variables, and both sums are `0`, since the only
partition of `0` has Waring coefficient `0`. When `k` exceeds the number of variables, the terms
with a part larger than the number of variables vanish in the `e`-form, since `eᵢ = 0` there.

Both are instances of `TauCeti.eq_sum_neg_one_pow_mul_waringCoeff_smul_prod_map`, through
Newton's identities: Mathlib's `MvPolynomial.mul_esymm_eq_sum` for the `eᵢ` and Tau Ceti's
`TauCeti.mul_hsymm_eq_sum` for the `hᵢ`.

## Main results

* `TauCeti.psum_eq_sum_esymmPart`: Waring's formula,
  `pₖ = ∑_μ (-1)^(k + ℓ(μ)) waringCoeff μ · e_μ` for `k ≥ 1`.
* `TauCeti.psum_eq_sum_hsymmPart`: Waring's formula in the complete homogeneous symmetric
  polynomials, `pₖ = ∑_μ (-1)^(ℓ(μ) + 1) waringCoeff μ · h_μ` for `k ≥ 1`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, (2.10) and (2.10′), p. 23: `P_M(t) = H′(t)/H(t)` and `P_M(-t) = E′(t)/E(t)` for
  Macdonald's `P_M(t) = ∑_{n ≥ 1} pₙ tⁿ⁻¹`, from which Waring's formula follows by expanding the
  logarithms; the formula is not stated there.
* B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
  `POLY/Symmetric/PowerSum.lean`: Waring's formula as the coefficients of Tau Ceti's Newton
  polynomial in `n` variables, indexed by exponent vectors.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable (σ R : Type*) [Fintype σ] [CommRing R]

/-- **Waring's formula**: for `k ≥ 1`, in any number of variables and over every commutative ring,
`pₖ = ∑_μ (-1)^(k + ℓ(μ)) (k (ℓ(μ) - 1)! / ∏ᵢ mᵢ(μ)!) e_μ`, the sum over the partitions `μ` of `k`
with `ℓ(μ)` parts, `mᵢ(μ)` of them equal to `i`, and `e_μ` the product of the `eᵢ` over the parts
of `μ`. -/
theorem psum_eq_sum_esymmPart {k : ℕ} (hk : 1 ≤ k) :
    psum σ R k = ∑ μ : Nat.Partition k,
      ((-1) ^ (k + μ.parts.card) * (μ.waringCoeff : ℤ)) • esymmPart σ R μ := by
  -- Newton's identities say `t B′(t) = B(t) P(t)` for `bₙ = (-1)ⁿ eₙ` and `Pₙ = -pₙ`.
  have h := eq_sum_neg_one_pow_mul_waringCoeff_smul_prod_map
    (fun n ↦ (-1) ^ n * esymm σ R n) (fun n ↦ -psum σ R n) (by simp [esymm_zero]) (fun n ↦ ?_) hk
  · rw [← neg_neg (psum σ R k), h, ← sum_neg_distrib]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow_eq_pow_sum, Multiset.map_id', μ.parts_sum,
      esymmPart]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    ring
  have hN := mul_esymm_eq_sum σ R n
  have hs : ((-1 : MvPolynomial σ R) ^ n) * (-1) ^ (n + 1) = -1 := by
    rw [mul_comm, TauCeti.neg_one_pow_add_mul_neg_one_pow, pow_one]
  simp only [nsmul_eq_mul, mul_neg, sum_neg_distrib]
  linear_combination (-1 : MvPolynomial σ R) ^ n * hN +
    (∑ x ∈ antidiagonal n with x.1 < n, (-1) ^ x.1 * esymm σ R x.1 * psum σ R x.2) * hs

/-- **Waring's formula in the complete homogeneous symmetric polynomials**: for `k ≥ 1`, in any
number of variables and over every commutative ring,
`pₖ = ∑_μ (-1)^(ℓ(μ) + 1) (k (ℓ(μ) - 1)! / ∏ᵢ mᵢ(μ)!) h_μ`, the sum over the partitions `μ` of `k`
with `ℓ(μ)` parts, `mᵢ(μ)` of them equal to `i`, and `h_μ` the product of the `hᵢ` over the parts
of `μ`. -/
theorem psum_eq_sum_hsymmPart [DecidableEq σ] {k : ℕ} (hk : 1 ≤ k) :
    psum σ R k = ∑ μ : Nat.Partition k,
      ((-1) ^ (μ.parts.card + 1) * (μ.waringCoeff : ℤ)) • hsymmPart σ R μ := by
  simpa only [hsymmPart] using
    eq_sum_neg_one_pow_mul_waringCoeff_smul_prod_map (hsymm σ R) (psum σ R)
      (hsymm_zero σ R) (fun n ↦ by rw [nsmul_eq_mul]; exact TauCeti.mul_hsymm_eq_sum σ R n) hk

end TauCeti
