/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.ResiduePairing
public import TauCeti.RingTheory.LaurentSeries.Substitution.Lattice
public import TauCeti.RingTheory.LaurentSeries.Substitution.Schwarzian

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.LaurentSeries.Multiplication
import TauCeti.RingTheory.PowerSeries.Diagonal

/-!
# Sums over the powers of a formal coordinate

Let `φ` be a formal coordinate over a commutative ring `R`, and let `σ` be the substitution `X ↦ φ`
on `R⸨X⸩`, so that `σ (Xᵐ) = φᵐ` for every integer `m`. The products `φᵐ ⊗ φⁿ⁻ᵐ` with a fixed total
exponent `n` occur when a coordinate change is applied to a product of two fields whose modes are
summed over `m`. This file evaluates the two sums over `m` which arise.

* The coefficient of `Xⁱ ⊗ Xʲ` in `∑ₘ φᵐ ⊗ φⁿ⁻ᵐ` depends only on `i + j`: it is the coefficient of
  `Xⁱ⁺ʲ⁺¹` in `φⁿ⁺¹ / φ'`, the pullback along `φ` of the vector field `Xⁿ⁺¹ ∂`.
* The sum over `n < m < 0` of the residue pairings `Res ((φᵐ)₊ d(φⁿ⁻ᵐ))`, where `f₊` is the part of
  `f` with nonnegative exponents, is one sixth of the residue of the product of the same vector
  field with the Schwarzian of `φ`.

For the second identity, write `F(u, v) = (u - v) / (φ(u) - φ(v))`. The expansion of
`F / (u - v) = 1 / (φ(u) - φ(v))` as a geometric series in `φ(v) / φ(u)` expresses the sum by the
second derivative of `F` on the diagonal `u = v`, and
`PowerSeries.six_mul_diagonal_derivative_derivative` identifies this derivative with a multiple of
the Schwarzian.

## Main results

* `TauCeti.LaurentSeries.sum_coeff_mul_coeff_substAlgEquiv_single`: the first sum.
* `TauCeti.LaurentSeries.six_mul_sum_residuePairing_substAlgEquiv_single`: the second sum.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §8.2, for the
  Schwarzian in the transformation law of a conformal vector.
-/

public section

noncomputable section

open scoped LaurentSeries PowerSeries
open PowerSeries
open HahnSeries (single truncLT single_pow coeff_mul_single coeff_single_mul coeff_mul_single_zero
  ofPowerSeries ofPowerSeries_C ofPowerSeries_apply_coeff)
open Finset.HasAntidiagonal (antidiagonal)

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] (φ : FormalCoordinate R)

/-- **The sum of the products `φᵐ ⊗ φⁿ⁻ᵐ`.** The coefficient of `Xⁱ ⊗ Xʲ` in `∑ₘ φᵐ ⊗ φⁿ⁻ᵐ` is the
coefficient of `Xⁱ⁺ʲ⁺¹` in the pullback `φⁿ⁺¹ / φ'` of the vector field `Xⁿ⁺¹ ∂`. Only the terms
with `n - j ≤ m ≤ i` contribute, since `φᵐ` has order `m`. -/
theorem sum_coeff_mul_coeff_substAlgEquiv_single (n i j : ℤ) :
    ∑ m ∈ Finset.Icc (n - j) i, (substAlgEquiv φ (single m 1)).coeff i *
        (substAlgEquiv φ (single (n - m) 1)).coeff j =
      (substFormEquiv (-1) φ (single (n + 1) 1)).coeff (i + j + 1) := by
  -- `f` is the series with `f (φ) φ' = X ^ (-i - 1)`.
  obtain ⟨f, hf⟩ := (substFormEquiv 1 φ).surjective (single (-i - 1) (1 : R))
  have hcoeff (l : ℤ) : (single (n + 1) 1 * f).coeff l =
      (substAlgEquiv φ (single (n - l) 1)).coeff i := by
    have h := coeff_neg_one_substFormEquiv_mul_substFormEquiv (zero_add 1) φ (single (n - l) 1) f
    rw [hf, substFormEquiv_zero_apply, coeff_mul_single, coeff_single_mul, mul_one, one_mul] at h
    rw [coeff_single_mul, one_mul, show l - (n + 1) = -1 - (n - l) by ring, ← h]
    congr 1
    ring
  have hmem : single (n + 1) 1 * f ∈ lattice R R (n - i) := by
    refine mem_lattice_iff.2 fun l hl ↦ ?_
    rw [hcoeff]
    exact mem_lattice_iff.1 ((substAlgEquiv_mem_lattice_iff φ).2
      (single_mem_lattice le_rfl 1)) i (by omega)
  have key := coeff_substAlgEquiv_eq_sum_Ico φ hmem (lt_add_one j)
  have hform : substAlgEquiv φ (single (n + 1) 1 * f) =
      substFormEquiv (-1) φ (single (n + 1) 1) * single (-i - 1) 1 := by
    rw [← hf, substFormEquiv_apply, substFormEquiv_apply, map_mul, zpow_one, zpow_neg_one]
    linear_combination (substAlgEquiv φ (single (n + 1) 1) * substAlgEquiv φ f) *
      -(Units.inv_mul φ.derivativeUnit)
  rw [hform, coeff_mul_single, mul_one, show j - (-i - 1) = i + j + 1 by ring] at key
  rw [key]
  refine Finset.sum_nbij' (n - ·) (n - ·) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_Icc, Finset.mem_Ico, hcoeff, sub_sub_cancel, implies_true] <;> omega

/-- The expansion of `1 / (a - b)` as a geometric series in `b / a`, up to order `n`. -/
private theorem sum_pow_mul_pow_mul_sub {S : Type*} [CommRing S] {a w : S} (h : w * a = 1) (b : S)
    (n : ℕ) : (∑ k ∈ Finset.range n, w ^ (k + 1) * b ^ k) * (a - b) = 1 - (w * b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    linear_combination (w ^ n * b ^ n) * h

/-- The coefficient of `uⁱ vʲ` in `1 / (φ(u) - φ(v)) = F / (u - v)`, both sides expanded in the
region `|v| < |u|`. -/
private theorem sum_coeff_mul_coeff_pow {F : R⟦X⟧⟦X⟧}
    (hF : F * dividedDifference φ.toPowerSeries = 1) (i j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), (substAlgEquiv φ (single (-k - 1 : ℤ) 1)).coeff i *
        coeff j (φ.toPowerSeries ^ k) =
      ∑ k ∈ Finset.range (j + 1), coeff (i + k + 1) (coeff (j - k) F) := by
  set y : R⸨X⸩ := single (-1) 1
  set w : R⸨X⸩ := substAlgEquiv φ y with hw
  have hy (k : ℕ) : single (-k - 1 : ℤ) (1 : R) = y ^ (k + 1) := by
    simp only [y, single_pow, one_pow]
    congr 1
    simp only [smul_neg, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, neg_add]
    rw [add_comm, sub_eq_add_neg, add_comm]
  let ι : R⟦X⟧⟦X⟧ →+* R⸨X⸩⟦X⟧ := map (ofPowerSeries ℤ R)
  let Φ : R⸨X⸩⟦X⟧ := ι (map C φ.toPowerSeries)
  let G := ∑ k ∈ Finset.range (j + 1), (C w) ^ (k + 1) * Φ ^ k
  let H := ∑ k ∈ Finset.range (j + 1), (C y) ^ (k + 1) * (X : R⸨X⸩⟦X⟧) ^ k
  have hG : G * (C (φ.toPowerSeries : R⸨X⸩) - Φ) = 1 - (C w * Φ) ^ (j + 1) := by
    refine sum_pow_mul_pow_mul_sub ?_ _ _
    rw [← map_mul, ← substAlgEquiv_single_one, hw, ← map_mul]
    simp [y]
  have hH : H * (C (single 1 1) - X) = 1 - (C y * X) ^ (j + 1) := by
    refine sum_pow_mul_pow_mul_sub ?_ _ _
    rw [← map_mul]
    simp [y]
  have hD : (C (single 1 1) - X) * ι (dividedDifference φ.toPowerSeries) =
      C (φ.toPowerSeries : R⸨X⸩) - Φ := by
    simpa [ι, Φ] using congrArg ι (C_X_sub_X_mul_dividedDifference φ.toPowerSeries)
  have hF' : ι F * ι (dividedDifference φ.toPowerSeries) = 1 := by rw [← map_mul, hF, map_one]
  have hdvd : X ^ (j + 1) ∣ G - H * ι F := by
    have hΦ : X ∣ Φ := by
      rw [X_dvd_iff]
      simp [Φ, ι]
    have h : G - H * ι F = G * (C y * X) ^ (j + 1) - H * ι F * (C w * Φ) ^ (j + 1) := by
      linear_combination -G * hH + H * ι F * hG - G * H * (C (single 1 1) - X) * hF' +
        G * H * ι F * hD
    rw [h]
    exact dvd_sub ((pow_dvd_pow_of_dvd (dvd_mul_left _ _) _).mul_left _)
      ((pow_dvd_pow_of_dvd (hΦ.mul_left _) _).mul_left _)
  have key := X_pow_dvd_iff.1 hdvd j (Nat.lt_succ_self j)
  rw [map_sub, sub_eq_zero] at key
  replace key := congrArg (fun f : R⸨X⸩ ↦ f.coeff i) key
  simp only [G, H, Finset.sum_mul, map_sum, HahnSeries.coeff_sum] at key
  convert key using 2 with k _ k hk
  · rw [hy, map_pow (substAlgEquiv φ), ← hw, ← map_pow PowerSeries.C, coeff_C_mul]
    simp only [Φ, ι, ← map_pow]
    rw [coeff_map, coeff_map, ofPowerSeries_C, HahnSeries.C_apply, coeff_mul_single_zero]
  · rw [← map_pow, mul_assoc, coeff_C_mul, ← hy, ← commute_X_pow, coeff_mul_X_pow',
      ite_eq_left (Finset.mem_range_succ_iff.1 hk), coeff_single_mul]
    simp only [ι, coeff_map, one_mul]
    rw [show (i : ℤ) - (-k - 1) = (i + k + 1 : ℕ) by push_cast; ring, ofPowerSeries_apply_coeff]

-- The derivative of a power series in two variables with respect to the inner variable.
local notation "∂" => Derivation.mapCoeffsPowerSeries (derivative : Derivation R R⟦X⟧ R⟦X⟧)

/-- The restriction to the diagonal of the second derivative of `F(u, v)` in `u`, as a sum over
triples of exponents. -/
private theorem two_mul_sum_antidiagonal_eq (F : R⟦X⟧⟦X⟧) (q : ℕ) :
    2 * ∑ p ∈ antidiagonal q, ∑ r ∈ antidiagonal p.2,
        ((p.1 : R) + 1) * coeff (p.1 + r.1 + 2) (coeff r.2 F) =
      coeff q (diagonal (∂ (∂ F))) := by
  -- Collect the terms according to `p.1 + r.1`.
  have hassoc : ∑ p ∈ antidiagonal q, ∑ r ∈ antidiagonal p.2,
        ((p.1 : R) + 1) * coeff (p.1 + r.1 + 2) (coeff r.2 F) =
      ∑ s ∈ antidiagonal q, ∑ t ∈ antidiagonal s.1,
        ((t.1 : R) + 1) * coeff (s.1 + 2) (coeff s.2 F) := by
    simp only [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
      (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Sigma.forall,
        Prod.forall]
    · rintro a b c d ⟨rfl, rfl⟩
      exact ⟨by ring, trivial⟩
    · rintro a b c d ⟨rfl, rfl⟩
      exact ⟨by ring, trivial⟩
    · rintro a b c d ⟨-, rfl⟩
      rfl
    · rintro a b c d ⟨-, rfl⟩
      rfl
    · simp
  have htri (l : ℕ) : 2 * ∑ t ∈ antidiagonal l, ((t.1 : R) + 1) = (l + 1) * (l + 2) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  rw [hassoc, coeff_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc, htri]
  simp only [Derivation.coeff_mapCoeffsPowerSeries, coeff_derivative]
  push_cast
  ring

/-- The sum over `k` of the products of `φᵏ` with the derivative of the regular part of
`φ⁻ᵏ⁻¹`. -/
private theorem two_mul_sum_coeff_derivative_mul_pow {F : R⟦X⟧⟦X⟧}
    (hF : F * dividedDifference φ.toPowerSeries = 1) {q M : ℕ} (hq : q < M) :
    2 * ∑ k ∈ Finset.range M, coeff q
        (d⁄dX (mk fun i ↦ (substAlgEquiv φ (single (-k - 1 : ℤ) 1)).coeff i) *
          φ.toPowerSeries ^ k) =
      coeff q (diagonal (∂ (∂ F))) := by
  have hrange (i j : ℕ) (hj : j < M) :
      ∑ k ∈ Finset.range M, (substAlgEquiv φ (single (-k - 1 : ℤ) 1)).coeff i *
          coeff j (φ.toPowerSeries ^ k) =
        ∑ p ∈ antidiagonal j, coeff (i + p.1 + 1) (coeff p.2 F) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_coeff_mul_coeff_pow φ hF]
    refine (Finset.sum_subset (Finset.range_subset_range.2 hj) fun k _ hk ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    rw [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 φ.constantCoeff_toPowerSeries) k) j
      (by omega), mul_zero]
  have hswap : ∑ k ∈ Finset.range M, coeff q
        (d⁄dX (mk fun i ↦ (substAlgEquiv φ (single (-k - 1 : ℤ) 1)).coeff i) *
          φ.toPowerSeries ^ k) =
      ∑ p ∈ antidiagonal q,
        ∑ r ∈ antidiagonal p.2,
          ((p.1 : R) + 1) * coeff (p.1 + r.1 + 2) (coeff r.2 F) := by
    simp only [coeff_mul, coeff_derivative, coeff_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← Finset.mul_sum]
    convert congrArg (((p.1 : R) + 1) * ·) (hrange (p.1 + 1) p.2 (by omega)) using 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    · refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [show p.1 + r.1 + 2 = p.1 + 1 + r.1 + 1 by ring]
  rw [hswap, two_mul_sum_antidiagonal_eq]

/-- The sum of the residue pairings of the regular part of `φᵐ` with `φ⁻ᴹ⁻¹⁻ᵐ`, `-M ≤ m < 0`, as one
residue. -/
private theorem sum_residuePairing_eq (M : ℕ) :
    ∑ m ∈ Finset.Ico (-M : ℤ) 0, _root_.LaurentSeries.residuePairing R
        (substAlgEquiv φ (single m 1) - truncLT 0 (substAlgEquiv φ (single m 1)))
        (substAlgEquiv φ (single (-M - 1 - m) 1)) =
      -(substAlgEquiv φ (single (-M : ℤ) 1) * ((∑ k ∈ Finset.range M,
        d⁄dX (mk fun i ↦ (substAlgEquiv φ (single (-k - 1 : ℤ) 1)).coeff i) *
          φ.toPowerSeries ^ k : R⟦X⟧) : R⸨X⸩)).coeff (-1) := by
  let r (k : ℕ) : R⟦X⟧ := mk fun i ↦ (substAlgEquiv φ (single (-k - 1 : ℤ) 1)).coeff i
  have hr (k : ℕ) : substAlgEquiv φ (single (-k - 1 : ℤ) 1) -
      truncLT 0 (substAlgEquiv φ (single (-k - 1 : ℤ) 1)) = (r k : R⸨X⸩) := by
    ext i
    rcases lt_or_ge i 0 with hi | hi
    · simp [PowerSeries.coeff_coe, hi]
    · lift i to ℕ using hi
      simp [r]
  have hterm (k : ℕ) : _root_.LaurentSeries.residuePairing R (r k : R⸨X⸩)
      (substAlgEquiv φ (single (-M - 1 - (-k - 1) : ℤ) 1)) =
      -(substAlgEquiv φ (single (-M : ℤ) 1) *
        ((d⁄dX (r k) * φ.toPowerSeries ^ k : R⟦X⟧) : R⸨X⸩)).coeff (-1) := by
    have h : single (-M - 1 - (-k - 1) : ℤ) (1 : R) = single (-M : ℤ) 1 * single 1 1 ^ k := by
      rw [single_pow, HahnSeries.single_mul_single]
      congr 1 <;> simp
    rw [_root_.LaurentSeries.residuePairing_eq_neg_swap,
      _root_.LaurentSeries.residuePairing_apply, h, map_mul, map_pow, substAlgEquiv_single_one,
      ← PowerSeries.coe_derivative, PowerSeries.coe_mul, PowerSeries.coe_pow, mul_assoc,
      mul_comm (_ ^ k)]
  rw [map_sum, Finset.mul_sum, HahnSeries.coeff_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun m ↦ (-m - 1).toNat) (fun k ↦ -k - 1) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_Ico, Finset.mem_range]; omega
  · simp only [Finset.mem_Ico, Finset.mem_range]; omega
  · simp only [Finset.mem_Ico]; omega
  · simp
  · intro m hm
    rw [Finset.mem_Ico] at hm
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -k - 1 := ⟨(-m - 1).toNat, by omega⟩
    rw [hr, hterm]
    simp [r]

/-- The sum of the residue pairings of the regular part of `φᵐ` with `φⁿ⁻ᵐ`, `n < m < 0`, in terms
of the inverse `F` of the divided difference of `φ`. -/
private theorem two_mul_sum_residuePairing {F : R⟦X⟧⟦X⟧}
    (hF : F * dividedDifference φ.toPowerSeries = 1) (n : ℤ) :
    2 * ∑ m ∈ Finset.Ico (n + 1) 0, _root_.LaurentSeries.residuePairing R
        (substAlgEquiv φ (single m 1) - truncLT 0 (substAlgEquiv φ (single m 1)))
        (substAlgEquiv φ (single (n - m) 1)) =
      -(substAlgEquiv φ (single (n + 1) 1) *
        ((diagonal (∂ (∂ F)) : R⟦X⟧) : R⸨X⸩)).coeff (-1) := by
  have hmem (k : ℤ) : substAlgEquiv φ (single k 1) ∈ lattice R R k :=
    (substAlgEquiv_mem_lattice_iff φ).2 (single_mem_lattice le_rfl 1)
  rcases le_or_gt 0 (n + 1) with hn | hn
  · -- The sum is empty and the series on the right has no pole.
    rw [Finset.Ico_eq_empty_of_le hn, Finset.sum_empty, mul_zero, eq_comm, neg_eq_zero]
    exact mem_lattice_iff.1 (mul_mem_lattice (hmem _) (mem_lattice_zero_iff.2 ⟨_, rfl⟩)) _
      (by omega)
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, n = -M - 1 := ⟨(-n - 1).toNat, by omega⟩
  rw [sub_add_cancel]
  let r (k : ℕ) : R⟦X⟧ := mk fun i ↦ (substAlgEquiv φ (single (-k - 1 : ℤ) 1)).coeff i
  -- Only the coefficients below `M` of the second factor contribute to the residue.
  have hdiff : (((2 * ∑ k ∈ Finset.range M, d⁄dX (r k) * φ.toPowerSeries ^ k -
      diagonal (∂ (∂ F)) : R⟦X⟧)) : R⸨X⸩) ∈ lattice R R M := by
    refine mem_lattice_iff.2 fun q hq ↦ ?_
    rcases lt_or_ge q 0 with h0 | h0
    · rw [PowerSeries.coeff_coe, ite_eq_left h0]
    · lift q to ℕ using h0
      rw [ofPowerSeries_apply_coeff, map_sub, sub_eq_zero,
        ← two_mul_sum_coeff_derivative_mul_pow φ hF (Nat.cast_lt.1 hq), ← map_sum, two_mul,
        two_mul, map_add]
  have h := mem_lattice_iff.1 (mul_mem_lattice (hmem (-M)) hdiff) (-1) (by omega)
  rw [PowerSeries.coe_sub, two_mul, PowerSeries.coe_add, mul_sub, mul_add, HahnSeries.coeff_sub,
    HahnSeries.coeff_add] at h
  rw [sum_residuePairing_eq]
  linear_combination -h

/-- **The Schwarzian as a sum of residues.** Six times the sum of the residue pairings of the
regular part of `φᵐ` with `φⁿ⁻ᵐ`, over `n < m < 0`, is the residue of the product of the pullback
`φⁿ⁺¹ / φ'` of the vector field `Xⁿ⁺¹ ∂` with the Schwarzian of `φ`. -/
theorem six_mul_sum_residuePairing_substAlgEquiv_single [Invertible (2 : R)] (n : ℤ) :
    6 * ∑ m ∈ Finset.Ico (n + 1) 0, _root_.LaurentSeries.residuePairing R
        (substAlgEquiv φ (single m 1) - truncLT 0 (substAlgEquiv φ (single m 1)))
        (substAlgEquiv φ (single (n - m) 1)) =
      (substFormEquiv (-1) φ (single (n + 1) 1) * φ.schwarzian).coeff (-1) := by
  obtain ⟨F, hF⟩ := (isUnit_dividedDifference φ.isUnit_coeff_one).exists_left_inv
  have he : (↑φ.derivativeUnit⁻¹ : R⸨X⸩) = (diagonal F : R⟦X⟧) := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    rw [FormalCoordinate.val_derivativeUnit,
      ← PowerSeries.coe_derivative, ← PowerSeries.coe_mul]
    simpa using congrArg (ofPowerSeries ℤ R) (congrArg diagonal hF)
  have hS : 6 * ((diagonal (∂ (∂ F)) : R⟦X⟧) : R⸨X⸩) =
      -2 * ((↑φ.derivativeUnit⁻¹ : R⸨X⸩) * φ.schwarzian) := by
    have h := congrArg (ofPowerSeries ℤ R) (six_mul_diagonal_derivative_derivative hF)
    simp only [map_mul, map_sub, map_pow, map_ofNat, PowerSeries.coe_derivative, ← he] at h
    have h2 : HahnSeries.C (3 * ⅟(2 : R)) * 2 = (3 : R⸨X⸩) := by
      rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := R)) 2, ← map_mul,
        invOf_mul_cancel_right, map_ofNat]
    rw [h, FormalCoordinate.schwarzian_eq]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    linear_combination -(↑φ.derivativeUnit⁻¹ : R⸨X⸩) ^ 3 *
      _root_.LaurentSeries.derivative R (_root_.LaurentSeries.derivative R
        (φ.toPowerSeries : R⸨X⸩)) ^ 2 * h2
  have h : HahnSeries.C (6 : R) * (substAlgEquiv φ (single (n + 1) 1) *
        ((diagonal (∂ (∂ F)) : R⟦X⟧) : R⸨X⸩)) =
      -(HahnSeries.C (2 : R) * (substFormEquiv (-1) φ (single (n + 1) 1) * φ.schwarzian)) := by
    rw [substFormEquiv_apply, zpow_neg_one, map_ofNat, map_ofNat]
    linear_combination substAlgEquiv φ (single (n + 1) 1) * hS
  replace h := congrArg (fun f : R⸨X⸩ ↦ f.coeff (-1)) h
  simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_neg, HahnSeries.coeff_smul,
    smul_eq_mul] at h
  refine (isUnit_of_invertible (2 : R)).mul_left_cancel ?_
  linear_combination 6 * two_mul_sum_residuePairing φ hF n - h

end TauCeti.LaurentSeries
