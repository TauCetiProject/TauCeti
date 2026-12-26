/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.FormalProduct
public import TauCeti.RingTheory.QCalculus.Jacobi.TripleProduct

/-!
# Jacobi's triple product in q-Pochhammer form

For a commutative ring `R` and a unit `u : Rˣ`, Jacobi's triple product identity reads

$$(X;X)_\infty\,(uX;X)_\infty\,(u^{-1};X)_\infty = \sum_{k\in\mathbb Z}(-u)^k X^{k(k+1)/2}$$

in `R⟦X⟧`, where `(uX; X)_∞` is the positive tail `TauCeti.formalQPochhammerTail u` and
`(u⁻¹; X)_∞` is the full product `TauCeti.formalQPochhammer u⁻¹`, which keeps its factor
`1 - u⁻¹`. The exponent `k (k + 1) / 2` takes each triangular value `m (m + 1) / 2` exactly at
`k = m` and `k = -1 - m`, and these two terms add up to
`((-u) ^ m) (1 - u ^ (-(2 m + 1)))`. Hence the coefficient of `X ^ (m (m + 1) / 2)` vanishes as
soon as `u ^ (2 m + 1) = 1`. At a root of unity `u` this kills whole residue classes of
exponents, which is the input of the vanishing crank dissections.

## Main results

* `Units.hasSum_pentagonalSeries_mul_formalQPochhammerTail_mul_formalQPochhammer`: the
  identity above, as a sum in the coefficientwise topology for every topology on `R`.
* `Units.coeff_pentagonalSeries_mul_formalQPochhammerTail_mul_formalQPochhammer_eq_zero`: the
  coefficient of `X ^ n` vanishes if `u ^ (2 m + 1) = 1` whenever `m (m + 1) / 2 = n`.
* `Units.exists_triangular_eq_of_coeff_jacobiTripleProduct_triangular_ne_zero`: the same fact in
  support form: a nonzero coefficient of `X ^ n` sits at `n = m (m + 1) / 2` for some `m` with
  `u ^ (2 m + 1) ≠ 1`.

The identity is the triangular form `Units.exists_hasProd_hasSum_jacobiTripleProduct_triangular`
of the formal triple product at the parameter `-u`.

## Reference

* F. G. Garvan, *New combinatorial interpretations of Ramanujan's partition congruences mod 5, 7
  and 11*, Trans. Amer. Math. Soc. 305 (1988), 47–77, (2.1) and §§3–5.
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Units

open TauCeti

variable {R : Type*} [CommRing R]

/-- **Jacobi's triple product in q-Pochhammer form**: for a unit `u`,
`(X; X)_∞ (u X; X)_∞ (u⁻¹; X)_∞ = ∑_{k ∈ ℤ} (-u) ^ k X ^ (k (k + 1) / 2)` in the coefficientwise
topology, for every topology on `R`. -/
theorem hasSum_pentagonalSeries_mul_formalQPochhammerTail_mul_formalQPochhammer
    [TopologicalSpace R] (u : Rˣ) :
    HasSum (fun k : ℤ ↦ C (↑((-u) ^ k) : R) * X ^ ((k * (k + 1) / 2).toNat))
      (pentagonalSeries R * formalQPochhammerTail (u : R) * formalQPochhammer (↑u⁻¹ : R)) := by
  apply WithPiTopology.hasSum_of_hasSum_bot
  -- Introduce the goal's discrete topology `⊥` on `R` as the local instance.
  intro _
  have : DiscreteTopology R := discreteTopology_bot R
  obtain ⟨G, hprod, hsum⟩ := (-u).exists_hasProd_hasSum_jacobiTripleProduct_triangular
  have h := ((WithPiTopology.hasProd_one_sub_X_pow R).mul
    (hasProd_formalQPochhammerTail (u : R))).mul (hasProd_formalQPochhammer (↑u⁻¹ : R))
  rw [_root_.inv_neg] at hprod
  simp only [Units.val_neg, map_neg, neg_mul, ← sub_eq_add_neg] at hprod
  rwa [hprod.unique h] at hsum

/-- At `u ^ (2 m + 1) = 1` the two terms `k = m` and `k = -1 - m` of Jacobi's series cancel. -/
private theorem val_neg_zpow_add_val_neg_zpow_eq_zero (u : Rˣ) {m : ℕ}
    (hu : u ^ (2 * m + 1) = 1) :
    (↑((-u) ^ (m : ℤ)) : R) + ↑((-u) ^ (-((m : ℤ) + 1))) = 0 := by
  have h : (-u) ^ (m : ℤ) * (-u) ^ ((m : ℤ) + 1) = -1 := by
    rw [← zpow_add, show (m : ℤ) + ((m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, Odd.neg_pow ⟨m, rfl⟩, hu]
  have h' : (-u) ^ (-((m : ℤ) + 1)) = -((-u) ^ (m : ℤ)) := by
    rw [zpow_neg, _root_.inv_eq_iff_mul_eq_one, mul_neg, mul_comm, h, neg_neg]
  rw [h', Units.val_neg, add_neg_cancel]

/-- **Vanishing coefficients of Jacobi's series.** The coefficient of `X ^ n` in
`(X; X)_∞ (u X; X)_∞ (u⁻¹; X)_∞` is `0` when `u ^ (2 m + 1) = 1` for every `m` with
`m (m + 1) / 2 = n`; in particular it is `0` when `n` is not a triangular number. -/
theorem coeff_pentagonalSeries_mul_formalQPochhammerTail_mul_formalQPochhammer_eq_zero
    (u : Rˣ) {n : ℕ} (h : ∀ m : ℕ, m * (m + 1) / 2 = n → u ^ (2 * m + 1) = 1) :
    coeff n (pentagonalSeries R * formalQPochhammerTail (u : R) *
      formalQPochhammer (↑u⁻¹ : R)) = 0 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hs := ((hasSum_pentagonalSeries_mul_formalQPochhammerTail_mul_formalQPochhammer
    u).nat_add_neg_add_one).map (coeff n) (WithPiTopology.continuous_coeff R n)
  refine hs.unique (hasSum_zero.congr_fun fun m ↦ ?_)
  -- Both terms of the pair `k = m`, `k = -1 - m` sit at the exponent `m (m + 1) / 2`.
  have he₁ : ((m : ℤ) * (m + 1) / 2).toNat = m * (m + 1) / 2 := by
    rw [← Int.toNat_natCast (m * (m + 1) / 2), Int.natCast_ediv, Nat.cast_mul, Nat.cast_succ,
      Nat.cast_ofNat]
  have he₂ : (-((m : ℤ) + 1) * (-((m : ℤ) + 1) + 1) / 2).toNat = m * (m + 1) / 2 := by
    rw [show -((m : ℤ) + 1) * (-((m : ℤ) + 1) + 1) = (m : ℤ) * (m + 1) by ring, he₁]
  simp only [Function.comp_apply, he₁, he₂, ← add_mul, ← map_add, coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [val_neg_zpow_add_val_neg_zpow_eq_zero u (h m hn.symm)]
  · rfl

/-- **Support of Jacobi's series.** A nonzero coefficient of the triangular triple product
`(X; X)_∞ (u X; X)_∞ (u⁻¹; X)_∞` sits at a triangular number `m (m + 1) / 2` with
`u ^ (2 m + 1) ≠ 1`. -/
theorem exists_triangular_eq_of_coeff_jacobiTripleProduct_triangular_ne_zero (u : Rˣ) {n : ℕ}
    (hn : coeff n (pentagonalSeries R * formalQPochhammerTail (u : R) *
      formalQPochhammer (↑u⁻¹ : R)) ≠ 0) :
    ∃ m, m * (m + 1) / 2 = n ∧ u ^ (2 * m + 1) ≠ 1 := by
  by_contra! h
  exact hn (u.coeff_pentagonalSeries_mul_formalQPochhammerTail_mul_formalQPochhammer_eq_zero h)

end Units
