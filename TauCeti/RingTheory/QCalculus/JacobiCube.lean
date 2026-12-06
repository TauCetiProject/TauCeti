/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import TauCeti.RingTheory.QCalculus.JacobiTripleProduct
import Mathlib.Tactic.LinearCombination

/-!
# Jacobi's identity for the cube of the Euler product

For every commutative ring `R`, the cube of the Euler product `∏_{n ≥ 1} (1 - Xⁿ)` in `R⟦X⟧` is

$$\prod_{n\ge 1}(1-X^n)^3 = \sum_{m\ge 0}(-1)^m(2m+1)X^{m(m+1)/2}.$$

## Main definitions and results

* `TauCeti.jacobiCubeSeries R`: the right-hand side, defined by its coefficients.
* `TauCeti.pentagonalSeries_pow_three`: Jacobi's identity, with the Euler product written as
  Mathlib's `PowerSeries.pentagonalSeries`.
* `TauCeti.exists_of_coeff_jacobiCubeSeries_ne_zero`: a nonzero coefficient sits at a triangular
  number `m (m + 1) / 2` with `2 m + 1 ≠ 0` in `R`.

## Proof

The identity is the triangular Jacobi triple product
`∏ (1 - X^{n+1})(1 + a X^{n+1})(1 + a⁻¹ Xⁿ) = ∑_{k ∈ ℤ} a^k X^{k(k+1)/2}` at `a⁻¹ = -1 + ε` over
the dual numbers `ℤ[ε]`. The factor `n = 0` contributes `1 + a⁻¹ = ε`, so the product is `ε` times a
series whose reduction modulo `ε` is the cube of the Euler product, and the terms `k` and `-1 - k`
of the sum pair to `ε (-1)^k (2k + 1)`. Comparing the `ε`-components gives the identity over `ℤ`,
and the general case follows by mapping along `ℤ → R`.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Chapter XIX.
-/

public section

open Finset PowerSeries
open scoped DualNumber PowerSeries.WithPiTopology

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- Jacobi's series `∑_{m ≥ 0} (-1)ᵐ (2m + 1) X^{m(m+1)/2}`, given coefficientwise: the
coefficient of `Xⁿ` is the sum of `(-1)ᵐ (2m + 1)` over the `m ≤ n` with `m (m + 1) / 2 = n`. -/
noncomputable def jacobiCubeSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ m ∈ range (n + 1),
    if m * (m + 1) / 2 = n then (-1 : R) ^ m * (2 * m + 1) else 0

variable {R}

/-- A nonzero coefficient of `jacobiCubeSeries` sits at a triangular number `m (m + 1) / 2` whose
weight `2 m + 1` is nonzero. -/
theorem exists_of_coeff_jacobiCubeSeries_ne_zero {n : ℕ}
    (h : coeff n (jacobiCubeSeries R) ≠ 0) : ∃ m, m * (m + 1) / 2 = n ∧ (2 * m + 1 : R) ≠ 0 := by
  simp only [jacobiCubeSeries, coeff_mk] at h
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at hm with hmn
  · exact ⟨m, hmn, right_ne_zero_of_mul hm⟩
  · exact absurd rfl hm

namespace JacobiCube

private theorem tendsto_order_C_mul_X_pow_succ (c : R) :
    Filter.Tendsto (fun n : ℕ ↦ (C c * (X : R⟦X⟧) ^ (n + 1)).order) Filter.atTop (nhds ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.2 fun m ↦ Filter.eventually_atTop.2 ⟨m, ?_⟩
  intro n hn
  refine lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) (nat_le_order _ _ fun i hi ↦ ?_)
  simp [show i ≠ n + 1 by omega]


/-- The discrete topology on `ℤ[ε]`, used only to read infinite products coefficientwise. -/
private local instance dualTopology : TopologicalSpace ℤ[ε] := ⊥

private instance : DiscreteTopology ℤ[ε] := ⟨rfl⟩

/-- The unit `-1 + ε` of `ℤ[ε]`, with inverse `-1 - ε`. -/
private def unit : ℤ[ε]ˣ :=
  ⟨-1 + ε, -1 - ε, by linear_combination (-1 : ℤ[ε]) * DualNumber.eps_mul_eps (R := ℤ),
    by linear_combination (-1 : ℤ[ε]) * DualNumber.eps_mul_eps (R := ℤ)⟩

private theorem one_add_mul_eps_pow (c : ℤ) (m : ℕ) :
    (1 + (c : ℤ[ε]) * ε) ^ m = 1 + ((m * c : ℤ) : ℤ[ε]) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((m : ℤ[ε]) * c * c) * DualNumber.eps_mul_eps (R := ℤ)

/-- The paired powers `a^m + a^{-1-m}` at `a = -1 - ε` equal `ε (-1)ᵐ (2m + 1)`. -/
private theorem unit_inv_pow_add_unit_pow (m : ℕ) :
    ((unit⁻¹ : ℤ[ε]ˣ) : ℤ[ε]) ^ m + (unit : ℤ[ε]) ^ (m + 1) =
      ε * (((-1 : ℤ) ^ m * (2 * m + 1) : ℤ) : ℤ[ε]) := by
  have h1 : ((unit⁻¹ : ℤ[ε]ˣ) : ℤ[ε]) = -(1 + ((1 : ℤ) : ℤ[ε]) * ε) := by
    change -1 - ε = _
    push_cast
    ring
  have h2 : (unit : ℤ[ε]) = -(1 + ((-1 : ℤ) : ℤ[ε]) * ε) := by
    change -1 + ε = _
    push_cast
    ring
  rw [h1, h2, neg_pow, neg_pow (1 + _), one_add_mul_eps_pow, one_add_mul_eps_pow]
  push_cast
  ring

/-- Multiplication by `ε` only sees a series modulo `ε`. -/
private theorem C_eps_mul_eq (Y : ℤ[ε]⟦X⟧) :
    C ε * Y = C ε * (Y.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom).map (Int.castRingHom ℤ[ε]) := by
  ext n : 1
  simp only [coeff_C_mul, coeff_map]
  ext <;> simp

/-- The product side of the triple product at `a = unit⁻¹` is `ε` times the cube of the Euler
product. -/
private theorem eq_of_hasProd {G : ℤ[ε]⟦X⟧}
    (hprod : HasProd (fun n ↦ (1 - X ^ (n + 1)) * (1 + C ((unit⁻¹ : ℤ[ε]ˣ) : ℤ[ε]) * X ^ (n + 1)) *
      (1 + C ((unit⁻¹⁻¹ : ℤ[ε]ˣ) : ℤ[ε]) * X ^ n)) G) :
    G = C ε * (pentagonalSeries ℤ ^ 3).map (Int.castRingHom ℤ[ε]) := by
  obtain ⟨π, hπ⟩ : ∃ π : ℤ[ε] →+* ℤ, π = (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom := ⟨_, rfl⟩
  have hmul (c : ℤ[ε]) := WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top _
    (tendsto_order_C_mul_X_pow_succ c)
  have hE (c : ℤ[ε]) (hc : π c = -1) :
      (∏' n, (1 + C c * X ^ (n + 1) : ℤ[ε]⟦X⟧)).map π = pentagonalSeries ℤ := by
    refine ((hmul c).hasProd.map (PowerSeries.map π)
      (WithPiTopology.continuous_map continuous_of_discreteTopology)).unique ?_
    convert WithPiTopology.hasProd_one_sub_X_pow ℤ using 2 with n
    simp [hc, sub_eq_add_neg]
  have hB : HasProd (fun n ↦ (1 + C (unit : ℤ[ε]) * X ^ n : ℤ[ε]⟦X⟧))
      (C ε * ∏' n, (1 + C (unit : ℤ[ε]) * X ^ (n + 1))) := by
    have h := HasProd.prod_range_mul (f := fun n ↦ (1 + C (unit : ℤ[ε]) * X ^ n : ℤ[ε]⟦X⟧)) (k := 1)
      (hmul _).hasProd
    simp only [range_one, prod_singleton, pow_zero, mul_one] at h
    convert h using 2
    rw [← map_one C, ← map_add]
    congr 1
  rw [inv_inv] at hprod
  rw [hprod.unique (((WithPiTopology.hasProd_one_sub_X_pow ℤ[ε]).mul (hmul _).hasProd).mul hB),
    show ∀ a b c : ℤ[ε]⟦X⟧, a * b * (C ε * c) = C ε * (a * b * c) from fun _ _ _ ↦ by ring,
    C_eps_mul_eq, ← hπ]
  simp only [map_mul]
  rw [hE _ (by subst hπ; simp [unit]), hE _ (by subst hπ; simp [unit]),
    map_pentagonalSeries, map_pow]
  ring

private theorem hasSum_jacobiCubeSeries :
    HasSum (fun m : ℕ ↦ C ((-1 : ℤ) ^ m * (2 * m + 1)) * X ^ (m * (m + 1) / 2))
      (jacobiCubeSeries ℤ) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  simp only [coeff_C_mul_X_pow, jacobiCubeSeries, coeff_mk, eq_comm (a := n)]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ite_eq_right_iff.2 fun h ↦ absurd ?_ hm
  have : m * 2 ≤ m * (m + 1) := by
    rcases m with _ | m
    · simp
    · exact Nat.mul_le_mul_left _ (by omega)
  have := (Nat.le_div_iff_mul_le two_pos).2 this
  rw [mem_range]
  omega

private theorem toNat_triangular (k : ℤ) (m : ℕ) (hk : k * (k + 1) = ((m * (m + 1) : ℕ) : ℤ)) :
    (k * (k + 1) / 2).toNat = m * (m + 1) / 2 := by
  rw [hk]
  omega

/-- The sum side of the triple product at `a = unit⁻¹` is `ε` times Jacobi's series. -/
private theorem eq_of_hasSum {G : ℤ[ε]⟦X⟧}
    (hsum : HasSum (fun k : ℤ ↦ C ((unit⁻¹ ^ k : ℤ[ε]ˣ) : ℤ[ε]) * X ^ ((k * (k + 1) / 2).toNat))
      G) :
    G = C ε * (jacobiCubeSeries ℤ).map (Int.castRingHom ℤ[ε]) := by
  refine hsum.nat_add_neg_add_one.unique ?_
  convert (hasSum_jacobiCubeSeries.map (PowerSeries.map (Int.castRingHom ℤ[ε]))
    (WithPiTopology.continuous_map continuous_of_discreteTopology)).mul_left (C ε) using 1
  funext m
  have e : (unit⁻¹ ^ (-((m : ℤ) + 1)) : ℤ[ε]ˣ) = unit ^ (m + 1) := by
    rw [inv_zpow', neg_neg, ← zpow_natCast]
    push_cast
    rfl
  simp only [Function.comp_apply, e, zpow_natCast, Units.val_pow_eq_pow_val, map_mul, map_C,
    map_pow, map_X, toNat_triangular (m : ℤ) m (by push_cast; ring),
    toNat_triangular (-((m : ℤ) + 1)) m (by push_cast; ring)]
  rw [← add_mul, ← map_pow, ← map_pow, ← map_add, unit_inv_pow_add_unit_pow]
  simp [mul_assoc]

/-- **Jacobi's identity** in `ℤ⟦X⟧`. -/
theorem pentagonalSeries_pow_three_int : pentagonalSeries ℤ ^ 3 = jacobiCubeSeries ℤ := by
  obtain ⟨G, hprod, hsum⟩ := (unit⁻¹).exists_hasProd_hasSum_jacobiTripleProduct_triangular
  ext n
  have h := congrArg (fun F ↦ TrivSqZeroExt.snd (coeff n F))
    ((eq_of_hasProd hprod).symm.trans (eq_of_hasSum hsum))
  simpa [coeff_C_mul, -map_pentagonalSeries, -map_pow] using h

end JacobiCube

variable (R) in
/-- **Jacobi's identity**: over every commutative ring, the cube of the Euler product
`∏_{n ≥ 1} (1 - Xⁿ)` is `∑_{m ≥ 0} (-1)ᵐ (2m + 1) X^{m(m+1)/2}`. -/
theorem pentagonalSeries_pow_three : pentagonalSeries R ^ 3 = jacobiCubeSeries R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) JacobiCube.pentagonalSeries_pow_three_int
  rw [map_pow, map_pentagonalSeries] at h
  rw [h]
  ext n
  simp [jacobiCubeSeries, apply_ite]

end TauCeti
