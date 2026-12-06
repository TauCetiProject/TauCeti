/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import TauCeti.RingTheory.QCalculus.Jacobi.TripleProduct
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Data.Nat.Triangle
import TauCeti.RingTheory.QCalculus.FormalProduct

/-!
# Jacobi's identity for the cube of the Euler product

For every commutative ring `R`, the cube of the Euler product `∏_{n ≥ 1} (1 - Xⁿ)` in `R⟦X⟧` is

$$\prod_{n\ge 1}(1-X^n)^3 = \sum_{m\ge 0}(-1)^m(2m+1)X^{m(m+1)/2}.$$

## Main definitions and results

* `TauCeti.jacobiCubeSeries R`: the right-hand side, defined by its coefficients over any ring.
* `TauCeti.coeff_jacobiCubeSeries_triangular`, `TauCeti.coeff_jacobiCubeSeries_eq_zero`: its
  coefficient at a triangular number `m (m + 1) / 2` is `(-1)ᵐ (2m + 1)`, and the other
  coefficients vanish (the triangular numbers are distinct, `Nat.strictMono_mul_succ_div_two`).
* `TauCeti.constantCoeff_jacobiCubeSeries`: its constant coefficient is `1`.
* `TauCeti.exists_triangular_eq_of_coeff_jacobiCubeSeries_ne_zero`: a nonzero coefficient sits at
  a triangular number `m (m + 1) / 2` with `2 m + 1 ≠ 0` in `R`.
* `TauCeti.map_jacobiCubeSeries`: ring homomorphisms preserve the series.
* `TauCeti.WithPiTopology.hasSum_jacobiCubeSeries`: the series is the sum of its terms
  `(-1)ᵐ (2m + 1) X^{m(m+1)/2}` in the coefficientwise topology.
* `TauCeti.pentagonalSeries_pow_three`: Jacobi's identity, with the Euler product written as
  Mathlib's `PowerSeries.pentagonalSeries`.

## Proof

The starting point is Tau Ceti's formal triangular Jacobi triple product
`Units.exists_hasProd_hasSum_jacobiTripleProduct_triangular`, which gives a common limit of
`∏ (1 - X^{n+1})(1 + a X^{n+1})(1 + a⁻¹ Xⁿ)` and `∑_{k ∈ ℤ} a^k X^{k(k+1)/2}`. Take `a = -1 - ε`
over the dual numbers `ℤ[ε]`, written with `dualNumberUnit`. The two products over `n` are
q-Pochhammer products (`TauCeti.hasProd_formalQPochhammerTail`,
`TauCeti.hasProd_formalQPochhammer`); the factor `n = 0` of the second is `1 + a⁻¹ = ε`, so the
product side is `ε` times a series whose reduction modulo `ε` is the cube of the Euler product
(`TauCeti.formalQPochhammerTail_one`). On the sum side, for each `m ≥ 0` the terms indexed by `m`
and `-1 - m` sum to `ε (-1)ᵐ (2m + 1) X^{m(m+1)/2}` (`dualNumberUnit_pow`). Comparing the
`ε`-components (`DualNumber.snd_eps_mul`) gives the identity over `ℤ`, and the general case
follows by mapping along `ℤ → R`.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Chapter XIX.
-/

public section

open Finset PowerSeries
open scoped DualNumber PowerSeries.WithPiTopology

namespace TauCeti

section Ring

variable (R : Type*) [Ring R]

/-- Jacobi's series `∑_{m ≥ 0} (-1)ᵐ (2m + 1) X^{m(m+1)/2}`: its coefficient at the triangular
number `m (m + 1) / 2` is `(-1)ᵐ (2m + 1)`, extended by zero to the other exponents. -/
noncomputable def jacobiCubeSeries : R⟦X⟧ :=
  PowerSeries.mk <| Function.extend (fun m : ℕ ↦ m * (m + 1) / 2)
    (fun m ↦ (-1 : R) ^ m * (2 * m + 1)) 0

variable {R}

/-- The coefficient of `jacobiCubeSeries` at the triangular number `m (m + 1) / 2` is
`(-1)ᵐ (2m + 1)`. -/
@[simp]
theorem coeff_jacobiCubeSeries_triangular (m : ℕ) :
    coeff (m * (m + 1) / 2) (jacobiCubeSeries R) = (-1) ^ m * (2 * m + 1) := by
  rw [jacobiCubeSeries, coeff_mk]
  exact Nat.strictMono_mul_succ_div_two.injective.extend_apply _ _ m

/-- The coefficients of `jacobiCubeSeries` away from the triangular numbers vanish. -/
theorem coeff_jacobiCubeSeries_eq_zero {n : ℕ} (h : ∀ m, m * (m + 1) / 2 ≠ n) :
    coeff n (jacobiCubeSeries R) = 0 := by
  rw [jacobiCubeSeries, coeff_mk, Function.extend_apply' _ _ _ fun ⟨m, hm⟩ ↦ h m hm,
    Pi.zero_apply]

/-- The constant coefficient of `jacobiCubeSeries` is `1`. -/
@[simp]
theorem constantCoeff_jacobiCubeSeries : constantCoeff (jacobiCubeSeries R) = 1 := by
  simpa using coeff_jacobiCubeSeries_triangular (R := R) 0

/-- A nonzero coefficient of `jacobiCubeSeries` sits at a triangular number `m (m + 1) / 2` whose
weight `2 m + 1` is nonzero. -/
theorem exists_triangular_eq_of_coeff_jacobiCubeSeries_ne_zero {n : ℕ}
    (h : coeff n (jacobiCubeSeries R) ≠ 0) : ∃ m, m * (m + 1) / 2 = n ∧ (2 * m + 1 : R) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, m * (m + 1) / 2 = n := by
    by_contra! hn
    exact h (coeff_jacobiCubeSeries_eq_zero hn)
  rw [coeff_jacobiCubeSeries_triangular] at h
  exact ⟨m, rfl, right_ne_zero_of_mul h⟩

/-- A ring homomorphism maps Jacobi's series to Jacobi's series. -/
@[simp]
theorem map_jacobiCubeSeries {S : Type*} [Ring S] (f : R →+* S) :
    (jacobiCubeSeries R).map f = jacobiCubeSeries S := by
  ext n
  rw [coeff_map]
  by_cases hn : ∃ m, m * (m + 1) / 2 = n
  · obtain ⟨m, rfl⟩ := hn
    simp [map_ofNat]
  · simp only [not_exists] at hn
    rw [coeff_jacobiCubeSeries_eq_zero hn, coeff_jacobiCubeSeries_eq_zero hn, map_zero]

/-- In the coefficientwise topology, Jacobi's series is the sum of its terms
`(-1)ᵐ (2m + 1) X^{m(m+1)/2}`: reindex the sum of the monomials of a series along the
triangular numbers, off which the coefficients vanish. -/
theorem WithPiTopology.hasSum_jacobiCubeSeries [TopologicalSpace R] :
    HasSum (fun m : ℕ ↦ C ((-1 : R) ^ m * (2 * m + 1)) * X ^ (m * (m + 1) / 2))
      (jacobiCubeSeries R) := by
  have h := (Nat.strictMono_mul_succ_div_two.injective.hasSum_iff fun d hd ↦ ?_).2
    (PowerSeries.hasSum_of_monomials_self (jacobiCubeSeries R))
  · simpa only [Function.comp_def, coeff_jacobiCubeSeries_triangular, monomial_eq_C_mul_X_pow]
      using h
  · rw [coeff_jacobiCubeSeries_eq_zero fun m hm ↦ hd ⟨m, hm⟩, map_zero]

end Ring

namespace JacobiCube

/-- The discrete topology on `ℤ[ε]`, used only to read infinite products coefficientwise. -/
private local instance dualTopology : TopologicalSpace ℤ[ε] := ⊥

private instance : DiscreteTopology ℤ[ε] := ⟨rfl⟩

/-- Reduction modulo `ε`. -/
private abbrev π : ℤ[ε] →+* ℤ := (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom

/-- Reduction modulo `ε` is the scalar part. -/
private theorem π_apply (x : ℤ[ε]) : π x = x.fst := rfl

/-- The unit `-1 + ε` of `ℤ[ε]`; the triple product is used at its inverse `-1 - ε`. -/
private def unit : ℤ[ε]ˣ := -dualNumberUnit (-1 : ℤ)

private theorem unit_inv : unit⁻¹ = -dualNumberUnit (1 : ℤ) := by
  rw [unit, inv_neg, dualNumberUnit_inv, neg_neg]

private theorem one_add_val_unit : 1 + (unit : ℤ[ε]) = ε := by
  rw [unit, Units.val_neg, coe_dualNumberUnit, TrivSqZeroExt.inr_neg,
    DualNumber.inr_eq_smul_eps, one_smul]
  abel

private theorem π_neg_val_unit : π (-(unit : ℤ[ε])) = 1 := by
  simp [unit, coe_dualNumberUnit]

private theorem π_neg_val_unit_inv : π (-((unit⁻¹ : ℤ[ε]ˣ) : ℤ[ε])) = 1 := by
  simp [unit_inv, coe_dualNumberUnit]

/-- The paired powers `a^m + a^{-1-m}` at `a = -1 - ε` equal `ε (-1)ᵐ (2m + 1)`. -/
private theorem val_unit_inv_pow_add_val_unit_pow (m : ℕ) :
    ((unit⁻¹ ^ m : ℤ[ε]ˣ) : ℤ[ε]) + ((unit ^ (m + 1) : ℤ[ε]ˣ) : ℤ[ε]) =
      ε * ((-1) ^ m * (2 * (m : ℤ[ε]) + 1)) := by
  rw [unit_inv, unit, neg_pow (dualNumberUnit (1 : ℤ)), neg_pow (dualNumberUnit (-1 : ℤ)),
    dualNumberUnit_pow, dualNumberUnit_pow]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    coe_dualNumberUnit, DualNumber.inr_eq_smul_eps]
  have h₂ : TrivSqZeroExt.fst (2 : ℤ[ε]) = 2 := by
    simpa using TrivSqZeroExt.fst_natCast (R := ℤ) (M := ℤ) 2
  ext
  · simp [pow_succ]
  · simp [pow_succ, h₂]
    ring

/-- `∏_{n ≥ 0} (1 + c X^{n+1})` is the q-Pochhammer tail at `-c`. -/
private theorem hasProd_one_add_C_mul_X_pow_succ (c : ℤ[ε]) :
    HasProd (fun n ↦ (1 + C c * X ^ (n + 1) : ℤ[ε]⟦X⟧)) (formalQPochhammerTail (-c)) := by
  simpa [sub_eq_add_neg] using hasProd_formalQPochhammerTail (-c)

/-- The product side of the triple product at `a = unit⁻¹` is `ε` times a product of three
q-Pochhammer products. -/
private theorem eq_of_hasProd {G : ℤ[ε]⟦X⟧}
    (hprod : HasProd (fun n ↦ (1 - X ^ (n + 1)) * (1 + C ((unit⁻¹ : ℤ[ε]ˣ) : ℤ[ε]) * X ^ (n + 1)) *
      (1 + C ((unit⁻¹⁻¹ : ℤ[ε]ˣ) : ℤ[ε]) * X ^ n)) G) :
    G = C ε * (pentagonalSeries ℤ[ε] * formalQPochhammerTail (-((unit⁻¹ : ℤ[ε]ˣ) : ℤ[ε])) *
      formalQPochhammerTail (-(unit : ℤ[ε]))) := by
  rw [inv_inv] at hprod
  -- The last product includes its factor `n = 0`, which is `1 + unit = ε`.
  have hlast : HasProd (fun n ↦ (1 + C (unit : ℤ[ε]) * X ^ n : ℤ[ε]⟦X⟧))
      (C ε * formalQPochhammerTail (-(unit : ℤ[ε]))) := by
    have h := hasProd_formalQPochhammer (-(unit : ℤ[ε]))
    rw [formalQPochhammer_eq_one_sub_C_mul_formalQPochhammerTail, map_neg, sub_neg_eq_add,
      ← map_one C, ← map_add, one_add_val_unit] at h
    simpa [sub_eq_add_neg] using h
  rw [hprod.unique (((WithPiTopology.hasProd_one_sub_X_pow ℤ[ε]).mul
    (hasProd_one_add_C_mul_X_pow_succ _)).mul hlast)]
  ring

/-- The sum terms `k = m` and `k = -1 - m` of the triple product at `a = unit⁻¹` pair to `ε` times
the `m`th term of Jacobi's series. -/
private theorem term_add_term (m : ℕ) :
    C ((unit⁻¹ ^ (m : ℤ) : ℤ[ε]ˣ) : ℤ[ε]) * X ^ (((m : ℤ) * (m + 1) / 2).toNat) +
        C ((unit⁻¹ ^ (-((m : ℤ) + 1)) : ℤ[ε]ˣ) : ℤ[ε]) *
          X ^ ((-((m : ℤ) + 1) * (-((m : ℤ) + 1) + 1) / 2).toNat) =
      C ε * (C ((-1 : ℤ[ε]) ^ m * (2 * m + 1)) * X ^ (m * (m + 1) / 2)) := by
  -- the exponent of the term `m`, cast from `ℤ` to `ℕ`
  have he₁ : ((m : ℤ) * (m + 1) / 2).toNat = m * (m + 1) / 2 := by
    rw [← Int.toNat_natCast (m * (m + 1) / 2), Int.natCast_ediv, Nat.cast_mul, Nat.cast_succ,
      Nat.cast_ofNat]
  -- the exponents of the terms `m` and `-1 - m` agree
  have hsymm : -((m : ℤ) + 1) * (-((m : ℤ) + 1) + 1) = (m : ℤ) * (m + 1) := by ring
  have he₂ : (-((m : ℤ) + 1) * (-((m : ℤ) + 1) + 1) / 2).toNat = m * (m + 1) / 2 := by
    rw [hsymm, he₁]
  have hpow : (unit⁻¹ ^ (-((m : ℤ) + 1)) : ℤ[ε]ˣ) = unit ^ (m + 1) := by
    rw [zpow_neg, inv_zpow, inv_inv, ← Nat.cast_succ, zpow_natCast]
  rw [he₁, he₂, hpow, zpow_natCast, ← add_mul, ← map_add, val_unit_inv_pow_add_val_unit_pow,
    map_mul C ε, mul_assoc]

/-- The sum side of the triple product at `a = unit⁻¹` is `ε` times Jacobi's series. -/
private theorem eq_of_hasSum {G : ℤ[ε]⟦X⟧}
    (hsum : HasSum (fun k : ℤ ↦ C ((unit⁻¹ ^ k : ℤ[ε]ˣ) : ℤ[ε]) * X ^ ((k * (k + 1) / 2).toNat))
      G) :
    G = C ε * jacobiCubeSeries ℤ[ε] := by
  refine hsum.nat_add_neg_add_one.unique ?_
  simpa only [term_add_term] using
    (WithPiTopology.hasSum_jacobiCubeSeries (R := ℤ[ε])).mul_left (C ε)

/-- The `ε`-components of the coefficients of `ε Y` are the coefficients of `Y` modulo `ε`. -/
private theorem snd_coeff_C_eps_mul (Y : ℤ[ε]⟦X⟧) (n : ℕ) :
    (coeff n (C ε * Y)).snd = coeff n (Y.map π) := by
  rw [coeff_C_mul, DualNumber.snd_eps_mul, coeff_map, π_apply]

/-- **Jacobi's identity** in `ℤ⟦X⟧`. -/
private theorem pentagonalSeries_pow_three_int : pentagonalSeries ℤ ^ 3 = jacobiCubeSeries ℤ := by
  obtain ⟨G, hprod, hsum⟩ := (unit⁻¹).exists_hasProd_hasSum_jacobiTripleProduct_triangular
  have hG := (eq_of_hasProd hprod).symm.trans (eq_of_hasSum hsum)
  ext n
  have h := congrArg (fun F ↦ (coeff n F).snd) hG
  simp only [snd_coeff_C_eps_mul, map_mul, map_pentagonalSeries, map_formalQPochhammerTail,
    π_neg_val_unit, π_neg_val_unit_inv, formalQPochhammerTail_one, map_jacobiCubeSeries] at h
  rwa [pow_three']

end JacobiCube

variable (R : Type*) [CommRing R]

/-- **Jacobi's identity**: over every commutative ring, the cube of the Euler product
`∏_{n ≥ 1} (1 - Xⁿ)` is `∑_{m ≥ 0} (-1)ᵐ (2m + 1) X^{m(m+1)/2}`. -/
theorem pentagonalSeries_pow_three : pentagonalSeries R ^ 3 = jacobiCubeSeries R := by
  rw [← map_pentagonalSeries (Int.castRingHom R), ← map_pow,
    JacobiCube.pentagonalSeries_pow_three_int, map_jacobiCubeSeries]

end TauCeti
