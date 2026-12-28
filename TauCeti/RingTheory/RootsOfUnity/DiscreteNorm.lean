/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.RingTheory.RootsOfUnity.Ultrametric
public import TauCeti.RingTheory.Valuation.Discrete.AddVal

/-!
# Discrete valuation bounds for roots of unity

If `‖(p : K)‖ < 1`, the ultrametric norm identity at a primitive p-power root gives a
lower bound on the integer-normalized order of p. In particular, a discretely normed field
with p of norm less than one cannot have primitive roots of all p-power orders.

## References

* J.-P. Serre, *Local Fields* (Springer, 1979), Chapter IV, §4.
-/

open scoped NNReal WithZero

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

section DiscreteNorm

variable (K : Type*) [NormedField K] [IsUltrametricDist K]
  [(NormedField.valuation (K := K)).IsRankOneDiscrete]

/-- If `‖(p : K)‖ < 1`, a primitive p-power root of unity in a discretely normed field forces
the normalized order of p to be at least the Euler totient of the order of the root. -/
theorem totient_le_ord_discreteNormalization_of_isPrimitiveRoot (hpK : ‖(p : K)‖ < 1)
    {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ((p ^ (n + 1)).totient : ℤ) ≤
      Valuation.ord (NormedField.valuation (K := K)).discreteNormalization (p : K) := by
  set v : Valuation K ℝ≥0 := NormedField.valuation with hv_def
  set w := v.discreteNormalization
  have hp : p.Prime := Fact.out
  have he := hζ.norm'_sub_one_pow_totient_prime_pow
  have hz : ζ - 1 ≠ 0 :=
    sub_ne_zero.mpr (hζ.ne_one (Nat.one_lt_pow (Nat.succ_ne_zero n) hp.one_lt))
  have hlt : ‖ζ - 1‖ < 1 := by
    by_contra! h
    exact hpK.not_ge (he ▸ one_le_pow₀ h)
  have hv : v ((ζ - 1) ^ (p ^ (n + 1)).totient) = v (p : K) := by
    apply NNReal.eq
    simp only [hv_def, NormedField.valuation_apply, coe_nnNorm, norm_pow, he]
  have hw : w ((ζ - 1) ^ (p ^ (n + 1)).totient) = w (p : K) :=
    v.isEquiv_discreteNormalization.eq_iff.mpr hv
  have ho : Valuation.ord w ((ζ - 1) ^ (p ^ (n + 1)).totient) = Valuation.ord w (p : K) :=
    by rw [Valuation.ord_def, Valuation.ord_def, hw]
  rw [Valuation.ord_pow] at ho
  have hval : w (ζ - 1) < w 1 := by
    rw [map_one]
    exact v.discreteNormalization_lt_one_iff.mpr (by exact_mod_cast hlt)
  have hpos : 0 < Valuation.ord w (ζ - 1) := by
    rw [← Valuation.ord_one w]
    exact (Valuation.ord_lt_ord_iff_valuation_gt w (by simp) (w.ne_zero_iff.mpr hz)).mpr hval
  rw [← ho]
  have h1 : (1 : ℤ) ≤ Valuation.ord w (ζ - 1) := by omega
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _)

/-- A discretely normed field in which p has norm less than one cannot contain primitive
p-power roots of unity of every order. -/
theorem not_hasEnoughRootsOfUnity_all_prime_pow (hpK : ‖(p : K)‖ < 1) :
    ¬ ∀ n : ℕ, HasEnoughRootsOfUnity K (p ^ n) := by
  intro h
  set e := Valuation.ord (NormedField.valuation (K := K)).discreteNormalization (p : K)
    with he_def
  let n := e.toNat
  have := h (n + 1)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p ^ (n + 1))
  have hb := totient_le_ord_discreteNormalization_of_isPrimitiveRoot p K hpK hζ
  rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime)] at hb
  have hpow : n < p ^ n := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hmul : p ^ n ≤ p ^ n * (p - 1) :=
    Nat.le_mul_of_pos_right _ (by have := (Fact.out : p.Prime).two_le; omega)
  have hnat : ((n : ℕ) : ℤ) < (p ^ n * (p - 1) : ℕ) := by exact_mod_cast hpow.trans_le hmul
  rw [← he_def] at hb
  have hne : e ≤ (n : ℤ) := by dsimp [n]; omega
  omega

end DiscreteNorm

end TauCeti
