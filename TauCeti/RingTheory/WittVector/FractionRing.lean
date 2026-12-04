/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Isocrystal

/-!
# Frobenius on the fraction field of the Witt vectors

Let `k` be a perfect domain of characteristic `p`, and let `K(p, k)` be the fraction field of the
Witt vectors `W(k)` (which is `W(k)[1/p]` when `k` is a field), with the Frobenius `φ(p, k)`
extended from `W(k)`. The Frobenius preserves the `p`-adic valuation, so the equation
`φ(a) p ^ n = a` with `n ≥ 1` has no solution `a ≠ 0`. This is the input needed to show that a
monodromy operator `N` with `N Φ = p Φ N` on a finite-dimensional isocrystal is nilpotent.

When `k` is a field, `W(k)` is a discrete valuation ring with uniformizer `p`, and its valuation
`v` on `K(p, k)` is a rank-one discrete valuation with uniformizer `p` that the Frobenius
preserves. These are the hypotheses under which the Newton slopes of a semilinear map are
unique and form a Newton vector (`TauCeti.RingTheory.Isocrystal.DecentBasis`).

## Main results

* `WittVector.FractionRing.frobenius_algebraMap`: `φ(p, k)` extends the Witt vector Frobenius.
* `WittVector.FractionRing.eq_zero_of_frobenius_mul_p_pow_eq`: in `K(p, k)`,
  `φ(a) p ^ n = a` with `n ≥ 1` forces `a = 0`.
* `WittVector.FractionRing.valuation_frobenius`: for a perfect field `k`, the Frobenius
  preserves the valuation of `K(p, k)` attached to the discrete valuation ring `W(k)`.
* `WittVector.FractionRing.isUniformizer_natCast`: `p` is a uniformizer of this valuation.
-/

public section

open scoped Isocrystal

namespace WittVector.FractionRing

section Domain

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p]

omit [IsDomain k] in
/-- The Frobenius `φ(p, k)` of `K(p, k)` extends the Frobenius of the Witt vectors `W(k)`. -/
theorem frobenius_algebraMap (a : WittVector p k) :
    φ(p, k) (algebraMap (WittVector p k) K(p, k) a) =
      algebraMap (WittVector p k) K(p, k) (WittVector.frobenius a) := by
  -- `φ(p, k)` is the ring map underlying the extension of `frobeniusEquiv p k` to `K(p, k)`.
  simp [FractionRing.frobeniusRingHom, FractionRing.frobenius]

/-- In the fraction field `K(p, k)` of the Witt vectors `W(k)` of a perfect domain `k` of
characteristic `p` (which is `W(k)[1/p]` when `k` is a field), the equation `φ(a) p ^ n = a` with
`n ≥ 1` only has the solution `a = 0`. -/
theorem eq_zero_of_frobenius_mul_p_pow_eq {a : K(p, k)} {n : ℕ} (hn : n ≠ 0)
    (ha : φ(p, k) a * (p : K(p, k)) ^ n = a) : a = 0 := by
  by_contra ha0
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) a
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at ha0
  have hinj := IsFractionRing.injective (WittVector p k) K(p, k)
  have hAy : algebraMap (WittVector p k) K(p, k) y ≠ 0 := by simpa using hinj.ne hy0
  have hAFy : algebraMap (WittVector p k) K(p, k) (WittVector.frobenius y) ≠ 0 := by
    have : WittVector.frobenius y ≠ 0 := by simpa using (frobenius_bijective p k).injective.ne hy0
    simpa using hinj.ne this
  -- Clear denominators: `F(x) p ^ n y = x F(y)` in `W(k)`.
  have hW :
      WittVector.frobenius x * (p : WittVector p k) ^ n * y = x * WittVector.frobenius y := by
    apply hinj
    rw [map_div₀, frobenius_algebraMap, frobenius_algebraMap] at ha
    simp only [map_mul, map_pow, map_natCast]
    field_simp at ha
    linear_combination ha
  -- Write `x = p ^ m u` and `y = p ^ l w` with `u, w` of nonzero constant coefficient; after
  -- cancelling `p ^ (m + l)`, the constant coefficients give `0 = u₀ w₀ ^ p`.
  obtain ⟨m, u, hu, rfl⟩ := exists_eq_pow_p_mul x hx0
  obtain ⟨l, w, hw, rfl⟩ := exists_eq_pow_p_mul y hy0
  simp only [map_mul, map_pow, map_natCast] at hW
  have hcancel :
      WittVector.frobenius u * (p : WittVector p k) ^ n * w = u * WittVector.frobenius w := by
    apply mul_left_cancel₀ (pow_ne_zero (m + l) (WittVector.p_ne_zero p k))
    linear_combination hW
  have h0 := congrArg WittVector.constantCoeff hcancel
  simp only [map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn, mul_zero, zero_mul,
    WittVector.constantCoeff_apply, coeff_frobenius_charP] at h0
  exact mul_ne_zero hu (pow_ne_zero _ hw) h0.symm

end Domain

/-! ### The `p`-adic valuation -/

section Valuation

open IsDedekindDomain.HeightOneSpectrum

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- The height-one prime `IsDiscreteValuationRing.maximalIdeal W(k)` defining the valuation is the
maximal ideal of the local ring `W(k)`; this holds by definition of the former. -/
private theorem maximalIdeal_asIdeal :
    (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).asIdeal =
      IsLocalRing.maximalIdeal (WittVector p k) :=
  rfl

/-- The Witt vector Frobenius preserves the valuation of `W(k)`, read in `K(p, k)`. -/
private theorem valuation_algebraMap_frobenius (a : WittVector p k) :
    (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
        (algebraMap (WittVector p k) K(p, k) (WittVector.frobenius a)) =
      (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
        (algebraMap (WittVector p k) K(p, k) a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
    (WittVector.irreducible p)
  have hu (w : WittVector p k) (hw : IsUnit w) :
      (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
        (algebraMap (WittVector p k) K(p, k) w) = 1 := by
    rw [valuation_of_algebraMap, intValuation_eq_one_iff, maximalIdeal_asIdeal]
    exact IsLocalRing.notMem_maximalIdeal.2 hw
  simp only [map_mul, map_pow, map_natCast, hu _ u.isUnit, hu _ (u.isUnit.map _)]

/-- For a perfect field `k`, the Frobenius `φ(p, k)` preserves the valuation of `K(p, k)` attached
to the discrete valuation ring `W(k)`. -/
theorem valuation_frobenius (x : K(p, k)) :
    (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k) (φ(p, k) x) =
      (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k) x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) x
  rw [map_div₀, map_div₀, map_div₀, frobenius_algebraMap, frobenius_algebraMap,
    valuation_algebraMap_frobenius, valuation_algebraMap_frobenius]

/-- For a perfect field `k`, `p` is a uniformizer of the valuation of `K(p, k)` attached to the
discrete valuation ring `W(k)`. -/
theorem isUniformizer_natCast :
    ((IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)).IsUniformizer
      (p : K(p, k)) := by
  have hp := WittVector.irreducible p (k := k)
  have hv : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
      (p : K(p, k)) = WithZero.exp (-1) := by
    rw [← map_natCast (algebraMap (WittVector p k) K(p, k)), valuation_of_algebraMap,
      intValuation_singleton _ hp.ne_zero ((maximalIdeal_asIdeal p k).trans hp.maximalIdeal_eq)]
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range ⟨_, hv⟩, Units.val_mk0, hv]

end Valuation

end WittVector.FractionRing
