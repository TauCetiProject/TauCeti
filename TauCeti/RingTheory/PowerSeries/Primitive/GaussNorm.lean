/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Restricted
public import TauCeti.RingTheory.PowerSeries.Primitive
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Order.Filter.Cofinite.Basic

/-!
# The formal primitive and the unit Gauss norm

Using `PowerSeries.coeff_primitive`, `PowerSeries.exists_isRestricted_not_isRestricted_primitive`
exhibits a series restricted on the closed unit disc whose normalised formal primitive is not.
The input coefficient family is extended by zero using `Filter.Tendsto.extend_cofinite`.
-/

public section

open Filter
open scoped Topology

namespace PowerSeries

/-- If `1 < p` and the image of `p` in a nontrivial normed `ℚ`-algebra has norm less than one,
the series with coefficients `p ^ k` in degrees `p ^ k - 1` and zero elsewhere is restricted at
radius `1`. Its normalised formal primitive has coefficient `1` at each degree `p ^ k`, so is
not restricted there. See Besser, *Heidelberg lectures on Coleman integration*, §1.3.2. -/
theorem exists_isRestricted_not_isRestricted_primitive {K : Type*} [NormedRing K] [Nontrivial K]
    [Algebra ℚ K] {p : ℕ} (hp : 1 < p) (hpnorm : ‖(p : K)‖ < 1) :
    ∃ f : K⟦X⟧, (∀ k : ℕ, coeff (p ^ k - 1) f = (p : K) ^ k) ∧
      (∀ n : ℕ, (∀ k : ℕ, p ^ k - 1 ≠ n) → coeff n f = 0) ∧
      f.IsRestricted 1 ∧ ¬ (primitive f).IsRestricted 1 := by
  have hpow : StrictMono (fun k : ℕ ↦ p ^ k) := pow_right_strictMono₀ hp
  have hpos (k : ℕ) : 0 < p ^ k := pow_pos (zero_lt_one.trans hp) k
  let s (k : ℕ) := p ^ k - 1
  let a (k : ℕ) : K := (p : K) ^ k
  have hs : Function.Injective s := by
    intro i j hij
    apply hpow.injective
    have h : p ^ i - 1 + 1 = p ^ j - 1 + 1 := congrArg (· + 1) hij
    rwa [Nat.sub_add_cancel (hpos i), Nat.sub_add_cancel (hpos j)] at h
  let f : K⟦X⟧ := mk (Function.extend s a (fun _ ↦ 0))
  have hon (k : ℕ) : coeff (p ^ k - 1) f = (p : K) ^ k := by
    simpa only [f, coeff_mk, s, a] using hs.extend_apply a (fun _ ↦ 0) k
  have hoff (n : ℕ) (hn : ∀ k : ℕ, p ^ k - 1 ≠ n) : coeff n f = 0 := by
    simpa only [f, coeff_mk] using Function.extend_apply' a (fun _ ↦ 0) n (not_exists.mpr hn)
  have hf : f.IsRestricted 1 := by
    have ha : Tendsto a cofinite (𝓝 0) := by
      simpa only [Nat.cofinite_eq_atTop, a] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpnorm
    apply (isRestricted_iff 1 f).mpr
    simpa only [f, coeff_mk, one_pow, mul_one, norm_zero] using
      (ha.extend_cofinite s (pure_le_nhds (0 : K))).norm
  have hprim (k : ℕ) : coeff (p ^ k) (primitive f) = 1 := by
    have hk : ((p ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos k).ne'
    have hcast : (algebraMap ℚ K) ↑(p ^ k : ℕ) = (p : K) ^ k := by
      rw [map_natCast, Nat.cast_pow]
    rw [coeff_primitive, hon, ← hcast, Algebra.smul_def]
    rw [← map_mul, inv_mul_cancel₀ hk, map_one]
  refine ⟨f, hon, hoff, hf, fun hg ↦ ?_⟩
  have hlim : Tendsto (fun n ↦ ‖coeff n (primitive f)‖) atTop (𝓝 0) := by
    simpa only [one_pow, mul_one] using (isRestricted_iff' 1 (primitive f)).mp hg
  have hconst : Tendsto (fun _ : ℕ ↦ ‖(1 : K)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hprim] using hlim.comp hpow.tendsto_atTop
  exact (norm_ne_zero_iff.mpr (one_ne_zero : (1 : K) ≠ 0))
    (tendsto_nhds_unique tendsto_const_nhds hconst)

end PowerSeries
