/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.AdicCompletion.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Derivative

/-!
# Cyclotomic algebras over the `p`-adic completions of a ring

Let `R` be a ring that is torsion-free as a `ℤ`-module, and let `ζ_m` be the root of the cyclotomic
polynomial `Φ_m` in `R[X]/(Φ_m)`. A power series over `R[X]/(Φ_m)` in the variable `x = q - ζ_m` can
be tested for divisibility by `Φ_d(q) = Φ_d(ζ_m + x)` over the `p`-adic completions of `R`, for all
primes `p`. For `d ≠ m` the constant term `Φ_d(ζ_m)` divides the nonzero integer
`TauCeti.cycloAdjIndex d m`, since `Φ_d` and `Φ_m` generate an ideal containing it. For `d = m`
the series `Φ_m(ζ_m + x)` is `x` times a series with constant term `Φ_m'(ζ_m)`, which divides `m`;
this needs that the series to be divided vanishes at `q = ζ_m`. In both cases divisibility by a
series whose constant term divides a nonzero integer can be tested there
(`AdjoinRoot.dvd_of_forall_adicCompletion`).

## Main results

* `AdjoinRoot.taylor_root_cyclotomic_dvd_of_forall_adicCompletion`: the criterion for divisibility
  by `Φ_d(q)`.
* `AdjoinRoot.X_add_C_root_cyclotomic_sub_one_dvd_of_forall_adicCompletion`: its case `d = 1`,
  divisibility by `q - 1`.
-/

public section

open Polynomial

/-- The value of `Φ_d` at the root of `Φ_m` in `R[X]/(Φ_m)` is the class of `Φ_d`. -/
private theorem eval_root_adjoinRoot_cyclotomic {R : Type*} [CommRing R] (d m : ℕ) :
    (cyclotomic d (AdjoinRoot (cyclotomic m R))).eval (AdjoinRoot.root _) =
      AdjoinRoot.mk _ (cyclotomic d R) := by
  rw [← AdjoinRoot.aeval_eq, aeval_def, eval₂_eq_eval_map, map_cyclotomic]

/-- The value of `Φ_d` at the root of `Φ_m` in `R[X]/(Φ_m)` divides the integer
`TauCeti.cycloAdjIndex d m`. -/
private theorem eval_root_adjoinRoot_cyclotomic_dvd {R : Type*} [CommRing R] (d m : ℕ) :
    (cyclotomic d (AdjoinRoot (cyclotomic m R))).eval (AdjoinRoot.root _) ∣
      (TauCeti.cycloAdjIndex d m : AdjoinRoot (cyclotomic m R)) := by
  obtain ⟨a, b, hab⟩ :=
    Ideal.mem_span_pair.1 (TauCeti.natCast_cycloAdjIndex_mem_span_cyclotomic (R := R) d m)
  refine ⟨AdjoinRoot.mk _ a, ?_⟩
  rw [eval_root_adjoinRoot_cyclotomic, ← map_natCast (AdjoinRoot.mk (cyclotomic m R)), ← hab,
    map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, mul_comm]

/-- **Divisibility by `Φ_d(q)` is local.** Let `R` be torsion-free as a `ℤ`-module. A power series
over `R[X]/(Φ_m)` in the variable `q - ζ_m`, which vanishes at `q = ζ_m` if `d = m`, is divisible
by `Φ_d(q) = Φ_d(ζ_m + (q - ζ_m))` as soon as its image over the `p`-adic completion of `R` is, for
every prime `p`. -/
theorem AdjoinRoot.taylor_root_cyclotomic_dvd_of_forall_adicCompletion
    {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R] {d m : ℕ}
    {f : PowerSeries (AdjoinRoot (cyclotomic m R))}
    (hm : d = m → PowerSeries.constantCoeff f = 0)
    (h : ∀ p : Nat.Primes,
      letI B := AdjoinRoot (cyclotomic m (AdicCompletion (.span {((p : ℕ) : R)}) R))
      ((cyclotomic d B).taylor (AdjoinRoot.root _) : PowerSeries B) ∣
      PowerSeries.map (AdjoinRoot.map (algebraMap R _) _ _ (map_cyclotomic m _).symm.dvd) f) :
    ((cyclotomic d (AdjoinRoot (cyclotomic m R))).taylor (AdjoinRoot.root _) :
      PowerSeries (AdjoinRoot (cyclotomic m R))) ∣ f := by
  obtain rfl | hm0 := eq_or_ne m 0
  · have := subsingleton_adjoinRoot_cyclotomic_zero R
    exact ⟨0, Subsingleton.elim _ _⟩
  let j (p : Nat.Primes) := AdjoinRoot.map
    (algebraMap R (AdicCompletion (.span {((p : ℕ) : R)}) R)) _ _ (map_cyclotomic m _).symm.dvd
  have hj (p : Nat.Primes) : PowerSeries.map (j p)
      ((cyclotomic d (AdjoinRoot (cyclotomic m R))).taylor (AdjoinRoot.root _) :
        PowerSeries (AdjoinRoot (cyclotomic m R))) =
        letI B := AdjoinRoot (cyclotomic m (AdicCompletion (.span {((p : ℕ) : R)}) R))
        ((cyclotomic d B).taylor (AdjoinRoot.root _) : PowerSeries B) := by
    rw [← polynomial_map_coe, map_taylor, map_cyclotomic, AdjoinRoot.map_root]
  obtain rfl | hdm := eq_or_ne d m
  · -- Here `Φ_d(ζ_d + x) = x t` and `f = x f'`, and the constant term `Φ_d'(ζ_d)` of `t` divides
    -- the integer `d`.
    have hX : X ∣ (cyclotomic d (AdjoinRoot (cyclotomic d R))).taylor (AdjoinRoot.root _) := by
      rw [Polynomial.X_dvd_iff, taylor_coeff_zero, eval_root_adjoinRoot_cyclotomic,
        AdjoinRoot.mk_self]
    obtain ⟨t, ht⟩ := hX
    obtain ⟨f, rfl⟩ := PowerSeries.X_dvd_iff.2 (hm rfl)
    rw [ht, coe_mul, coe_X]
    refine mul_dvd_mul_left _ (AdjoinRoot.dvd_of_forall_adicCompletion (cyclotomic.monic d R)
      (fun _ ↦ (map_cyclotomic d _).symm) hm0 ?_ fun p ↦ ?_)
    · have hroot : (cyclotomic d (AdjoinRoot (cyclotomic d R))).IsRoot (AdjoinRoot.root _) := by
        rw [IsRoot.def, eval_root_adjoinRoot_cyclotomic, AdjoinRoot.mk_self]
      have h1 := congrArg (fun q ↦ q.coeff 1) ht
      rw [taylor_coeff_one, coeff_X_mul] at h1
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, ← h1]
      exact hroot.eval_derivative_cyclotomic_dvd
    · obtain ⟨c, hc⟩ := h p
      rw [map_mul, PowerSeries.map_X, ← hj, ht, coe_mul, coe_X, map_mul, PowerSeries.map_X,
        mul_assoc] at hc
      exact ⟨c, PowerSeries.X_mul_cancel hc⟩
  · -- Here the constant term `Φ_d(ζ_m)` divides the nonzero integer `TauCeti.cycloAdjIndex d m`.
    refine AdjoinRoot.dvd_of_forall_adicCompletion (cyclotomic.monic m R)
      (fun _ ↦ (map_cyclotomic m _).symm) (TauCeti.cycloAdjIndex_eq_zero_iff.not.2 hdm) ?_
      fun p ↦ hj p ▸ h p
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, taylor_coeff_zero]
    exact eval_root_adjoinRoot_cyclotomic_dvd d m

private theorem coe_taylor_cyclotomic_one {B : Type*} [CommRing B] (r : B) :
    ((cyclotomic 1 B).taylor r : PowerSeries B) = PowerSeries.X + PowerSeries.C r - 1 := by
  simp [cyclotomic_one]

/-- **Divisibility by `q - 1` is local.** Let `R` be torsion-free as a `ℤ`-module. A power series
over `R[X]/(Φ_m)` in the variable `q - ζ_m`, which vanishes at `q = 1` if `m = 1`, is divisible by
`q - 1` as soon as its image over the `p`-adic completion of `R` is, for every prime `p`. -/
theorem AdjoinRoot.X_add_C_root_cyclotomic_sub_one_dvd_of_forall_adicCompletion
    {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R] {m : ℕ}
    {f : PowerSeries (AdjoinRoot (cyclotomic m R))}
    (h1 : m = 1 → PowerSeries.constantCoeff f = 0)
    (h : ∀ p : Nat.Primes, PowerSeries.X + PowerSeries.C (AdjoinRoot.root _) - 1 ∣
      PowerSeries.map (AdjoinRoot.map (algebraMap R (AdicCompletion (.span {((p : ℕ) : R)}) R)) _ _
        (map_cyclotomic m _).symm.dvd) f) :
    PowerSeries.X + PowerSeries.C (AdjoinRoot.root (cyclotomic m R)) - 1 ∣ f := by
  rw [← coe_taylor_cyclotomic_one]
  refine AdjoinRoot.taylor_root_cyclotomic_dvd_of_forall_adicCompletion (fun h ↦ h1 h.symm)
    fun p ↦ ?_
  rw [coe_taylor_cyclotomic_one]
  exact h p
