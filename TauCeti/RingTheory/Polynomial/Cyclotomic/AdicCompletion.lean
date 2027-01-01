/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.AdjoinRoot
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdjoinRoot.RegularSequence
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Cyclotomic algebras over the `p`-adic completions of a ring

Let `R` be a ring that is torsion-free as a `ℤ`-module, and let `ζ_m` be the root of the cyclotomic
polynomial `Φ_m` in `R[X]/(Φ_m)`. A power series over `R[X]/(Φ_m)` in the variable `x = q - ζ_m` can
be tested for divisibility by `q - 1 = x - (1 - ζ_m)` over the `p`-adic completions of `R`, for all
primes `p`. For `m = 1` this needs that the series vanishes at `q = 1`. For `m ≠ 1` it holds because
`1 - ζ_m` divides the integer `m`, and divisibility by a nonzero integer can be tested there
(`AdjoinRoot.natCast_dvd_iff_forall_prime`).

## Main results

* `AdjoinRoot.X_add_C_root_cyclotomic_sub_one_dvd_of_forall_adicCompletion`: the criterion for
  divisibility by `q - 1`.
-/

public section

open Polynomial

private theorem X_add_C_root_cyclotomic_sub_one {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.X + PowerSeries.C (AdjoinRoot.root (cyclotomic m R)) - 1 : PowerSeries _) =
      PowerSeries.X - PowerSeries.C (1 - AdjoinRoot.root (cyclotomic m R)) := by
  rw [map_sub, map_one]
  ring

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
  obtain rfl | hm0 := eq_or_ne m 0
  · have := subsingleton_adjoinRoot_cyclotomic_zero R
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain rfl | hm := eq_or_ne m 1
  · rw [root_adjoinRoot_cyclotomic_one, map_one, add_sub_cancel_right]
    exact PowerSeries.X_dvd_iff.2 (h1 rfl)
  -- For `m ≠ 1`, the element `1 - ζ_m` divides the integer `m`, and divisibility by a nonzero
  -- integer is local.
  let j (p : Nat.Primes) := AdjoinRoot.map
    (algebraMap R (AdicCompletion (.span {((p : ℕ) : R)}) R)) _ _ (map_cyclotomic m _).symm.dvd
  have hj (p : Nat.Primes) : j p (1 - AdjoinRoot.root _) = 1 - AdjoinRoot.root _ := by simp [j]
  rw [X_add_C_root_cyclotomic_sub_one]
  refine PowerSeries.X_sub_C_dvd_of_forall_X_sub_C_dvd_map j (fun p ↦ ?_) (fun b hb ↦ ?_) fun p ↦ ?_
  · have := AdicCompletion.isTorsionFree_int_span_natCast (M := R) (p : ℕ) (R := R)
    rw [hj]
    exact ((cyclotomic.monic _ _).isRegular_natCast_adjoinRoot hm0).left.of_dvd
      (one_sub_root_adjoinRoot_cyclotomic_dvd _ hm)
  · -- If `m = (1 - ζ_m) d`, then `1 - ζ_m` divides `b` exactly when `m` divides `d b`.
    obtain ⟨d, hd⟩ := one_sub_root_adjoinRoot_cyclotomic_dvd R hm
    have hd' : IsLeftRegular d := ((cyclotomic.monic m R).isRegular_natCast_adjoinRoot
      hm0).left.of_dvd (Dvd.intro_left _ hd.symm)
    obtain ⟨c, hc⟩ := (AdjoinRoot.natCast_dvd_iff_forall_prime (a := d * b)
        (fun _ ↦ (map_cyclotomic m _).symm) hm0).2 fun p ↦ by
      rw [← map_natCast (j p), hd, map_mul, mul_comm, map_mul]
      exact mul_dvd_mul_left _ (hb p)
    exact ⟨c, hd' (by dsimp only; rw [hc, hd]; ring)⟩
  · rw [hj, ← X_add_C_root_cyclotomic_sub_one]
    exact h p
