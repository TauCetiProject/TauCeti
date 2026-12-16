/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Testing periodic conditions on uniform grids

For a positive period `T`, the points `T * k.val / N` with `k : ZMod N` sample one period.
A closed periodic condition holds everywhere if it holds on grids of arbitrarily large
size. Even when a finite set of exceptional points precludes using some grids, all
sufficiently large prime grid sizes work provided zero is not exceptional.
-/

public section

open Filter Set Topology

/-- A closed periodic condition can be tested on any unbounded family of uniform grids. -/
theorem Function.Periodic.forall_of_frequently_forall_grid {P : ℝ → Prop} {T : ℝ}
    (hP : Function.Periodic P T) (hT : 0 < T) (hc : IsClosed {x | P x})
    (h : ∃ᶠ N : ℕ in atTop, ∀ k : ZMod N, P (T * k.val / N)) : ∀ x, P x := by
  intro x
  obtain ⟨y, hy, hxy⟩ := hP.exists_mem_Ico₀ hT x
  rw [hxy]
  have hy₀ := div_nonneg hy.1 hT.le
  have hlim : Tendsto (fun N : ℕ ↦ T * (⌊y / T * N⌋₊ : ℝ) / N) atTop (𝓝 y) := by
    simpa only [Function.comp_def, ← mul_div_assoc, mul_div_cancel₀ _ hT.ne'] using
      ((tendsto_nat_floor_mul_div_atTop hy₀).comp tendsto_natCast_atTop_atTop).const_mul T
  refine hc.mem_of_frequently_of_tendsto ?_ hlim
  refine (h.and_eventually (eventually_gt_atTop 0)).mono fun N ⟨hN, hpos⟩ ↦ ?_
  have hlt : ⌊y / T * N⌋₊ < N :=
    (Nat.floor_lt (mul_nonneg hy₀ (Nat.cast_nonneg N))).2
      (mul_lt_of_lt_one_left (Nat.cast_pos.2 hpos) ((div_lt_one hT).2 hy.2))
  simpa only [ZMod.val_cast_of_lt hlt, mem_ofPred_eq] using hN (⌊y / T * N⌋₊ : ℕ)

/-- All sufficiently large prime grids avoid any given finite set missing zero.
A nonzero point of a grid of size `N` cannot occur on a prime grid of size greater
than `N`, since its reduced denominator as a fraction of the period divides `N`. -/
theorem Set.Finite.eventually_forall_grid_notMem_of_prime {K : Type*} [Field K] [CharZero K]
    {s : Set K} (hs : s.Finite) (h0 : 0 ∉ s) (T : K) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ k : ZMod p, T * k.val / p ∉ s := by
  suffices h : ∀ᶠ p : ℕ in atTop, ∀ x ∈ s, p.Prime → ∀ k : ZMod p, T * k.val / p ≠ x from
    h.mono fun p hp hprime k hk ↦ hp _ hk hprime k rfl
  refine hs.eventually_all.2 fun x hx ↦ ?_
  have hx₀ : x ≠ 0 := ne_of_mem_of_not_mem hx h0
  by_cases h : ∃ (N : ℕ) (j : ZMod N), T * j.val / N = x
  · obtain ⟨N, j, hj⟩ := h
    obtain ⟨hm, hN⟩ := div_ne_zero_iff.mp (hj.trans_ne hx₀)
    have hT := (mul_ne_zero_iff.mp hm).1
    filter_upwards [eventually_gt_atTop N] with p hp
    intro hprime k hk
    have : NeZero p := ⟨hprime.ne_zero⟩
    have heq := (div_eq_div_iff (Nat.cast_ne_zero.mpr hprime.ne_zero) hN).mp (hk.trans hj.symm)
    rw [mul_assoc, mul_assoc, mul_right_inj' hT] at heq
    have hmul : k.val * N = j.val * p := by exact_mod_cast heq
    have hd : p ∣ k.val * N := hmul ▸ dvd_mul_left p j.val
    have hk₀ := (hprime.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hN)) hp)
    have hz := Nat.eq_zero_of_dvd_of_lt hk₀ k.val_lt
    exact hx₀ (by simp [← hk, hz])
  · push Not at h
    exact Eventually.of_forall fun p _ ↦ h p
