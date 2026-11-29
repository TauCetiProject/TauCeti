/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.DividedPowers.Generators

/-!
# Strictness of additive divided-power candidates

This file constructs an explicit `TauCeti.PD.AdditivePowers` structure on the kernel ideal
`TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)` of the dual numbers `𝔽₂[ε]/(ε²)` that does not
satisfy `mul_dpow`, and therefore does not underlie any `DividedPowers` structure. This shows that
the generator hypotheses in `TauCeti.PD.AdditivePowers.toDividedPowers` cannot be omitted.

## Main results

* `TauCeti.PD.AdditivePowers.exists_not_dividedPowers`: existence of an `AdditivePowers` structure
  that does not underlie any `DividedPowers` structure.
-/

public section

open Finset

namespace TauCeti.PD.AdditivePowers

private lemma kerIdeal_sq_zero :
    (TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)) ^ 2 = 0 := by
  simp

private noncomputable def baseSquareZero :
    DividedPowers (TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)) :=
  @DividedPowers.OfSquareZero.dividedPowers _ _ _ (fun _ ↦ Classical.propDecidable _)
    kerIdeal_sq_zero

private noncomputable def counterexampleDpow :
    ℕ → TrivSqZeroExt (ZMod 2) (ZMod 2) → TrivSqZeroExt (ZMod 2) (ZMod 2) :=
  Function.update baseSquareZero.dpow 3 (baseSquareZero.dpow 1)

private lemma counterexampleDpow_two_le {n : ℕ} (hn : 2 ≤ n) (h3 : n ≠ 3)
    (x : TrivSqZeroExt (ZMod 2) (ZMod 2)) : counterexampleDpow n x = 0 := by
  simp only [counterexampleDpow, Function.update_of_ne h3]
  exact @DividedPowers.OfSquareZero.dpow_of_two_le _ _ _ (fun _ ↦ Classical.propDecidable _)
    kerIdeal_sq_zero n hn x

private lemma counterexampleDpow_mem {n : ℕ} (hn : n ≠ 0)
    {x : TrivSqZeroExt (ZMod 2) (ZMod 2)}
    (hx : x ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)) :
    counterexampleDpow n x ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) := by
  rcases eq_or_ne n 3 with rfl | h3
  · simp [counterexampleDpow, baseSquareZero.dpow_one hx, hx]
  · simp [counterexampleDpow, h3, baseSquareZero.dpow_mem hn hx]

private noncomputable def counterexampleAdditivePowers :
    AdditivePowers (TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)) where
  dpow := counterexampleDpow
  dpow_null {n x} hx := by
    by_cases h3 : n = 3 <;> simp [counterexampleDpow, h3, baseSquareZero.dpow_null hx]
  dpow_zero hx := by simp [counterexampleDpow, baseSquareZero.dpow_zero hx]
  dpow_one hx := by simp [counterexampleDpow, baseSquareZero.dpow_one hx]
  dpow_mem hn hx := counterexampleDpow_mem hn hx
  dpow_add {n x y} hx hy := by
    have hxy : x + y ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) := Ideal.add_mem _ hx hy
    match n with
    | 0 =>
      simp [counterexampleDpow, baseSquareZero.dpow_zero hx, baseSquareZero.dpow_zero hy,
        baseSquareZero.dpow_zero hxy]
    | 1 =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp [counterexampleDpow, baseSquareZero.dpow_zero hx, baseSquareZero.dpow_zero hy,
        baseSquareZero.dpow_one hx, baseSquareZero.dpow_one hy, baseSquareZero.dpow_one hxy,
        add_comm]
    | k + 2 =>
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
      have hsq : TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) *
          TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) = ⊥ := by
        simpa [pow_two] using TrivSqZeroExt.kerIdeal_sq (ZMod 2) (ZMod 2)
      have hmid : ∑ p ∈ antidiagonal k,
          counterexampleDpow (p.1 + 1) x * counterexampleDpow (p.2 + 1) y = 0 :=
        Finset.sum_eq_zero fun p _ ↦ Ideal.mem_bot.mp <| hsq ▸
          Ideal.mul_mem_mul (counterexampleDpow_mem p.1.succ_ne_zero hx)
            (counterexampleDpow_mem p.2.succ_ne_zero hy)
      rw [hmid, add_zero]
      match k with
      | 0 =>
        simp [counterexampleDpow_two_le le_rfl (by decide : (2 : ℕ) ≠ 3)]
      | 1 =>
        simp [counterexampleDpow, baseSquareZero.dpow_zero hx, baseSquareZero.dpow_zero hy,
          baseSquareZero.dpow_one hx, baseSquareZero.dpow_one hy, baseSquareZero.dpow_one hxy,
          add_comm]
      | m + 2 =>
        simp [counterexampleDpow_two_le (by omega) (by omega : m + 4 ≠ 3)]
  dpow_mul {n a x} hx := by
    have hax : a * x ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) := Ideal.mul_mem_left _ a hx
    rcases eq_or_ne n 3 with rfl | h3
    · simp only [counterexampleDpow, Function.update_self, baseSquareZero.dpow_one hax,
        baseSquareZero.dpow_one hx]
      rw [(TrivSqZeroExt.mem_kerIdeal_iff_inr (ZMod 2) (ZMod 2) x).mp hx]
      have hcube : a.fst * a.fst * a.fst = a.fst := by
        have : ∀ u : ZMod 2, u * u * u = u := by decide
        exact this a.fst
      ext
      · simp
      · simp [pow_succ, hcube]
    · simp [counterexampleDpow, h3, baseSquareZero.dpow_mul hx]

/-- Not every `AdditivePowers` structure underlies a `DividedPowers` structure: on the dual
numbers `𝔽₂[ε]/(ε²)` with `I = (ε)`, the family `δ₀ = 1`, `δ₁ = δ₃ = id`, and `δₙ = 0` for
`n = 2` and `n ≥ 4` satisfies all additive divided power axioms, yet fails `mul_dpow` at
`m = 1, n = 2` because `δ₁(ε) * δ₂(ε) = 0 ≠ ε = 3 * δ₃(ε)`. -/
theorem exists_not_dividedPowers :
    ∃ δ : AdditivePowers (TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)),
      δ.dpow 1 (TrivSqZeroExt.inr 1) * δ.dpow 2 (TrivSqZeroExt.inr 1) ≠
        (((1 + 2).choose 1 : ℕ) : TrivSqZeroExt (ZMod 2) (ZMod 2)) *
          δ.dpow (1 + 2) (TrivSqZeroExt.inr 1) ∧
      ∀ γ : DividedPowers (TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)), γ.dpow ≠ δ.dpow := by
  let δ := counterexampleAdditivePowers
  have hε : TrivSqZeroExt.inr (1 : ZMod 2) ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) :=
    (TrivSqZeroExt.mem_kerIdeal_iff_inr (ZMod 2) (ZMod 2) _).mpr rfl
  -- Verify `mul_dpow` fails at `(m, n) = (1, 2)` on `ε = TrivSqZeroExt.inr 1`.
  have hlhs : δ.dpow 1 (TrivSqZeroExt.inr 1) * δ.dpow 2 (TrivSqZeroExt.inr 1) = 0 := by
    simp [δ, counterexampleAdditivePowers,
      counterexampleDpow_two_le le_rfl (by decide : (2 : ℕ) ≠ 3)]
  have hrhs : (((1 + 2).choose 1 : ℕ) : TrivSqZeroExt (ZMod 2) (ZMod 2)) *
      δ.dpow (1 + 2) (TrivSqZeroExt.inr 1) = TrivSqZeroExt.inr 1 := by
    simp only [δ, counterexampleAdditivePowers, counterexampleDpow, Nat.reduceAdd,
      Function.update_self, baseSquareZero.dpow_one hε]
    have h3 : (((1 + 2).choose 1 : ℕ) : TrivSqZeroExt (ZMod 2) (ZMod 2)) = 1 := by
      simp only [TrivSqZeroExt.ext_iff, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast,
        TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, Nat.choose_one_right, and_true]
      decide
    rw [h3, one_mul]
  have hne : δ.dpow 1 (TrivSqZeroExt.inr 1) * δ.dpow 2 (TrivSqZeroExt.inr 1) ≠
      (((1 + 2).choose 1 : ℕ) : TrivSqZeroExt (ZMod 2) (ZMod 2)) *
        δ.dpow (1 + 2) (TrivSqZeroExt.inr 1) := by
    rw [hlhs, hrhs]
    exact fun h01 ↦ zero_ne_one (congrArg TrivSqZeroExt.snd h01)
  -- No `DividedPowers` structure can share `δ.dpow`, since it would satisfy `mul_dpow`.
  refine ⟨δ, hne, fun γ hγ ↦ hne ?_⟩
  have hmul := γ.mul_dpow (m := 1) (n := 2) hε
  rwa [hγ] at hmul

end TauCeti.PD.AdditivePowers
