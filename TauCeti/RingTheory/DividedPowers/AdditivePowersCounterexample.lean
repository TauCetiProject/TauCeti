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

private noncomputable def counterexampleDpow (n : ℕ)
    (x : TrivSqZeroExt (ZMod 2) (ZMod 2)) : TrivSqZeroExt (ZMod 2) (ZMod 2) := by
  classical
  exact if x ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) then
    match n with
    | 0 => 1
    | 1 => x
    | 3 => x
    | _ => 0
  else 0

private lemma counterexampleDpow_mem {n : ℕ} (hn : n ≠ 0)
    {x : TrivSqZeroExt (ZMod 2) (ZMod 2)}
    (hx : x ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)) :
    counterexampleDpow n x ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) := by
  classical
  match n with
  | 0 => exact absurd rfl hn
  | 1 | 2 | 3 | _ + 4 => simp [counterexampleDpow, hx]

private noncomputable def counterexampleAdditivePowers :
    AdditivePowers (TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2)) where
  dpow := counterexampleDpow
  dpow_null hx := by
    classical
    simp [counterexampleDpow, hx]
  dpow_zero hx := by
    classical
    simp [counterexampleDpow, hx]
  dpow_one hx := by
    classical
    simp [counterexampleDpow, hx]
  dpow_mem hn hx := counterexampleDpow_mem hn hx
  dpow_add {n x y} hx hy := by
    classical
    have hxy : x + y ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) := Ideal.add_mem _ hx hy
    match n with
    | 0 => simp [counterexampleDpow, hx, hy, hxy]
    | 1 =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp [counterexampleDpow, hx, hy, hxy, add_comm]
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
      | 0 | 1 => simp [counterexampleDpow, hx, hy, hxy, add_comm]
      | _ + 2 => simp [counterexampleDpow, hx, hy, hxy]
  dpow_mul {n a x} hx := by
    classical
    have hax : a * x ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) := Ideal.mul_mem_left _ a hx
    match n with
    | 0 | 1 | 2 | _ + 4 => simp [counterexampleDpow, hx, hax]
    | 3 =>
      simp only [counterexampleDpow, hx, hax, ↓reduceIte]
      rw [(TrivSqZeroExt.mem_kerIdeal_iff_inr (ZMod 2) (ZMod 2) x).mp hx]
      have hcube : a.fst * a.fst * a.fst = a.fst := by
        have : ∀ u : ZMod 2, u * u * u = u := by decide
        exact this a.fst
      ext
      · simp
      · simp [pow_succ, hcube]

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
  classical
  let δ := counterexampleAdditivePowers
  have hε : TrivSqZeroExt.inr (1 : ZMod 2) ∈ TrivSqZeroExt.kerIdeal (ZMod 2) (ZMod 2) :=
    (TrivSqZeroExt.mem_kerIdeal_iff_inr (ZMod 2) (ZMod 2) _).mpr rfl
  -- Verify `mul_dpow` fails at `(m, n) = (1, 2)` on `ε = TrivSqZeroExt.inr 1`.
  have hlhs : δ.dpow 1 (TrivSqZeroExt.inr 1) * δ.dpow 2 (TrivSqZeroExt.inr 1) = 0 := by
    simp [δ, counterexampleAdditivePowers, counterexampleDpow, hε]
  have hrhs : (((1 + 2).choose 1 : ℕ) : TrivSqZeroExt (ZMod 2) (ZMod 2)) *
      δ.dpow (1 + 2) (TrivSqZeroExt.inr 1) = TrivSqZeroExt.inr 1 := by
    simp only [δ, counterexampleAdditivePowers, counterexampleDpow, hε, ↓reduceIte]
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
