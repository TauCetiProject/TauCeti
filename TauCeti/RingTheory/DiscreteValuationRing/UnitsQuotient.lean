/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Index
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Units modulo a power of the maximal ideal of a discrete valuation ring

Let `S` be a discrete valuation ring with maximal ideal `𝔪` and residue field of cardinality `q`.
The ring `S ⧸ 𝔪 ^ (n + 1)` has `q ^ (n + 1)` elements, and its units are the preimage of the
units of the residue field under the reduction map, whose kernel `𝔪 ⧸ 𝔪 ^ (n + 1)` has `q ^ n`
elements. Hence `(S ⧸ 𝔪 ^ (n + 1))ˣ` has `(q - 1) q ^ n` elements. For `S = ℤ_p` this is the
value `φ(p ^ (n + 1))` of Euler's totient function. As an identity of `Nat.card`s it also holds
when the residue field is infinite, both sides being `0`.

This is the order of the Galois group of the level-`(n + 1)` Lubin–Tate division field.

## Main results

* `TauCeti.IsDiscreteValuationRing.natCard_units_quotient_maximalIdeal_pow_succ`:
  `#(S ⧸ 𝔪 ^ (n + 1))ˣ = (q - 1) q ^ n`.
-/

public section

open IsLocalRing

namespace TauCeti.IsDiscreteValuationRing

variable {S : Type*} [CommRing S] [IsDomain S] [_root_.IsDiscreteValuationRing S]

/-- **The units modulo `𝔪 ^ (n + 1)`.** For a discrete valuation ring `S` whose residue field has
`q` elements, `(S ⧸ 𝔪 ^ (n + 1))ˣ` has `(q - 1) q ^ n` elements. -/
theorem natCard_units_quotient_maximalIdeal_pow_succ (n : ℕ) :
    Nat.card (S ⧸ maximalIdeal S ^ (n + 1))ˣ =
      (Nat.card (ResidueField S) - 1) * Nat.card (ResidueField S) ^ n := by
  -- The reduction map `S ⧸ 𝔪 ^ (n + 1) → S ⧸ 𝔪`, the latter being the residue field.
  let φ : S ⧸ maximalIdeal S ^ (n + 1) →+* ResidueField S :=
    Ideal.Quotient.factor (Ideal.pow_le_self n.succ_ne_zero)
  have hφ : Function.Surjective φ := Ideal.Quotient.factor_surjective _
  have : IsLocalHom φ := RingHom.isLocalHom_of_surjective_of_isNilpotent_ker φ hφ fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ maximalIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact ⟨n + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow ha _⟩
  -- The kernel of the reduction has `q ^ n` elements, as `q ^ (n + 1) = #ker · q`.
  have hker : Nat.card (RingHom.ker φ) * Nat.card (ResidueField S) =
      Nat.card (ResidueField S) ^ n * Nat.card (ResidueField S) := by
    rw [← pow_succ, ← natCard_quotient_maximalIdeal_pow,
      ← AddSubgroup.card_ker_mul_card_of_surjective
        (f := (φ : S ⧸ maximalIdeal S ^ (n + 1) →+ ResidueField S)) hφ]
    exact congrArg (· * _) (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp))
  rw [RingHom.natCard_units_eq_natCard_ker_mul φ hφ, Nat.card_units, mul_comm]
  rcases Nat.eq_zero_or_pos (Nat.card (ResidueField S)) with hq | hq
  · simp [hq]
  · rw [Nat.eq_of_mul_eq_mul_right hq hker]

end TauCeti.IsDiscreteValuationRing
