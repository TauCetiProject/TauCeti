/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import TauCeti.Data.ZMod.Two

/-!
# Character idempotents of a group of order two

Let `H` be a group of order two with nontrivial element `σ`, and let `2` be invertible in `O`. A
character `χ : H →* Oˣ` satisfies `χ(σ)² = 1`, so its idempotent in `O[H]` is
`(1 + χ(σ) σ) / 2`, the half-sum `halfOneAdd` of the involution `χ(σ) σ`.

## Main statements

* `MonoidHom.charIdempotent_eq_halfOneAdd_of_card_eq_two`: the character idempotent of `χ` is
  `halfOneAdd O (single σ (χ σ))`.
* `MonoidHom.charIdempotent_cyclicTwo_eq_halfOneAdd`: the case `H = Multiplicative (ZMod 2)`
  with `σ = Multiplicative.ofAdd 1`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Lemma 13.4 and Definition 13.5, p. 190, for the character idempotents.
-/

public section

namespace TauCeti

open Multiplicative _root_.MonoidAlgebra

variable {O : Type*} [CommRing O] [Invertible (2 : O)]

/-- For a group `H` of order two with nontrivial element `σ`, the character idempotent of
`χ : H →* Oˣ` is `(1 + χ(σ) σ) / 2` when `2` is invertible in `O`. -/
theorem _root_.MonoidHom.charIdempotent_eq_halfOneAdd_of_card_eq_two {H : Type*} [Group H]
    [Fintype H] (χ : H →* Oˣ) (hH : Nat.card H = 2) {σ : H} (hσ : σ ≠ 1) :
    charIdempotent χ = halfOneAdd O (single σ (χ σ : O)) := by
  have hσσ : σ * σ = 1 := by rw [← pow_two, ← hH, pow_card_eq_one']
  have hχ : (χ σ)⁻¹ = χ σ := inv_eq_of_mul_eq_one_right (map_mul_eq_one χ hσσ)
  rw [charIdempotent_eq_sum, hH, Fintype.sum_eq_add 1 σ hσ.symm fun x hx ↦
    (hx.2 (((Nat.card_eq_two_iff' 1).mp hH).unique hx.1 hσ)).elim]
  simp [← one_def, halfOneAdd_def, Ring.inverse_invertible, hχ]

/-- The character idempotent of `χ : C₂ →* Oˣ`, for `C₂ = Multiplicative (ZMod 2)` with generator
`σ`, is `(1 + χ(σ) σ) / 2` when `2` is invertible in `O`. -/
theorem _root_.MonoidHom.charIdempotent_cyclicTwo_eq_halfOneAdd
    (χ : Multiplicative (ZMod 2) →* Oˣ) :
    charIdempotent χ = halfOneAdd O (single (ofAdd 1) (χ (ofAdd 1) : O)) :=
  χ.charIdempotent_eq_halfOneAdd_of_card_eq_two (by simp) one_ne_ofAdd_one.symm

end TauCeti
