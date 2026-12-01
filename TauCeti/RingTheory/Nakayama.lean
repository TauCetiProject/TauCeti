/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Nakayama's lemma for nilpotent ideals

Mathlib's forms of Nakayama's lemma (`Submodule.le_of_le_smul_of_le_jacobson` and its variants)
assume the submodule to be finitely generated and the ideal to lie in the Jacobson radical. When the
ideal `I` is nilpotent no finiteness is needed: if `N' ≤ N ⊔ I • N'`, then iterating gives
`N' ≤ N ⊔ I ^ k • N'` for every `k`, and `I ^ k = 0` for large `k`. This is the form used to lift
generators, and with flatness bases, of arbitrary, possibly infinitely generated, modules across a
nilpotent ideal.

## Main results

* `Submodule.le_of_le_smul_of_isNilpotent`: if `I` is nilpotent and `N' ≤ N ⊔ I • N'`, then
  `N' ≤ N`.
* `Submodule.eq_bot_of_le_smul_of_isNilpotent`: if `I` is nilpotent and `N ≤ I • N`, then `N = ⊥`.

## References

* The Stacks Project, [Tag 00DV](https://stacks.math.columbia.edu/tag/00DV), Nakayama's lemma,
  which includes the nilpotent-ideal statements without finiteness hypotheses.
-/

public section

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {I : Ideal R}

/-- **Nakayama's lemma for a nilpotent ideal.** If `I` is nilpotent and `N' ≤ N ⊔ I • N'`, then
`N' ≤ N`. Unlike `Submodule.le_of_le_smul_of_le_jacobson`, no submodule needs to be finitely
generated. -/
theorem le_of_le_smul_of_isNilpotent (hI : IsNilpotent I) {N N' : Submodule R M}
    (h : N' ≤ N ⊔ I • N') : N' ≤ N := by
  obtain ⟨n, hn⟩ := hI
  -- Substituting the hypothesis into itself gives `N' ≤ N ⊔ I ^ k • N'` for every `k`.
  have key (k : ℕ) : N' ≤ N ⊔ I ^ k • N' := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc N' ≤ N ⊔ I ^ k • (N ⊔ I • N') := ih.trans (sup_le_sup_left (smul_mono_right _ h) _)
        _ = N ⊔ I ^ k • N ⊔ I ^ (k + 1) • N' := by rw [smul_sup, pow_succ, mul_smul, sup_assoc]
        _ = N ⊔ I ^ (k + 1) • N' := by rw [sup_eq_left.mpr (smul_le_right : I ^ k • N ≤ N)]
  simpa [hn] using key n

/-- If `I` is nilpotent and `N ≤ I • N`, then `N = ⊥`, with no finiteness assumption on `N`. -/
theorem eq_bot_of_le_smul_of_isNilpotent (hI : IsNilpotent I) {N : Submodule R M}
    (h : N ≤ I • N) : N = ⊥ :=
  le_bot_iff.mp <| le_of_le_smul_of_isNilpotent hI (by rwa [bot_sup_eq])

end Submodule
