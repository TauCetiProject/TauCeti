/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Completeness for a terminating adic filtration

If a power of an ideal annihilates a module, its adic filtration terminates and every Cauchy
sequence is eventually constant. In particular, quotients by powers of an ideal are complete
for the image ideal, so Mathlib's completeness criterion makes these pairs henselian.

More generally, if the filtration `Iⁿ M` is constant from some level `n` on, the completion is
the quotient `M ⧸ Iⁿ M` (`TauCeti.AdicCompletion.eval_bijective_of_pow_smul_eq`).
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] {I : Ideal R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- A module annihilated by a power of `I` is `I`-adically complete. -/
theorem isAdicComplete_of_pow_smul_eq_bot {k : ℕ}
    (hk : I ^ k • (⊤ : Submodule R M) = ⊥) : IsAdicComplete I M where
  haus' x hx := by simpa [hk] using hx k
  prec' f hf := by
    refine ⟨f k, fun n ↦ ?_⟩
    rcases le_total n k with h | h
    · exact hf h
    · have heq : f k = f n := by simpa [hk] using hf h
      rw [heq]

/-- If the `I`-adic filtration of `M` is constant from level `n` on, the completion of `M` is
`M ⧸ Iⁿ M`: evaluation at level `n` is bijective. -/
theorem AdicCompletion.eval_bijective_of_pow_smul_eq {n : ℕ}
    (hn : ∀ m, n ≤ m → I ^ m • (⊤ : Submodule R M) = I ^ n • ⊤) :
    Function.Bijective (AdicCompletion.eval I M n) := by
  -- A compatible family vanishing at level `n` vanishes below `n` by compatibility, and above
  -- `n` because there `Iᵐ M = Iⁿ M`.
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ AdicCompletion.ext fun m ↦ ?_,
    AdicCompletion.eval_surjective _ _ _⟩
  rw [AdicCompletion.eval_apply] at hc
  rw [AdicCompletion.val_zero_apply]
  rcases le_total m n with hm | hm
  · rw [← c.property hm, hc, map_zero]
  · obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (c.val m)
    have h : Submodule.mkQ (I ^ n • ⊤ : Submodule R M) z = 0 := by
      rw [← Submodule.factor_mk (Submodule.smul_mono_left (Ideal.pow_le_pow_right hm)) z,
        Submodule.mkQ_apply, hz, c.property hm, hc]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hn m hm] at h
    rw [← hz, Submodule.Quotient.mk_eq_zero]
    exact h

end TauCeti
