/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.TrivSqZeroExt
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Pure
import TauCeti.RingTheory.Ideal.Pure

/-!
# Nonflatness of trivial square-zero extensions

Over a Noetherian local ring `R` which is not a field, `TrivSqZeroExt R (R ⧸ 𝔪)` is not flat:
its direct summand `R ⧸ 𝔪` would be flat, making `𝔪` idempotent and hence zero by Krull's
intersection theorem.

## Main results

* `TrivSqZeroExt.not_flat`: over a Noetherian local ring that is not a field,
  `TrivSqZeroExt R (R ⧸ 𝔪)` is not flat.
* `TauCeti.not_flat_fstHom`: the projection from a trivial square-zero extension by a nonzero
  module is not flat, by `RingHom.not_flat_of_surjective_of_ker_le_jacobson`.
-/

public section

open IsLocalRing

namespace TrivSqZeroExt

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Over a Noetherian local ring which is not a field, `TrivSqZeroExt R (R ⧸ 𝔪)` is not flat. -/
theorem not_flat [IsNoetherianRing R] (h : ¬ IsField R) :
    ¬ Module.Flat R (TrivSqZeroExt R (R ⧸ maximalIdeal R)) := fun _ ↦ by
  -- The direct summand `R ⧸ 𝔪` would be flat, making `𝔪` idempotent and hence zero.
  have : (maximalIdeal R).Pure := .of_retract (inrHom R _) (sndHom R _) (by ext; simp)
  rcases (Ideal.isIdempotentElem_iff_eq_bot_or_top_of_isLocalRing _).1
    (maximalIdeal R).isIdempotentElem_of_pure with h' | h'
  · exact h (isField_iff_maximalIdeal_eq.2 h')
  · exact (maximalIdeal.isMaximal R).ne_top h'

end TrivSqZeroExt

namespace TauCeti

open TrivSqZeroExt

/-- The projection from a trivial square-zero extension by a nonzero module is not flat. -/
@[simp]
theorem not_flat_fstHom (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Nontrivial M] :
    ¬ (fstHom R R M : TrivSqZeroExt R M →+* R).Flat := by
  have hker : kerIdeal R M ≤ Ring.jacobson (TrivSqZeroExt R M) := by
    rw [← Ideal.jacobson_bot]
    refine le_trans ?_ Ideal.radical_le_jacobson
    intro x hx
    exact ⟨2, kerIdeal_sq R M ▸ Ideal.pow_mem_pow hx 2⟩
  have hne : kerIdeal R M ≠ ⊥ := by
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hmker : (inr m : TrivSqZeroExt R M) ∈ kerIdeal R M := by
      simp only [mem_kerIdeal_iff_inr, snd_inr]
    intro heq
    rw [heq] at hmker
    exact hm (by simpa only [snd_inr, snd_zero] using congrArg snd (Ideal.mem_bot.mp hmker))
  exact RingHom.not_flat_of_surjective_of_ker_le_jacobson _ fst_surjective hker hne

end TauCeti
