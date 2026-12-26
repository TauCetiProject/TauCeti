/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Prod

/-!
# Ideals in a product of two rings

A proper ideal of `A × B` generates a proper ideal in one of the two factors
(`Ideal.map_fst_ne_top_or_map_snd_ne_top`).
-/

public section

/-- A proper ideal of `A × B` generates a proper ideal in one of the two factors. -/
theorem Ideal.map_fst_ne_top_or_map_snd_ne_top {A B : Type*} [Semiring A] [Semiring B]
    {I : Ideal (A × B)} (hI : I ≠ ⊤) :
    I.map (RingHom.fst A B) ≠ ⊤ ∨ I.map (RingHom.snd A B) ≠ ⊤ := by
  by_contra! h
  exact hI (by rw [Ideal.ideal_prod_eq I, h.1, h.2, Ideal.prod_top_top])
