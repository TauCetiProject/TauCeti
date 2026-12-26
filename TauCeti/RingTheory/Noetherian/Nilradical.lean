/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Noetherian.OfPrime

/-!
# Noetherian rings and nil ideals

A ring is Noetherian as soon as it is Noetherian modulo a finitely generated ideal consisting of
nilpotent elements.

## Main results

* `Ideal.isNoetherianRing_of_fg_of_le_nilradical`: if `I` is finitely generated, contained in the
  nilradical, and `R ⧸ I` is Noetherian, then `R` is Noetherian.
-/

public section

/-- A ring which is Noetherian modulo a finitely generated ideal contained in the nilradical is
Noetherian. -/
theorem Ideal.isNoetherianRing_of_fg_of_le_nilradical {R : Type*} [CommRing R] {I : Ideal R}
    (hfg : I.FG) (hI : I ≤ nilradical R) [IsNoetherianRing (R ⧸ I)] : IsNoetherianRing R :=
  -- Every prime ideal contains `I`, so it is finitely generated modulo `I` and on `I`.
  .of_prime fun P _ ↦
    Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := Ideal.Quotient.mk I)
      (Ideal.fg_of_isNoetherianRing _) (hf := Ideal.Quotient.mk_surjective) <| by
        rwa [Ideal.mk_ker, inf_eq_right.mpr (hI.trans (nilradical_le_prime P))]
