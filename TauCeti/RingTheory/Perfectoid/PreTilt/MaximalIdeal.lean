/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.Untilt
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import TauCeti.RingTheory.Perfect.LocalRing
import TauCeti.RingTheory.Perfectoid.Untilt

/-!
# The maximal ideal of a local tilt

Let `A` be `p`-adically complete with `p` not a unit, and suppose that the tilt `PreTilt A p` is
local. If it has a nonzero element whose untilt is associated to `p`, its maximal ideal is nonzero,
hence not finitely generated because the tilt is perfect.

* `PreTilt.not_fg_maximalIdeal`: the maximal ideal of the tilt is not finitely generated.
-/

public section

open IsLocalRing

/-- If the tilt `PreTilt A p` is local and has a nonzero element whose untilt is associated to `p`,
then its maximal ideal is not finitely generated. -/
theorem PreTilt.not_fg_maximalIdeal {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A] [IsLocalRing (PreTilt A p)]
    {t : PreTilt A p} (ht : Associated t.untilt (p : A)) (ht₀ : t ≠ 0) :
    ¬ (maximalIdeal (PreTilt A p)).FG :=
  not_fg_maximalIdeal_of_perfectRing hp.out.two_le fun h ↦ ht₀ <| by
    have ht' : t ∈ maximalIdeal (PreTilt A p) := (mem_maximalIdeal t).2 fun hu ↦
      Fact.out (p := ¬IsUnit (p : A)) (ht.isUnit (PreTilt.isUnit_untilt_iff.2 hu))
    simpa [h] using ht'
