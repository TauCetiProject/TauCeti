/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.Untilt
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import TauCeti.RingTheory.Perfect.LocalRing
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# The maximal ideal of a local tilt

Let `A` be `p`-adically complete with `p` not a unit, and suppose that the tilt `PreTilt A p` is
local. If it has a nonzero element whose untilt is associated to `p`, its maximal ideal is nonzero,
hence not finitely generated because the tilt is perfect.

* `PreTilt.not_fg_maximalIdeal`: the maximal ideal of the tilt is not finitely generated.
* `PreTilt.maximalIdeal_le_radical_span_of_associated_untilt`: from the radical of `(t₀)` to the
  radical of every nonzero principal ideal, for a valuation domain tilt.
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

/-- Let the tilt `PreTilt A p` be a valuation domain and `t₀.untilt` be associated to `p`. If the
maximal ideal lies in the radical of `(t₀)`, then it lies in the radical of every nonzero principal
ideal: the tilt is `t₀`-adically separated, so every nonzero `t` divides a power of `t₀`. -/
theorem PreTilt.maximalIdeal_le_radical_span_of_associated_untilt {A : Type*} [CommRing A] {p : ℕ}
    [Fact p.Prime] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
    [IsDomain (PreTilt A p)] [ValuationRing (PreTilt A p)] {t₀ : PreTilt A p}
    (ht₀ : Associated t₀.untilt (p : A))
    (hrad : maximalIdeal (PreTilt A p) ≤ (Ideal.span {t₀}).radical)
    {t : PreTilt A p} (ht : t ≠ 0) : maximalIdeal (PreTilt A p) ≤ (Ideal.span {t}).radical := by
  have : IsAdicComplete (Ideal.span {t₀}) (PreTilt A p) :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := 1) (by simpa using ht₀.symm.dvd)
  obtain ⟨n, hn⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := t₀) ht
  refine hrad.trans (Ideal.radical_le_radical_iff.2 ?_)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact ⟨n, Ideal.mem_span_singleton.2 hn⟩
