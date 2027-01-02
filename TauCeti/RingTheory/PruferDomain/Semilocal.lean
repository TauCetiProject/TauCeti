/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.RingTheory.DedekindDomain.PID

/-!
# Semilocal Prüfer domains

An invertible ideal of a ring with finitely many maximal ideals is principal, so a Prüfer domain
with finitely many maximal ideals is a Bézout domain. This is the non-noetherian form of the
statement that a Dedekind domain with finitely many maximal ideals is a principal ideal domain
(`IsPrincipalIdealRing.of_finite_maximals`).

## Main results

* `TauCeti.IsPruferDomain.isBezout_of_finite_maximalSpectrum`: a Prüfer domain with finitely many
  maximal ideals is a Bézout domain.
-/

public section

namespace TauCeti

/-- **A Prüfer domain with finitely many maximal ideals is a Bézout domain.** -/
theorem IsPruferDomain.isBezout_of_finite_maximalSpectrum {R : Type*} [CommRing R] [IsDomain R]
    [IsPruferDomain R] [Finite (MaximalSpectrum R)] : IsBezout R where
  isPrincipal_of_FG I hI := by
    obtain rfl | h0 := eq_or_ne I ⊥
    · exact bot_isPrincipal
    · refine Ideal.IsPrincipal.of_finite_maximals_of_isUnit ?_ (isUnit_coeIdeal I hI h0)
      rw [← MaximalSpectrum.range_asIdeal]
      exact Set.finite_range _

end TauCeti
