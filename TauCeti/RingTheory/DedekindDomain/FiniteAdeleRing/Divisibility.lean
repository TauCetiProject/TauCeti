/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import Mathlib.Algebra.Divisibility.Prod

/-!
# Divisibility in the integral finite adeles

The integral finite adeles form a product of local integer rings, so divisibility there
is checked at every finite place, with no restriction on the support of the local quotients.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- An integral adele divides another if and only if it does so at each place. -/
theorem dvd_iff_forall_integralProj_dvd (a b : integralAdeles R K) :
    a ∣ b ↔ ∀ v : HeightOneSpectrum R, integralProj K v a ∣ integralProj K v b := by
  rw [← map_dvd_iff (integralAdelesEquivPi K), pi_dvd_iff]
  simp only [integralAdelesEquivPi_apply]

end IsDedekindDomain.FiniteAdeleRing
