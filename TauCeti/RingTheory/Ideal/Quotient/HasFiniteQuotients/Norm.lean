/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

/-!
# Northcott absolute norm on nonzero ideals

In a Dedekind domain with finite quotients, only finitely many nonzero ideals have
absolute norm at most any bound. The resulting Northcott instance supplies finite cutoff carriers
for counting nonzero ideals over any such domain.
-/

public section

namespace TauCeti

open scoped nonZeroDivisors

/-- The absolute norm on nonzero ideals of a Dedekind domain with finite quotients is Northcott:
for every bound, only finitely many nonzero ideals have absolute norm at most that bound. -/
instance instNorthcottAbsNormNonZeroDivisors {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] :
    Northcott (fun I : (Ideal R)⁰ ↦ Ideal.absNorm (I : Ideal R)) :=
  ⟨Ring.HasFiniteQuotients.finite_absNorm_le₀⟩

end TauCeti
