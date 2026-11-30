/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Regularity of local rings under ring equivalences

`RingEquiv.isRegularLocalRing_iff` transports regularity in either direction along a ring
equivalence using Mathlib's `IsRegularLocalRing.of_ringEquiv`.
-/

public section

namespace RingEquiv

/-- Ring-equivalent commutative rings are regular local rings simultaneously. -/
theorem isRegularLocalRing_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsRegularLocalRing R ↔ IsRegularLocalRing S :=
  ⟨fun _ ↦ IsRegularLocalRing.of_ringEquiv e, fun _ ↦ IsRegularLocalRing.of_ringEquiv e.symm⟩

end RingEquiv
