/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Length

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Local lengths in affine fibres

The multiplicity at a prime over a base point is the length of the localization at the
corresponding prime of the affine fibre algebra.
-/

public section

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R) [p.IsPrime]

/-- The length of the local ring of the fibre algebra at the point corresponding to `q`. -/
noncomputable abbrev primesOverFiberLength (q : p.primesOver S) : ℕ∞ :=
  let P := PrimeSpectrum.primesOverOrderIsoFiber R S p q
  Module.length (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal)

/-- The length at a point of an affine fibre is finite if its local ring is Artinian. -/
theorem primesOverFiberLength_ne_top (q : p.primesOver S)
    [IsArtinianRing (Localization.AtPrime
      (PrimeSpectrum.primesOverOrderIsoFiber R S p q).asIdeal)] :
    primesOverFiberLength p q ≠ ⊤ :=
  Module.length_ne_top

/-- All local lengths in an Artinian affine fibre are finite. -/
theorem primesOverFiberLength_ne_top_of_isArtinianRing [IsArtinianRing (p.Fiber S)]
    (q : p.primesOver S) : primesOverFiberLength p q ≠ ⊤ := by
  let P := PrimeSpectrum.primesOverOrderIsoFiber R S p q
  have : IsArtinianRing (Localization.AtPrime P.asIdeal) :=
    IsArtinianRing.localization_artinian P.asIdeal.primeCompl _
  exact primesOverFiberLength_ne_top p q

/-- The local length is positive at each prime in the fibre, independently of finiteness. -/
theorem primesOverFiberLength_pos (q : p.primesOver S) : 0 < primesOverFiberLength p q :=
  Module.length_pos

end TauCeti
