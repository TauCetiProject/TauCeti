/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Local lengths in affine fibres

The multiplicity at a prime over a base point is the length of the localization at the
corresponding prime of the affine fibre algebra. This localization is the one used in the
comparison with the scheme-theoretic fibre in AxiomMath/Mordell at revision
`5678849972bbad0fb58362c61b553f413a33c86a`,
`Mordell/AlgebraicGeometry/Norm/FibreValues.lean`, lines 198–206 (Apache 2.0).
-/

public section

namespace Ideal

open PrimeSpectrum (primesOverOrderIsoFiber)

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R) [p.IsPrime]

/-- The length of the local ring of the fibre algebra at the point corresponding to `q`. -/
noncomputable def primesOverFiberLength (q : p.primesOver S) : ℕ∞ :=
  Module.length (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal)
    (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal)

/-- The affine fibre length is the length of the corresponding localization. -/
theorem primesOverFiberLength_def (q : p.primesOver S) :
    p.primesOverFiberLength q =
      Module.length (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal)
      (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal) := by
  rw [primesOverFiberLength]

/-- The length at a point of an affine fibre is finite if its local ring is Artinian. -/
theorem primesOverFiberLength_ne_top (q : p.primesOver S)
    [IsArtinianRing (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal)] :
    p.primesOverFiberLength q ≠ ⊤ := by
  rw [primesOverFiberLength_def]
  exact Module.length_ne_top

/-- All local lengths in an Artinian affine fibre are finite. -/
theorem primesOverFiberLength_ne_top_of_isArtinianRing [IsArtinianRing (p.Fiber S)]
    (q : p.primesOver S) : p.primesOverFiberLength q ≠ ⊤ := by
  let P := primesOverOrderIsoFiber R S p q
  have : IsArtinianRing (Localization.AtPrime P.asIdeal) :=
    IsArtinianRing.localization_artinian P.asIdeal.primeCompl _
  exact primesOverFiberLength_ne_top p q

/-- The local length is positive at each prime in the fibre, independently of finiteness. -/
theorem primesOverFiberLength_pos (q : p.primesOver S) : 0 < p.primesOverFiberLength q := by
  rw [primesOverFiberLength_def]
  exact Module.length_pos

end Ideal
