/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Basic
public import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# Flatness of tilts of tests

When the tilt `PreTilt R p` is a valuation domain, separated for a choice `p♭` of a tilt of `p`, the
tilt of every `p`-adic test is a flat module over it: `p♭` is a nonzero divisor on the tilt of a
test, so the tilt is torsion free over the valuation domain.

* `TauCeti.PadicTest.flat_tiltRing_of_isHausdorff`: flatness of tilts of tests.

## Provenance

Adapted from `New.Variety.tiltTheory` in `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean`
of `leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]

local notation "B" => PreTilt R p

/-- Over a valuation domain separated for a choice of `p♭`, tilts of tests are flat
over the base tilt. -/
theorem flat_tiltRing_of_isHausdorff [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsDomain B] [ValuationRing B] {t : B} [IsHausdorff (Ideal.span {t}) B]
    (ht : Associated t.untilt (p : R)) (c : PadicTest p R) :
    Module.Flat B c.TiltRing := by
  have ha : Associated (algebraMap B c.TiltRing t).untilt (p : c.ProdRing) := by
    rw [c.algebraMap_tiltRing, PreTilt.untilt_natural]
    simpa only [map_natCast] using ht.map c.structureMap
  have hreg : IsSMulRegular c.TiltRing t := by
    rw [← isSMulRegular_algebraMap_iff c.TiltRing]
    have h := isRegular_iff_mem_nonZeroDivisors.mpr (c.mem_nonZeroDivisors_of_associated_untilt ha)
    exact h.left.isSMulRegular
  have : Module.IsTorsionFree B c.TiltRing := ⟨fun a ha ↦ hreg.of_isHausdorff ha.ne_zero⟩
  exact Module.Flat.of_isBezout

end TauCeti.PadicTest
