/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Basic
public import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.AdicCompletion.Perfection

/-!
# Flatness of tilts of tests

When the tilt `PreTilt R p` is a valuation domain, the tilt of every `p`-adic test is a flat module
over it: for `p♭` with untilt associated to `p`, the tilt is `p♭`-adically separated and `p♭` is a
nonzero divisor on the tilt of a test, so the tilt is torsion free over the valuation domain.

* `TauCeti.PadicTest.flat_tiltRing_of_associated_untilt`: flatness of tilts of tests.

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

/-- If the base tilt is a valuation domain, tilts of tests are flat over it. The element `t`,
whose untilt is associated to `p`, makes the base tilt `t`-adically separated. -/
theorem flat_tiltRing_of_associated_untilt [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsDomain B] [ValuationRing B] {t : B}
    (ht : Associated t.untilt (p : R)) (c : PadicTest p R) :
    Module.Flat B c.TiltRing := by
  have : IsAdicComplete (Ideal.span {t}) B :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := 1) (by simpa using ht.symm.dvd)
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
