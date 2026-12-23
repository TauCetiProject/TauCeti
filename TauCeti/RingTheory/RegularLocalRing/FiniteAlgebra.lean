/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.CohenMacaulay.Basic
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness

/-!
# Regularity detected by a finite extension

For a finite injective ring map into a regular local ring, the source is regular local
exactly when the target is free over it. In particular, if a regular local ring is finite
over its ring of invariants, one can test regularity of the quotient by computing the
module of the covering ring over the invariants. This step in the regularity criterion
for invariant rings works in mixed characteristic and requires no tameness assumption.

The forward implication only needs a Cohen–Macaulay local target. It uses miracle flatness
(Stacks Project, Tag 00R4) with a zero-dimensional closed fibre. The converse uses
faithfully flat descent of regularity.

## References

* B. Edixhoven, *Minimal resolution and stable reduction of X₀(N)*, §1.1.4,
  for the application to Serre's criterion for regular invariant rings.
-/

public section

namespace TauCeti.Algebra

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [FaithfulSMul R S]

/-- A finite faithful local Cohen–Macaulay algebra over a regular local ring is free. -/
theorem free_of_isCohenMacaulay_of_finite [IsRegularLocalRing R] [IsLocalRing S]
    (hS : Module.IsCohenMacaulay S S) : Module.Free R S := by
  have : IsNoetherianRing S := .of_finite R S
  have : Module.Flat R S := flat_of_isCohenMacaulay hS (by
    rw [ringKrullDim_quotient_map_maximalIdeal_eq_zero, add_zero]
    exact ringKrullDim_eq_of_isIntegral_of_faithfulSMul)
  exact Module.free_of_flat_of_isLocalRing

/-- If a regular local ring `S` is finite over a subring `R`, then `R` is regular local
if and only if `S` is free as an `R`-module. This applies in particular to
`R = FixedPoints.subring S G` for a group acting on `S`. -/
theorem isRegularLocalRing_iff_free_of_finite [IsRegularLocalRing S] :
    IsRegularLocalRing R ↔ Module.Free R S := by
  constructor
  · intro hR
    exact free_of_isCohenMacaulay_of_finite R S IsRegularLocalRing.isCohenMacaulay
  · intro hfree
    exact IsRegularLocalRing.of_flat_of_isLocalHom (S := S)

end TauCeti.Algebra
