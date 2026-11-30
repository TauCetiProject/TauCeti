/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
public import TauCeti.RingTheory.Huber.OpenMapping
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The canonical topology of a finite Banach module

`TauCeti.Huber.IsTateRing.eq_moduleTopology_of_banach` identifies the topology of a complete
normed finite module with `moduleTopology`. It uses the finite-module consequence of the
Tate-ring open mapping theorem, `TauCeti.Huber.IsTateRing.isModuleTopology`. For an ultrametric
normed Tate base, `TauCeti.NormedRing.IsTate.isTateRing` supplies the topological Tate hypothesis.

## References

* C. Johansson and J. Newton, *Extended eigenvarieties for overconvergent cohomology*, §2.1.
* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*, §3.7.3.
-/

public section

namespace TauCeti.Huber.IsTateRing

variable {A M : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [IsTopologicalRing A] [IsTateRing A] [NormedAddCommGroup M] [Module A M]
  [ContinuousSMul A M] [Module.Finite A M] [CompleteSpace M]

/-- The topology induced by a Banach module norm on a finite module `M` over a complete
commutative Tate ring `A` equals `moduleTopology A M`. The scalar action need only be
continuous; the norm need not be ultrametric, and `A` need not be Noetherian. This is the
topology comparison used in Johansson–Newton, §2.1. -/
theorem eq_moduleTopology_of_banach :
    (inferInstance : TopologicalSpace M) = moduleTopology A M := by
  have hM : IsModuleTopology A M := IsTateRing.isModuleTopology
  exact eq_moduleTopology (R := A) (A := M)

end TauCeti.Huber.IsTateRing
