/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Spectral.Basic
public import TauCeti.Topology.Spectral.ConstructibleTopology
public import TauCeti.Topology.Spectral.PatchCriterion
public import TauCeti.Topology.Spectral.SpectralMap

/-!
# Spectrality descends along a surjection that has a basis with compact preimages

Let `f : X → Y` be a continuous surjection from a spectral space `X` to a T₀ space `Y`. If `Y` has
a topological basis whose members have compact preimages under `f`, then `Y` is spectral. This is
the sobriety step for a space that is covered by a spectral space: the topology of `Y` is generated
by sets that are clopen for the topology that `f` induces from the constructible topology of `X`,
and that topology is compact.

The map `f` is then spectral by `TauCeti.isSpectralMap_of_isTopologicalBasis`.
The statement does not ask `f` to be the quotient map of an equivalence relation.

## Main results

* `TauCeti.spectralSpace_of_surjective`: a T₀ space with a topological basis whose preimages under a
  continuous surjection from a spectral space are compact is spectral.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §2.
* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Proposition 3.31.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Spectrality descends along a surjection.** Let `f : X → Y` be a continuous surjection with
`X` spectral and `Y` a T₀ space. If `B` is a topological basis of `Y` and `f ⁻¹' b` is compact for
each `b ∈ B`, then `Y` is spectral. -/
theorem spectralSpace_of_surjective [SpectralSpace X] [T0Space Y] {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) {B : Set (Set Y)} (hB : IsTopologicalBasis B)
    (hpre : ∀ b ∈ B, IsCompact (f ⁻¹' b)) : SpectralSpace Y := by
  -- `Y` is compact in the topology coinduced from the constructible topology of `X`.
  have hcomp : @CompactSpace Y (coinduced f (constructibleTopology X)) :=
    @Function.Surjective.compactSpace X Y (constructibleTopology X)
      (coinduced f (constructibleTopology X)) f
      (@continuous_coinduced_rng X Y f (constructibleTopology X))
      (compactSpace_constructibleTopology X) hsurj
  refine @spectralSpace_of_isClopen_generateFrom Y B (coinduced f (constructibleTopology X)) _
    hB.eq_generateFrom hcomp ?_ _
  intro b hb
  have hcl : IsClopen[constructibleTopology X] (f ⁻¹' b) :=
    (hpre b hb).isClopen_constructibleTopology_of_isOpen ((hB.isOpen hb).preimage hf)
  exact ⟨isClosed_coinduced.mpr hcl.1, isOpen_coinduced.mpr hcl.2⟩

end TauCeti
