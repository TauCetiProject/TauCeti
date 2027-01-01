/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Dendrite.Basic
import TauCeti.Topology.JordanCurve.Monotone
import TauCeti.Topology.Metrizable.ContinuousImage

/-!
# Monotone images of dendrites

A continuous map is called *monotone* if its fibres are preconnected. A Hausdorff space that is the
image of a dendrite under a monotone map is a dendrite.

Neither the assumption on the fibres nor the Hausdorff property can be dropped. The circle is a
continuous image of `[0, 1]`, under a map that identifies the two ends. The indiscrete space with
two points is the image of `[0, 1]` under the map with fibres `{0}` and `(0, 1]`.

## Main results

* `Continuous.dendriteSpace`: a Hausdorff space that is the image of a dendrite under a continuous
  map with preconnected fibres is a dendrite.

The part of the proof that concerns simple closed curves is `IsClosedMap.not_isJordanCurve`. It
needs neither compactness nor metrizability.

## References

* G. T. Whyburn, *Analytic Topology*, AMS Colloquium Publications 28, 1942, Chapter VIII, (6.21).
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992, Exercise 10.52.
-/

public section

open TauCeti

/-- **Monotone images of dendrites are dendrites**: a Hausdorff space that is the image of a
dendrite under a continuous map with preconnected fibres is a dendrite. -/
theorem Continuous.dendriteSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DendriteSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) (hsurj : Function.Surjective f)
    (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) : DendriteSpace Y where
  toCompactSpace := hsurj.compactSpace hf
  toConnectedSpace := hsurj.connectedSpace hf
  toLocallyConnectedSpace := locallyConnectedSpace_of_continuous_surjective hf hsurj
  toMetrizableSpace := hf.metrizableSpace hsurj
  not_isJordanCurve C := hf.isClosedMap.not_isJordanCurve DendriteSpace.not_isJordanCurve
    (fun y _ ↦ hfib y) (Set.subset_range_of_surjective hsurj C)
