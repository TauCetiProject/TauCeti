/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateFunctor
public import TauCeti.Topology.VectorBundle.FiniteRank.Realification

/-!
# Realification of variable-rank bundle atlases

Regarding a complex bundle of rank `n` as a real bundle of rank `2n` is the bundle operation
`TauCeti.CoordinateFunctor.atlasFunctor` of the continuous coordinate functor
`TauCeti.CoordinateFunctor.realify`, which reads complex matrices in real coordinates. Since
realifying coordinate matrices is additive (`ContinuousLinearMap.realifyCoords_add`), realification
of variable-rank atlases is an additive functor, so it preserves Whitney sums. The base is an
arbitrary topological space and ranks need not be bounded.

## Main results

* The instance `(TauCeti.CoordinateFunctor.realify.atlasFunctor X).Additive`.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974), §3, for continuous
  functors on vector spaces and the bundle operations they induce.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2, for realification of complex bundles.
-/

public section

namespace TauCeti.CoordinateFunctor

universe u

/-- Realification of variable-rank atlases is additive; in particular it preserves Whitney sums. -/
instance (X : Type u) [TopologicalSpace X] : (realify.atlasFunctor X).Additive :=
  realify.atlasFunctor_additive ContinuousLinearMap.realifyCoords_add

end TauCeti.CoordinateFunctor
