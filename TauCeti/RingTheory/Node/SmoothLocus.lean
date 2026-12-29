/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.Basic
import TauCeti.RingTheory.Node.Differential
import TauCeti.RingTheory.Node.Syntomic
import TauCeti.RingTheory.Syntomic.FittingIdeal

/-!
# The smooth locus of the local model of a node

Let `R` be a commutative ring and `a ∈ R`. The algebra `R[x, y] ⧸ (xy - a)` is smooth over `R` at
a prime `p` exactly when `p` does not contain both coordinates. One direction holds because the
algebra is a localization of a polynomial ring where a coordinate is invertible. For the other,
the first Fitting ideal of the module of differentials is `(x, y)`, and for a syntomic algebra of
relative dimension one it cuts out the primes at which the algebra is not smooth.

## Main results

* `TauCeti.NodeAlgebra.isSmoothAt_iff`: `R[x, y] ⧸ (xy - a)` is smooth over `R` at `p` exactly
  when some coordinate is not in `p`.

## References

* The Stacks Project, Section 53.20, *Families of nodal curves*,
  [Tag 0C58](https://stacks.math.columbia.edu/tag/0C58).
-/

public section

namespace TauCeti.NodeAlgebra

variable {R : Type*} [CommRing R] (a : R)

/-- The local model `R[x, y] ⧸ (xy - a)` of a node is smooth over `R` at a prime `p` exactly when
one of the two coordinates is not in `p`. -/
theorem isSmoothAt_iff (p : Ideal (NodeAlgebra R a)) [p.IsPrime] :
    Algebra.IsSmoothAt R p ↔ ∃ k, coord a k ∉ p := by
  refine ⟨fun h ↦ ?_, isSmoothAt_of_coord_notMem a p⟩
  contrapose! h
  refine (Ideal.fittingIdeal_kaehlerDifferential_le_iff_not_isSmoothAt (n := 1) p).mp ?_
  rw [fittingIdeal_differential_one, Ideal.span_le, Set.pair_subset_iff]
  exact ⟨h 0, h 1⟩

end TauCeti.NodeAlgebra
