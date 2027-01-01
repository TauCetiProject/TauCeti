/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RingTheory.LaurentSeries.Puiseux.AbsoluteGalois
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension

/-!
# The cohomological dimension of `K⸨X⸩`

Let `K` be an algebraically closed field of characteristic zero, for instance `ℂ`. The absolute
Galois group of `K⸨X⸩` is isomorphic to `ℤ̂`, so its cohomological dimension is one, and so is its
`p`-cohomological dimension for every prime `p`.

The results are stated for `TauCeti.AbsoluteGaloisGroup K⸨X⸩`, the automorphism group of a separable
closure. They transfer to Mathlib's `Field.absoluteGaloisGroup K⸨X⸩` by
`TauCeti.absoluteGaloisGroupRestrictEquiv` and `ContinuousMulEquiv.cohomologicalDimension_congr`.

## Main results

* `TauCeti.LaurentSeries.cohomologicalDimension_absoluteGaloisGroup`: **`cd Gal(K⸨X⸩ˢ/K⸨X⸩) = 1`**.
* `TauCeti.LaurentSeries.cohomologicalDimensionAt_absoluteGaloisGroup`: `cd_p = 1` for every prime
  `p`.
* `TauCeti.LaurentSeries.cohomologicalDimensionAt_absoluteGaloisGroup_le_one`: `cd_p ≤ 1` for every
  `p ≠ 0`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, II.3.3.
-/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- **The `p`-cohomological dimension of `K⸨X⸩` is at most one**, for `K` algebraically closed of
characteristic zero and every `p ≠ 0`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one {p : ℕ} (hp : p ≠ 0) :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K⸨X⸩) ≤ 1 := by
  obtain ⟨e⟩ := nonempty_absoluteGaloisGroup_continuousMulEquiv_zHat K
  exact (cohomologicalDimensionAt_congr e).trans_le (zHat.cohomologicalDimensionAt_le_one hp)

/-- **The `p`-cohomological dimension of `K⸨X⸩` is one**, for `K` algebraically closed of
characteristic zero and every prime `p`. -/
@[simp]
theorem cohomologicalDimensionAt_absoluteGaloisGroup (p : ℕ) [Fact p.Prime] :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K⸨X⸩) = 1 := by
  obtain ⟨e⟩ := nonempty_absoluteGaloisGroup_continuousMulEquiv_zHat K
  rw [cohomologicalDimensionAt_congr e, zHat.cohomologicalDimensionAt_eq_one]

/-- **The cohomological dimension of `K⸨X⸩` is one**, for `K` algebraically closed of characteristic
zero. -/
@[simp]
theorem cohomologicalDimension_absoluteGaloisGroup :
    cohomologicalDimension.{u} (AbsoluteGaloisGroup K⸨X⸩) = 1 := by
  obtain ⟨e⟩ := nonempty_absoluteGaloisGroup_continuousMulEquiv_zHat K
  rw [e.cohomologicalDimension_congr, zHat.cohomologicalDimension_eq_one]

end TauCeti.LaurentSeries
