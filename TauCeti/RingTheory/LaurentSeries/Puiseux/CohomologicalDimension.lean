/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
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
`TauCeti.absoluteGaloisGroupRestrictEquiv` and `TauCeti.cohomologicalDimension_congr`.

## Main results

* `TauCeti.LaurentSeries.nonempty_absoluteGaloisGroup_continuousMulEquiv_zHat`: the absolute Galois
  group of `K⸨X⸩` is isomorphic to `ℤ̂`.
* `TauCeti.LaurentSeries.cohomologicalDimension_absoluteGaloisGroup`: **`cd Gal(K⸨X⸩ˢ/K⸨X⸩) = 1`**.
* `TauCeti.LaurentSeries.cohomologicalDimensionAt_absoluteGaloisGroup`: `cd_p = 1` for every prime
  `p`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, II.3.3.
-/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- Over an algebraically closed field of characteristic zero, the absolute Galois group of `K⸨X⸩`
is isomorphic to `ℤ̂`, after some choice of a compatible family of primitive roots of unity. -/
theorem nonempty_absoluteGaloisGroup_continuousMulEquiv_zHat :
    Nonempty (AbsoluteGaloisGroup K⸨X⸩ ≃ₜ* zHat.{u}) := by
  obtain ⟨ζ, hζ⟩ := PrimeToPTateModule.exists_forall_isPrimitiveRoot (p := 1) (R := K) fun m ↦
    have : NeZero (m : ℕ) := ⟨m.property.1⟩
    HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  exact ⟨(absoluteGaloisGroupRestrictEquiv K⸨X⸩).symm.trans
    (puiseuxField.absoluteGaloisGroupEquivZHat K ζ hζ)⟩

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
  rw [cohomologicalDimension_congr e, zHat.cohomologicalDimension_eq_one]

end TauCeti.LaurentSeries
