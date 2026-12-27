/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Free.EmbeddingProblem
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.GroupExtension
import TauCeti.Topology.Algebra.Group.Profinite.Free.PadicInt
import TauCeti.Topology.Algebra.Group.Profinite.Free.ULift

/-!
# The cohomological dimension of a free pro-`p` group is at most one

Let `F = freeProP p X` be the free pro-`p` group on a type `X`. It is projective
(`TauCeti.isProjective_of_hasPGroupSolutions` at `TauCeti.hasPGroupSolutions_freeProP`), and a
projective pro-`p` group has `p`-cohomological dimension at most one
(`TauCeti.IsProjective.cohomologicalDimensionAt_le_one`): its second continuous cohomology
vanishes on every finite discrete `p`-primary module, because every profinite extension of it by
such a module splits, and the `p`-cohomological dimension of a compact group is detected in degree
two on finite coefficients. Hence `cd_p F ≤ 1`.

No finiteness of `X` is needed. This is the converse direction, for the free pro-`p` groups
themselves, of Serre's theorem
`TauCeti.IsProP.nonempty_continuousMulEquiv_freeProP_of_cohomologicalDimensionAt_le_one`, which
recovers a topologically finitely generated pro-`p` group with `cd_p ≤ 1` as a free pro-`p` group.

The additive group of `ℤ_p` is free pro-`p` on one generator, so `cd_p G ≤ cd_p (ker φ) + 1` for a
continuous homomorphism `φ` from a profinite group `G` to `ℤ_p`.

## Main results

* `TauCeti.freeProP.cohomologicalDimensionAt_le_one`: **`cd_p F ≤ 1`** for a free pro-`p` group.
* `TauCeti.cohomologicalDimensionAt_le_ker_add_one`: `cd_p G ≤ cd_p (ker φ) + 1` for a continuous
  homomorphism `φ : G → ℤ_p`.

## References

* J.-P. Serre, *Galois Cohomology*, Ch. I, §4.2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. III, §5.
* H. Koch, *Galois Theory of `p`-Extensions*, Springer (2002), Ch. 4.
-/

public section

namespace TauCeti

universe u

variable {p : ℕ} {X : Type u}

namespace freeProP

/-- **The cohomological dimension of a free pro-`p` group is at most one**: `cd_p F ≤ 1` for
`F = freeProP p X`, on any type `X` and for `p ≠ 0`. -/
theorem cohomologicalDimensionAt_le_one (hp : p ≠ 0) :
    cohomologicalDimensionAt.{u} p (freeProP p X) ≤ 1 :=
  IsProjective.cohomologicalDimensionAt_le_one hp
    (isProjective_of_hasPGroupSolutions (hasPGroupSolutions_freeProP p X)) (isProP_freeProP p X)

end freeProP

/-- **A continuous homomorphism to `ℤ_p` accounts for at most one cohomological dimension**:
`cd_p G ≤ cd_p (ker φ) + 1` for a continuous homomorphism `φ` from a profinite group `G` to the
additive group of `ℤ_p`. -/
theorem cohomologicalDimensionAt_le_ker_add_one [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (φ : G →ₜ* Multiplicative ℤ_[p]) :
    cohomologicalDimensionAt.{u} p G ≤
      cohomologicalDimensionAt.{u} p φ.toMonoidHom.ker + 1 := by
  -- `ℤ_p` is free pro-`p` on one generator, which is placed in the universe of `G`
  let e : Multiplicative ℤ_[p] ≃ₜ* freeProP p (ULift.{u} Unit) :=
    ((freeProP.uliftEquiv p Unit).trans (freeProP.equivPadicInt p Unit)).symm
  let ψ : G →ₜ* freeProP p (ULift.{u} Unit) := e.toContinuousMonoidHom.comp φ
  have hker : ψ.toMonoidHom.ker = φ.toMonoidHom.ker := by
    ext g
    simp [ψ, MonoidHom.mem_ker]
  rw [← hker]
  exact (cohomologicalDimensionAt_le_ker_add ψ).trans
    (add_le_add_right (freeProP.cohomologicalDimensionAt_le_one (Fact.out : p.Prime).ne_zero) _)

end TauCeti
