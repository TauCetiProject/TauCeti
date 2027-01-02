/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Torsion

/-!
# Cohomological dimension read on the explicit cohomology

The vanishing predicate `CohomologicalDimensionLE p G n` is stated against Mathlib's continuous
cohomology `continuousCohomology i (ofDiscreteModule ℤ G M)`, while the low-degree theory of
`LowDegree.lean` works with the explicit cocycle models `H¹(G, M)` and `H²(G, M)`. This file
transfers the vanishing through the comparison of `CohomologyComparison.lean`: for a locally
compact group `G` with `cd_p G ≤ 1`, the explicit `H²(G, A)` of every discrete `p`-primary
`G`-module `A` is trivial. For a compact group it suffices that `A` is torsion and that `cd_p G ≤ 1`
for the primes `p` occurring in `A`.

The coefficients live in the universe of `G`: the continuous-cohomology side needs them in a
universe containing that of `G`, and the explicit comparison is stated for coefficients in
exactly that universe.

## Main results

* `TauCeti.CohomologicalDimensionLE.subsingleton_H2`: `cd_p G ≤ 1` kills the explicit `H²` of
  every discrete `p`-primary `G`-module.
* `IsAddTorsion.subsingleton_H2_of_forall_addOrderOf_eq` and
  `TauCeti.subsingleton_H2_of_cohomologicalDimension_le_one`: for compact `G`, the explicit `H²` of
  a discrete torsion module `A` is trivial if `cd_p G ≤ 1` for the primes `p` occurring in `A`, in
  particular if `cd G ≤ 1`.
-/

public section

namespace TauCeti

open ContCohomology

universe u

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- **`cd_p G ≤ 1` kills the explicit `H²`** of every discrete `p`-primary `G`-module. -/
theorem CohomologicalDimensionLE.subsingleton_H2 (hcd : CohomologicalDimensionLE.{u} p G 1)
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A] (hA : IsAddPGroup p A) : Subsingleton (H2 G A) :=
  have := cohomologicalDimensionLE_iff.mp hcd A hA 2 one_lt_two
  (explicitH2AddEquivContinuousCohomology G A).toEquiv.subsingleton

/-- **The explicit `H²` of a torsion module.** Let `A` be a discrete torsion module over a compact
group `G` such that `cd_p G ≤ 1` for every prime `p` which is the order of an element of `A`. Then
`H²(G, A)` is trivial. -/
theorem _root_.IsAddTorsion.subsingleton_H2_of_forall_addOrderOf_eq {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {A : Type u} [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]
    (hA : IsAddTorsion A)
    (h : ∀ p : ℕ, p.Prime → (∃ x : A, addOrderOf x = p) → cohomologicalDimensionAt.{u} p G ≤ 1) :
    Subsingleton (H2 G A) :=
  have := subsingleton_continuousCohomology_of_forall_addOrderOf_eq hA
    (fun p hp hx ↦ mod_cast h p hp hx) one_lt_two
  (explicitH2AddEquivContinuousCohomology G A).toEquiv.subsingleton

/-- **`cd G ≤ 1` kills the explicit `H²`** of every discrete torsion module over a compact
group `G`. -/
theorem subsingleton_H2_of_cohomologicalDimension_le_one {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hcd : cohomologicalDimension.{u} G ≤ 1) {A : Type u} [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A] (hA : IsAddTorsion A) :
    Subsingleton (H2 G A) :=
  hA.subsingleton_H2_of_forall_addOrderOf_eq fun p hp _ ↦
    (cohomologicalDimensionAt_le_cohomologicalDimension p G hp).trans hcd

end TauCeti
