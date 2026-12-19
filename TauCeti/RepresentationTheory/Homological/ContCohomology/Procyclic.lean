/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# First cohomology of topologically cyclic groups

A continuous cocycle on a topologically cyclic group with `T₁` coefficients is determined by
its value on a generator. If `g - 1` acts surjectively, this value is the value of a coboundary,
so `H¹` vanishes. Surjectivity, rather than bijectivity, is useful for divisible torsion
coefficients, like `ℚ_p/ℤ_p` with a nontrivial scalar action. For finite cyclic groups, see
`TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCyclic`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  (1.7.7) (cohomology of procyclic groups).
-/

public section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- If `g` topologically generates `G` and `g - 1` acts surjectively on the coefficients,
then the first continuous cohomology of `G` vanishes. -/
theorem subsingleton_H1_of_dense_zpowers_of_surjective {g : G}
    (hg : Dense (Subgroup.zpowers g : Set G))
    (hs : Function.Surjective fun m : M ↦ g • m - m) : Subsingleton (H1 G M) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨m, hm⟩ := hs (c.val g)
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    have heq : d0 G M m = c.val :=
      eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top (s := {g})
        (B1_le_Z1 G M (d0_mem_B1 m)) c.property
        (by rwa [← Subgroup.zpowers_eq_closure, ← Subgroup.dense_iff_topologicalClosure_eq_top])
        (fun a ha ↦ (Set.mem_singleton_iff.mp ha).symm ▸ (d0_apply m g).trans hm)
    exact ⟨m, fun a ↦ (d0_apply m a).symm.trans (congrFun heq a)⟩

end TauCeti.ContCohomology
