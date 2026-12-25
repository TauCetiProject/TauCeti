/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm

/-!
# The norm on conjugation-invariant classes

Let `N` be a normal subgroup of a topological group `G`, let `U` be a subgroup of finite index with
`N ≤ U`, and let `M` be a topological `G`-module. The group `G` acts on `H¹(N, M)` by conjugation.
This file defines the norm from the classes fixed by `U` to the classes fixed by `G`: the sum of the
translates by representatives of `G ⧸ U`. The subgroup `U` need not be normal.

## Main definitions

* `TauCeti.ContCohomology.h1ConjInvariantsNorm`: the norm `H¹(N, M)^U → H¹(N, M)^G`.

## Main statements

* `TauCeti.ContCohomology.mem_H1ConjInvariants_subgroupOf_iff`: the classes in the domain of the
  norm are those whose images in `H¹(N, M)` are fixed by `U`.
* `TauCeti.ContCohomology.coe_h1ConjInvariantsNorm`: the norm is the sum of the translates, for
  every system of representatives of `G ⧸ U`.
-/

public section

namespace TauCeti.ContCohomology

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal] {U : Subgroup G}
  [U.FiniteIndex] (hNU : N ≤ U)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

omit [U.FiniteIndex] in
/-- A class in `H¹(N.subgroupOf U, M)` is fixed by conjugation by `U` if and only if the class of
`H¹(N, M)` that corresponds to it is fixed by every element of `U`. -/
theorem mem_H1ConjInvariants_subgroupOf_iff (x : H1 (N.subgroupOf U) M) :
    x ∈ H1ConjInvariants U M (N.subgroupOf U) ↔
      ∀ u : U, (u : G) • h1SubgroupOfEquiv G M N hNU x = h1SubgroupOfEquiv G M N hNU x := by
  rw [mem_H1ConjInvariants_iff]
  refine forall_congr' fun u => ?_
  rw [explicitConj1_apply_eq_smul, ← h1SubgroupOfEquiv_smul (M := M) N hNU u x,
    (h1SubgroupOfEquiv G M N hNU).injective.eq_iff]

/-- **The norm** `N_{H/H'} : H¹(N, M)^{H'} → H¹(N, M)^H` for `H = G ⧸ N` and the image `H'` of `U`
in `H`. It sends a class fixed by `U` to the sum of its translates by representatives of `G ⧸ U`
(`coe_h1ConjInvariantsNorm`), so it is the degree-zero corestriction of the `G`-module
`H¹(N, M)`. -/
noncomputable def h1ConjInvariantsNorm :
    H1ConjInvariants U M (N.subgroupOf U) →+ H1ConjInvariants G M N :=
  ((AddSubgroup.subtype _).codRestrict (H1ConjInvariants G M N) fun x : H0 G (H1 N M) =>
      (mem_H1ConjInvariants_iff G M N).2 fun g => by
        rw [explicitConj1_apply_eq_smul]
        exact (FixedPoints.mem_addSubgroup G _ _).1 x.property g).comp <|
    (explicitCor0 G (H1 N M) U).comp <|
      ((h1SubgroupOfEquiv G M N hNU).toAddMonoidHom.comp (AddSubgroup.subtype _)).codRestrict
        (H0 U (H1 N M)) fun x => (FixedPoints.mem_addSubgroup U _ _).2 fun u =>
          (mem_H1ConjInvariants_subgroupOf_iff G M N hNU x).1 x.property u

/-- The norm of a class is the sum of its translates, for every system `t` of representatives of
`G ⧸ U`. -/
theorem coe_h1ConjInvariantsNorm (t : G ⧸ U → G)
    (ht : ∀ q : G ⧸ U, (QuotientGroup.mk (t q) : G ⧸ U) = q)
    (x : H1ConjInvariants U M (N.subgroupOf U)) :
    (h1ConjInvariantsNorm G M N hNU x : H1 N M) =
      ∑ q : G ⧸ U, t q • h1SubgroupOfEquiv G M N hNU x := by
  simp only [h1ConjInvariantsNorm, explicitCor0_eq_transversal G (H1 N M) U t ht,
    AddMonoidHom.comp_apply, AddMonoidHom.codRestrict_apply, AddSubgroup.subtype_apply,
    coe_explicitCor0Transversal, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]

end TauCeti.ContCohomology
