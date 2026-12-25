/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic

/-!
# The invariant term in the five-term sequence

Let `N` be a normal subgroup of a topological group `G`, and let `M` be a continuous
`G`-module. Conjugation by `G`, together with the action on `M`, acts on the explicit group
`H¹(N, M)`. This file defines the subgroup fixed by that action and proves that restriction

```text
H¹(G, M) → H¹(N, M)
```

lands in it. Thus restriction acquires the codomain needed for the third arrow of the
inflation-restriction-transgression five-term sequence.

Although the invariant subgroup is defined by quantifying over `G`, it is the `G ⧸ N`-invariant
subgroup: elements of `N` act trivially on `H¹(N, M)`. For a cocycle `c` on `G`, invariance of
its restriction is witnessed before quotienting by the identity

```text
g • c(g⁻¹ng) - c(n) = n • c(g) - c(g).
```

The right-hand side is the coboundary of `c(g)`. This is the low-degree cochain calculation
underlying the conjugation-invariance of restriction.

For a subgroup `U` that contains `N`, the invariant classes of the pair `(U, N.subgroupOf U)` are
the classes whose images in `H¹(N, M)` are fixed by `U`
(`TauCeti.ContCohomology.mem_H1ConjInvariants_subgroupOf_iff`).

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.6.7).
* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.
-/

public section

namespace TauCeti.ContCohomology

universe uG uM

variable (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (N : Subgroup G) [N.Normal]

/-- The subgroup of `H¹(N, M)` fixed by conjugation by `G` and the corresponding action on
coefficients. Since elements of `N` act trivially, this is equivalently the invariant subgroup
for the induced `G ⧸ N`-action. -/
def H1ConjInvariants : AddSubgroup (H1 N M) where
  carrier := {x | ∀ g : G, explicitConj1 N g x = x}
  zero_mem' g := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  neg_mem' {x} hx g := by rw [map_neg, hx g]

/-- A class belongs to `H1ConjInvariants` exactly when every conjugation map fixes it. -/
@[simp]
theorem mem_H1ConjInvariants_iff {x : H1 N M} :
    x ∈ H1ConjInvariants G M N ↔ ∀ g : G, explicitConj1 N g x = x :=
  Iff.rfl

/-- A class in `H¹(N.subgroupOf U, M)` is fixed by conjugation by `U` if and only if the class of
`H¹(N, M)` that corresponds to it is fixed by every element of `U`. -/
theorem mem_H1ConjInvariants_subgroupOf_iff {U : Subgroup G} (hNU : N ≤ U)
    (x : H1 (N.subgroupOf U) M) :
    x ∈ H1ConjInvariants U M (N.subgroupOf U) ↔
      ∀ u : U, (u : G) • h1SubgroupOfEquiv G M N hNU x = h1SubgroupOfEquiv G M N hNU x := by
  rw [mem_H1ConjInvariants_iff]
  refine forall_congr' fun u => ?_
  rw [explicitConj1_apply_eq_smul, ← h1SubgroupOfEquiv_smul (M := M) N hNU u x,
    (h1SubgroupOfEquiv G M N hNU).injective.eq_iff]

variable {G M N} in
/-- A conjugation-invariant class in `H¹(N, M)` is represented by cocycles whose conjugates are
cohomologous to them: for each `g`, conjugating by `g` changes a representative by a
coboundary. -/
theorem exists_smul_conj_sub_eq_d0_of_mem_H1ConjInvariants {c : Z1 N M}
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) (g : G) :
    ∃ m : M, ∀ n : N,
      g • (c : N → M) (N.inverseConjugationHom g n) - (c : N → M) n = d0 N M m n := by
  have h := (mem_H1ConjInvariants_iff G M N).1 hc g
  rw [explicitConj1_apply_eq_smul, smul_mk, H1pi_eq_iff, mem_B1_iff] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun n => ?_⟩
  rw [d0_apply, hm n, Pi.sub_apply, cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply]

/-- Restriction of a first cohomology class to a normal subgroup is invariant under conjugation.

On a cocycle representative `c`, conjugation changes the restricted cocycle by the coboundary
of `c g`. -/
theorem explicitRes1_mem_conjInvariants (x : H1 G M) :
    explicitRes1 G M N x ∈ H1ConjInvariants G M N := by
  rw [mem_H1ConjInvariants_iff]
  intro g
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitRes1_mk, explicitConj1_apply_eq_smul, smul_mk]
    simpa only [explicitRes1_mk, explicitMap1_mk] using
      explicitMap1_explicitRes1_of_conj G M N N g (N.inverseConjugationHom g)
        (by simp) (DistribSMul.toAddMonoidHom M g) (fun _ => rfl) (c : H1 G M)

/-- Restriction in degree one, with codomain restricted to the conjugation-invariant subgroup.
This is the third arrow in the inflation-restriction-transgression five-term sequence. -/
noncomputable def explicitResConj1 : H1 G M →+ H1ConjInvariants G M N :=
  (explicitRes1 G M N).codRestrict (H1ConjInvariants G M N)
    (explicitRes1_mem_conjInvariants G M N)

/-- The invariant-valued restriction map has the usual restriction map as its underlying value. -/
@[simp]
theorem coe_explicitResConj1 (x : H1 G M) :
    (explicitResConj1 G M N x : H1 N M) = explicitRes1 G M N x :=
  by simp only [explicitResConj1, AddMonoidHom.codRestrict_apply]

/-- The inflation-restriction sequence remains exact when restriction is given its natural
conjugation-invariant codomain. -/
theorem explicitInfResConj_exact
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] :
    (explicitInfl1 G M N).range = (explicitResConj1 G M N).ker := by
  rw [explicitInfRes_exact]
  ext x
  simp only [AddMonoidHom.mem_ker]
  constructor
  · intro hx
    apply Subtype.ext
    simpa only [coe_explicitResConj1, ZeroMemClass.coe_zero] using hx
  · intro hx
    have := congrArg Subtype.val hx
    simpa only [coe_explicitResConj1, ZeroMemClass.coe_zero] using this

end TauCeti.ContCohomology
