/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression

/-!
# The transgression of a discrete group

Let `N` be a normal subgroup of a group `G` carrying the discrete topology, and `M` a topological
`G`-module. Every cochain on `G` is then continuous, so the explicit low-degree model of continuous
cohomology is the cohomology of the abstract group. This file constructs the **transgression**

```text
tg : H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N)
```

for such `G` and proves exactness of the five-term sequence

```text
0 → H¹(G ⧸ N, M ^ N) → H¹(G, M) → H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N) → H²(G, M)
```

at `H¹(N, M)^{G ⧸ N}` and at `H²(G ⧸ N, M ^ N)`. The profinite transgression
(`TauCeti.ContCohomology.transgression`) needs compactness to choose the conjugation primitives
continuously; for a discrete group a set-theoretic section of `G → G ⧸ N` and an arbitrary choice
of primitives give a transgression lift (`exists_isTransgressionLift_of_discreteTopology`). The
class of the descended coboundary of a lift does not depend on the lift or on the representative
(`TauCeti.ContCohomology.IsTransgressionLift.mk_cocycle_eq`), and the exactness arguments are
those of `TauCeti.ContCohomology.IsTransgressionLift.exists_explicitResConj1_eq` and
`TauCeti.ContCohomology.exists_isTransgressionLift_of_explicitInfl2_eq_zero`.

## Main definitions

* `TauCeti.ContCohomology.discreteTransgression`: the transgression of a discrete group.

## Main statements

* `TauCeti.ContCohomology.exists_isTransgressionLift_of_discreteTopology`: every `1`-cocycle on `N`
  with conjugation-invariant class has a transgression lift.
* `TauCeti.ContCohomology.discreteTransgression_eq_mk_cocycle`: the transgression is the class of
  the descended coboundary of any transgression lift of any representative.
* `TauCeti.ContCohomology.fiveTerm_exact_H1N_of_discreteTopology` and
  `TauCeti.ContCohomology.fiveTerm_exact_H2Q_of_discreteTopology`: exactness of the five-term
  sequence at `H¹(N, M)^{G ⧸ N}` and at `H²(G ⧸ N, M ^ N)`.
-/

public section

namespace TauCeti.ContCohomology

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

variable {G M N} in
/-- **Transgression lifts exist for a discrete group.** A `1`-cocycle on a normal subgroup of a
discrete group whose class is conjugation-invariant has a transgression lift: the lift through a
set-theoretic section of `G → G ⧸ N` and an arbitrary choice of conjugation primitives, both
continuous because `G` and `G ⧸ N` are discrete. -/
theorem exists_isTransgressionLift_of_discreteTopology {c : Z1 N M}
    (hc : (c : H1 N M) ∈ H1ConjInvariants G M N) :
    ∃ f : G → M, IsTransgressionLift (c : N → M) f := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
  choose F hF using exists_smul_conj_sub_eq_d0_of_mem_H1ConjInvariants hc
  exact exists_isTransgressionLift_of_section (fun q : G ⧸ N => q.out) (fun q => q.out_eq')
    continuous_of_discreteTopology c.property continuous_of_discreteTopology hF

variable [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- The class of the descended coboundary of a chosen lift of a chosen representative. -/
private noncomputable def discreteTransgressionAux (y : H1ConjInvariants G M N) :
    H2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  let hc : ((QuotientAddGroup.mk_surjective (y : H1 N M)).choose : H1 N M) ∈
      H1ConjInvariants G M N := by
    rw [(QuotientAddGroup.mk_surjective (y : H1 N M)).choose_spec]
    exact y.property
  ((exists_isTransgressionLift_of_discreteTopology hc).choose_spec.cocycle :
    H2 (G ⧸ N) (FixedPoints.addSubgroup N M))

/-- The auxiliary class is that of any lift of any representative. -/
private theorem discreteTransgressionAux_eq (y : H1ConjInvariants G M N) (c : Z1 N M)
    (hc : (c : H1 N M) = y) {f : G → M} (hf : IsTransgressionLift (c : N → M) f) :
    discreteTransgressionAux G M N y = (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :=
  IsTransgressionLift.mk_cocycle_eq _ hf <| H1pi_eq_iff.1 <|
    (QuotientAddGroup.mk_surjective (y : H1 N M)).choose_spec.trans hc.symm

/-- **The transgression of a discrete group** `tg : H¹(N, M)^{G ⧸ N} → H²(G ⧸ N, M ^ N)`: lift a
representative cocycle to `G` through a set-theoretic section, differentiate, and descend to
`G ⧸ N`. The class depends neither on the lift nor on the representative
(`discreteTransgression_eq_mk_cocycle`). -/
noncomputable def discreteTransgression :
    H1ConjInvariants G M N →+ H2 (G ⧸ N) (FixedPoints.addSubgroup N M) where
  toFun := discreteTransgressionAux G M N
  map_zero' := by
    rw [discreteTransgressionAux_eq G M N 0 0 rfl IsTransgressionLift.zero,
      IsTransgressionLift.cocycle_eq_zero _ (map_zero _), QuotientAddGroup.mk_zero]
  map_add' x y := by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (x : H1 N M)
    obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (y : H1 N M)
    obtain ⟨f, hf⟩ := exists_isTransgressionLift_of_discreteTopology (hc ▸ x.property)
    obtain ⟨f', hf'⟩ := exists_isTransgressionLift_of_discreteTopology (hc' ▸ y.property)
    rw [discreteTransgressionAux_eq G M N x c hc hf, discreteTransgressionAux_eq G M N y c' hc' hf',
      discreteTransgressionAux_eq G M N (x + y) (c + c')
        (by rw [QuotientAddGroup.mk_add, hc, hc', AddSubgroup.coe_add]) (hf.add hf'),
      IsTransgressionLift.cocycle_add, QuotientAddGroup.mk_add]

/-- **The transgression through an arbitrary lift.** The transgression of a class is the class of
the descended coboundary of any transgression lift of any representative cocycle. -/
theorem discreteTransgression_eq_mk_cocycle (y : H1ConjInvariants G M N) (c : Z1 N M)
    (hc : (c : H1 N M) = y) {f : G → M} (hf : IsTransgressionLift (c : N → M) f) :
    discreteTransgression G M N y = (hf.cocycle : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :=
  discreteTransgressionAux_eq G M N y c hc hf

/-- **Transgression kills restriction.** A cocycle on `G` is a transgression lift of its
restriction to `N`, with zero coboundary. -/
theorem discreteTransgression_explicitResConj1 (x : H1 G M) :
    discreteTransgression G M N (explicitResConj1 G M N x) = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    set c' := cocyclesMap1 G M N M (ContinuousMonoidHom.subgroupSubtype N) (AddMonoidHom.id M)
      continuous_id (ContinuousMonoidHom.id_subgroupSubtype_smul M N) c
    have hc' : (c' : H1 N M) = explicitResConj1 G M N (c : H1 G M) :=
      (explicitRes1_mk G M N c).symm.trans (coe_explicitResConj1 G M N _).symm
    obtain ⟨f, hf⟩ := exists_isTransgressionLift_of_discreteTopology
      (hc' ▸ (explicitResConj1 G M N (c : H1 G M)).property)
    rw [discreteTransgression_eq_mk_cocycle G M N _ c' hc' hf, IsTransgressionLift.mk_cocycle_eq _
        (IsTransgressionLift.of_mem_Z1 (N := N) c.property) ?_,
      IsTransgressionLift.cocycle_eq_zero _ (d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 c.property).2),
      QuotientAddGroup.mk_zero]
    have hc'' : (c' : N → M) = fun n : N => (c : G → M) n := funext fun n => by simp [c']
    rw [hc'', sub_self]
    exact zero_mem _

/-- **Inflation kills transgression.** The inflation to `H²(G, M)` of a transgressed class is the
class of the coboundary of a cochain on `G`. -/
theorem explicitInfl2_discreteTransgression (y : H1ConjInvariants G M N) :
    explicitInfl2 G M N (discreteTransgression G M N y) = 0 := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (y : H1 N M)
  obtain ⟨f, hf⟩ := exists_isTransgressionLift_of_discreteTopology (hc ▸ y.property)
  rw [discreteTransgression_eq_mk_cocycle G M N y c hc hf]
  exact IsTransgressionLift.explicitInfl2_mk_cocycle _

/-- **Exactness of the five-term sequence at `H¹(N, M) ^ (G ⧸ N)`** for a discrete group: a
conjugation-invariant class has vanishing transgression exactly when it is the restriction of a
class in `H¹(G, M)`. -/
theorem fiveTerm_exact_H1N_of_discreteTopology :
    (explicitResConj1 G M N).range = (discreteTransgression G M N).ker := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact discreteTransgression_explicitResConj1 G M N x
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (y : H1 N M)
  obtain ⟨f, hf⟩ := exists_isTransgressionLift_of_discreteTopology (hc ▸ y.property)
  rw [AddMonoidHom.mem_ker, discreteTransgression_eq_mk_cocycle G M N y c hc hf] at hy
  obtain ⟨x, hx⟩ := hf.exists_explicitResConj1_eq hy
  exact ⟨x, Subtype.ext (hx.trans hc)⟩

/-- **Exactness of the five-term sequence at `H²(G ⧸ N, M ^ N)`** for a discrete group: a class
inflates to zero in `H²(G, M)` exactly when it is a transgression. -/
theorem fiveTerm_exact_H2Q_of_discreteTopology :
    (discreteTransgression G M N).range = (explicitInfl2 G M N).ker := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    exact explicitInfl2_discreteTransgression G M N y
  induction x using QuotientAddGroup.induction_on with | _ z => ?_
  obtain ⟨c, f, hf, hz⟩ := exists_isTransgressionLift_of_explicitInfl2_eq_zero z hx
  exact ⟨⟨(c : H1 N M), hf.mk_mem_H1ConjInvariants⟩,
    (discreteTransgression_eq_mk_cocycle G M N _ c rfl hf).trans hz⟩

end TauCeti.ContCohomology
