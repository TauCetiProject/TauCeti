/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Intersection
public import TauCeti.Topology.Algebra.PointTopology.Dynamic
import TauCeti.Topology.Algebra.Group.Subgroup.LocallyCompact
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Limit homomorphisms for nested dynamic parabolic subgroups

Let `λ` and `μ` be cocharacters of an affine group `G` over `R`, and let `A` be a topological
`R`-algebra. Suppose that `P(μ)(A) ≤ P(λ)(A)` and `U(λ)(A) ≤ U(μ)(A)`, as for two nested parabolic
subgroups of a reductive group and their unipotent radicals. Then `P(μ) ∩ Z(λ)` is a subgroup of the
Levi subgroup `Z(λ)` of `P(λ)`, and it is a parabolic subgroup of `Z(λ)` in the reductive case. The
limit for `λ` maps `P(μ)(A)` to `(P(μ) ∩ Z(λ))(A)`, the limit for `μ` maps `(P(μ) ∩ Z(λ))(A)` onto
`Z(μ)(A)`, and the composite is the limit for `μ`. This file defines both as continuous
homomorphisms.

## Main definitions

* `TauCeti.Cocharacter.leviLimitToLevi`: the limit for `μ` as a continuous homomorphism
  `(P(μ) ∩ Z(λ))(A) → Z(μ)(A)`.
* `TauCeti.Cocharacter.limitRestrict`: the limit for `λ` as a continuous homomorphism
  `P(μ)(A) → (P(μ) ∩ Z(λ))(A)`.

## Main results

* `TauCeti.Cocharacter.leviLimitToLevi_eq_of_eq_limitToLevi`: the limit for `μ` can be taken in
  stages.
* `TauCeti.Cocharacter.leviLimitToLevi_surjective`: the limit for `μ` maps `(P(μ) ∩ Z(λ))(A)` onto
  `Z(μ)(A)`.
* `TauCeti.Cocharacter.locallyCompactSpace_unipotent_subgroupOf_levi`: `(U(μ) ∩ Z(λ))(A)` is locally
  compact if `U(μ)(A)` is.
-/

public section

open TauCeti.PointTopology

namespace TauCeti.Cocharacter

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [TopologicalSpace A] {l m : H →ₐc[R] LaurentPolynomial R}

variable (A l m) in
/-- The limit for `μ` on the points of `P(μ) ∩ Z(λ)`, as a continuous homomorphism to `Z(μ)(A)`. It
is the projection of this parabolic subgroup of `Z(λ)` onto its Levi quotient. -/
noncomputable def leviLimitToLevi : (parabolic A m).subgroupOf (levi A l) →ₜ* levi A m :=
  (continuousLimitToLevi A m).comp
    { toMonoidHom := (levi A l).subtype.subgroupComap (parabolic A m)
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }

/-- The value of `leviLimitToLevi` at a point is the limit of this point for `μ`. -/
theorem leviLimitToLevi_apply (g : (parabolic A m).subgroupOf (levi A l)) :
    leviLimitToLevi A l m g = limitToLevi A m ⟨g, Subgroup.mem_subgroupOf.1 g.property⟩ :=
  congrFun (coe_continuousLimitToLevi m) _

/-- **Limits in stages**, for the limits with values in the Levi subgroups: if `U(λ)(A) ≤ U(μ)(A)`
and `g` is the limit for `λ` of a point `p` of `P(μ)(A)`, then the limits of `g` and `p` for `μ`
agree. -/
theorem leviLimitToLevi_eq_of_eq_limitToLevi (h : unipotent A l ≤ unipotent A m) {p : parabolic A l}
    (hp : p.val ∈ parabolic A m) {g : (parabolic A m).subgroupOf (levi A l)}
    (hg : g.val = limitToLevi A l p) : leviLimitToLevi A l m g = limitToLevi A m ⟨p, hp⟩ := by
  refine Subtype.ext ?_
  rw [leviLimitToLevi_apply, coe_limitToLevi_apply, coe_limitToLevi_apply,
    ← limit_limit_of_unipotent_le h p hp]
  exact congrArg _ (Subtype.ext ((congrArg Subtype.val hg).trans (coe_limitToLevi_apply A l p)))

/-- The limit for `μ` maps `(P(μ) ∩ Z(λ))(A)` onto `Z(μ)(A)` if `P(μ)(A) ≤ P(λ)(A)` and
`U(λ)(A) ≤ U(μ)(A)`. -/
theorem leviLimitToLevi_surjective (hP : parabolic A m ≤ parabolic A l)
    (hU : unipotent A l ≤ unipotent A m) : Function.Surjective (leviLimitToLevi A l m) := fun z ↦
  have hz : z.val ∈ parabolic A m := levi_le_parabolic z.property
  -- The limit of `z` for `λ` is a preimage.
  ⟨⟨_, (limitToLevi_mem_parabolic_subgroupOf_iff hU ⟨z, hP hz⟩).2 hz⟩,
    (leviLimitToLevi_eq_of_eq_limitToLevi hU hz rfl).trans <|
      Subtype.ext ((coe_limitToLevi_apply A m _).trans (limit_of_mem_levi z.property))⟩

/-- The limit for `λ`, as a continuous homomorphism from `P(μ)(A)` to `(P(μ) ∩ Z(λ))(A)`. -/
noncomputable def limitRestrict (hP : parabolic A m ≤ parabolic A l)
    (hU : unipotent A l ≤ unipotent A m) :
    parabolic A m →ₜ* (parabolic A m).subgroupOf (levi A l) where
  toMonoidHom := ((limitToLevi A l).comp (Subgroup.inclusion hP)).codRestrict _ fun g ↦
    (limitToLevi_mem_parabolic_subgroupOf_iff hU _).2 g.property
  continuous_toFun := by
    have h := map_continuous (continuousLimitToLevi A l)
    rw [coe_continuousLimitToLevi] at h
    exact (h.comp (continuous_inclusion hP)).subtype_mk _

/-- The underlying point of `limitRestrict hP hU g` is the limit of `g` for `λ`. -/
@[simp]
theorem coe_limitRestrict (hP : parabolic A m ≤ parabolic A l)
    (hU : unipotent A l ≤ unipotent A m) (g : parabolic A m) :
    (limitRestrict hP hU g : levi A l) = limitToLevi A l (Subgroup.inclusion hP g) :=
  (rfl)

/-- The group `(U(μ) ∩ Z(λ))(A)` is locally compact if the points of the coordinate ring of `U(μ)`
are. -/
instance locallyCompactSpace_unipotent_subgroupOf_levi [T1Space A]
    [LocallyCompactSpace (unipotent A m)] :
    LocallyCompactSpace ((unipotent A m).subgroupOf (levi A l)) :=
  Subgroup.locallyCompactSpace_subgroupOf_of_isClosed <| by
    rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of R A)]
    exact isClosed_quotientPointsSubgroup A (.of R H) _

end TauCeti.Cocharacter
