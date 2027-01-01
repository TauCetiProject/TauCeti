/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Intersection
public import TauCeti.Topology.Algebra.PointTopology.Dynamic.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Algebra.Group.OpenQuotient
import TauCeti.Topology.Algebra.Group.Subgroup.LocallyCompact

/-!
# Limit homomorphisms for nested dynamic parabolic subgroups

Let `λ` and `μ` be cocharacters of an affine group `G` over `R`, and let `A` be an `R`-algebra with
a topology. Suppose that `P(μ)(A) ≤ P(λ)(A)` and `U(λ)(A) ≤ U(μ)(A)`. The limit for `λ` maps
`P(μ)(A)` to the points of the subgroup `P(μ) ∩ Z(λ)` of the Levi subgroup `Z(λ)` of `P(λ)`, the
limit for `μ` maps `(P(μ) ∩ Z(λ))(A)` onto `Z(μ)(A)`, and the composite is the limit for `μ`. This
file defines both as continuous homomorphisms.

The assumptions hold if `G` is reductive, `P(λ)` and `P(μ)` are parabolic subgroups, and
`P(μ) ≤ P(λ)` as subgroup schemes. Then `P(μ) ∩ Z(λ)` is a parabolic subgroup of `Z(λ)`. The
inclusions on `A`-points for a single algebra `A` do not imply this.

The constructions are modelled on `TauCeti.leviSubgroupLeviProjection` and
`TauCeti.leviProjectionRestrict` in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection`, for the standard parabolic
subgroups of `GL m R`.

## Main definitions

* `TauCeti.Cocharacter.leviLimitToLevi`: the limit for `μ` as a continuous homomorphism
  `(P(μ) ∩ Z(λ))(A) → Z(μ)(A)`.
* `TauCeti.Cocharacter.limitRestrict`: the limit for `λ` as a continuous homomorphism
  `P(μ)(A) → (P(μ) ∩ Z(λ))(A)`.

## Main results

* `TauCeti.Cocharacter.leviLimitToLevi_limitRestrict`: the limit for `μ` can be taken in stages.
* `TauCeti.Cocharacter.leviLimitToLevi_eq_one_iff`: the kernel of `leviLimitToLevi` is
  `(U(μ) ∩ Z(λ))(A)`.
* `TauCeti.Cocharacter.leviLimitToLevi_surjective`: the limit for `μ` maps `(P(μ) ∩ Z(λ))(A)` onto
  `Z(μ)(A)`.
* `TauCeti.Cocharacter.isOpenQuotientMap_leviLimitToLevi`: this map is an open quotient map if the
  multiplication of `G(A)` is separately continuous.
* `TauCeti.Cocharacter.locallyCompactSpace_unipotent_subgroupOf_levi`: `(U(μ) ∩ Z(λ))(A)` is locally
  compact if `A` is T1 and `U(μ)(A)` is locally compact.
-/

public section

open Topology TauCeti.PointTopology

namespace TauCeti.Cocharacter

section Limits

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommSemiring A]
  [Algebra R A] [TopologicalSpace A] {l m : H →ₐc[R] LaurentPolynomial R}

variable (A l m) in
/-- The limit for `μ` on the points of `P(μ) ∩ Z(λ)`, as a continuous homomorphism to `Z(μ)(A)`. For
nested parabolic subgroups `P(μ) ≤ P(λ)` of a reductive group it is the projection of the parabolic
subgroup `P(μ) ∩ Z(λ)` of `Z(λ)` onto its Levi quotient. -/
noncomputable def leviLimitToLevi : (parabolic A m).subgroupOf (levi A l) →ₜ* levi A m :=
  (continuousLimitToLevi A m).comp
    ((ContinuousMonoidHom.subgroupSubtype (levi A l)).subgroupComap (parabolic A m))

/-- The underlying point of `leviLimitToLevi A l m g` is the limit of `g` for `μ`. -/
@[simp]
theorem coe_leviLimitToLevi (g : (parabolic A m).subgroupOf (levi A l)) :
    (leviLimitToLevi A l m g : WithConv (H →ₐ[R] A)) =
      limit A m ⟨g, Subgroup.mem_subgroupOf.1 g.property⟩ := by
  rw [← coe_limitToLevi_apply, ← m.coe_continuousLimitToLevi]
  exact congrArg (fun p ↦ (continuousLimitToLevi A m p : WithConv (H →ₐ[R] A)))
    (Subtype.ext (ContinuousMonoidHom.subgroupComap_apply_coe
      (ContinuousMonoidHom.subgroupSubtype (levi A l)) (parabolic A m) g))

/-- The kernel of `leviLimitToLevi` consists of the points of `U(μ) ∩ Z(λ)`. -/
@[simp]
theorem leviLimitToLevi_eq_one_iff {g : (parabolic A m).subgroupOf (levi A l)} :
    leviLimitToLevi A l m g = 1 ↔ (g : WithConv (H →ₐ[R] A)) ∈ unipotent A m := by
  rw [Subtype.ext_iff, coe_leviLimitToLevi, ← coe_limitToLevi_apply, ← Subtype.ext_iff,
    limitToLevi_eq_one_iff]

/-- The limit for `λ`, as a continuous homomorphism from `P(μ)(A)` to `(P(μ) ∩ Z(λ))(A)`, if
`U(λ)(A) ≤ P(μ)(A) ≤ P(λ)(A)`. -/
noncomputable def limitRestrict (hP : parabolic A m ≤ parabolic A l)
    (hU : unipotent A l ≤ parabolic A m) :
    parabolic A m →ₜ* (parabolic A m).subgroupOf (levi A l) where
  toMonoidHom := ((limitToLevi A l).comp (Subgroup.inclusion hP)).codRestrict _ fun g ↦
    (limitToLevi_mem_subgroupOf_iff hU _).2 g.property
  continuous_toFun := by
    have h := map_continuous (continuousLimitToLevi A l)
    rw [l.coe_continuousLimitToLevi] at h
    exact (h.comp (continuous_inclusion hP)).subtype_mk _

/-- The underlying point of `limitRestrict hP hU g` is the limit of `g` for `λ`. -/
@[simp]
theorem coe_limitRestrict (hP : parabolic A m ≤ parabolic A l)
    (hU : unipotent A l ≤ parabolic A m) (g : parabolic A m) :
    (limitRestrict hP hU g : levi A l) = limitToLevi A l (Subgroup.inclusion hP g) :=
  (rfl)

/-- **Limits in stages**, for the limits with values in the Levi subgroups: the limit for `λ`
followed by the limit for `μ` is the limit for `μ`. -/
@[simp]
theorem leviLimitToLevi_limitRestrict (hP : parabolic A m ≤ parabolic A l)
    (hU : unipotent A l ≤ unipotent A m) (g : parabolic A m) :
    leviLimitToLevi A l m (limitRestrict hP (hU.trans unipotent_le_parabolic) g) =
      limitToLevi A m g := by
  refine Subtype.ext ?_
  rw [coe_leviLimitToLevi, coe_limitToLevi_apply]
  have h : ((limitRestrict hP (hU.trans unipotent_le_parabolic) g : levi A l) :
      WithConv (H →ₐ[R] A)) = limit A l (Subgroup.inclusion hP g) := by
    rw [coe_limitRestrict, coe_limitToLevi_apply]
  exact (congrArg (limit A m) (Subtype.ext h)).trans
    (limit_limit_of_unipotent_le hU (Subgroup.inclusion hP g) g.property)

/-- The limit for `μ` maps `(P(μ) ∩ Z(λ))(A)` onto `Z(μ)(A)` if `P(μ)(A) ≤ P(λ)(A)` and
`U(λ)(A) ≤ U(μ)(A)`. -/
theorem leviLimitToLevi_surjective (hP : parabolic A m ≤ parabolic A l)
    (hU : unipotent A l ≤ unipotent A m) : Function.Surjective (leviLimitToLevi A l m) := fun z ↦
  -- The limit of `z` for `λ` is a preimage.
  ⟨limitRestrict hP (hU.trans unipotent_le_parabolic) (leviToParabolic A m z), by
    rw [leviLimitToLevi_limitRestrict hP hU, limitToLevi_leviToParabolic]⟩

/-- **The limit homomorphism `(P(μ) ∩ Z(λ))(A) → Z(μ)(A)` is an open quotient map** if
`P(μ)(A) ≤ P(λ)(A)` and `U(λ)(A) ≤ U(μ)(A)`, and if the multiplication of `G(A)` is separately
continuous, for instance if `A` is a topological semiring. The limit for `λ` on `Z(μ)(A)` is a
continuous section. -/
theorem isOpenQuotientMap_leviLimitToLevi [SeparatelyContinuousMul (WithConv (H →ₐ[R] A))]
    (hP : parabolic A m ≤ parabolic A l) (hU : unipotent A l ≤ unipotent A m) :
    IsOpenQuotientMap (leviLimitToLevi A l m) :=
  have h : IsQuotientMap
      (leviLimitToLevi A l m : (parabolic A m).subgroupOf (levi A l) →* levi A m) :=
    IsQuotientMap.of_inverse
      ((map_continuous (limitRestrict hP (hU.trans unipotent_le_parabolic))).comp
        m.continuous_leviToParabolic)
      (leviLimitToLevi A l m).continuous fun z ↦ by
        rw [Function.comp_apply, MonoidHom.coe_ofClass, leviLimitToLevi_limitRestrict hP hU,
          limitToLevi_leviToParabolic]
  ⟨h.surjective, h.continuous, MonoidHom.isOpenMap_of_isQuotientMap h⟩

end Limits

/-- If `A` is T1 and `U(μ)(A)` is locally compact, then `(U(μ) ∩ Z(λ))(A)` is locally compact. -/
instance locallyCompactSpace_unipotent_subgroupOf_levi {R H A : Type*} [CommSemiring R]
    [Semiring H] [HopfAlgebra R H] [CommSemiring A] [Algebra R A] [TopologicalSpace A] [T1Space A]
    {l m : H →ₐc[R] LaurentPolynomial R} [LocallyCompactSpace (unipotent A m)] :
    LocallyCompactSpace ((unipotent A m).subgroupOf (levi A l)) :=
  Subgroup.locallyCompactSpace_subgroupOf_of_isClosed <| by
    -- `Z(λ)` is the intersection of the closed subgroups `P(λ)` and `P(-λ)`.
    rw [← parabolic_inf_oppositeCocharacter, Subgroup.coe_inf]
    exact l.isClosed_parabolic.inter l.oppositeCocharacter.isClosed_parabolic

end TauCeti.Cocharacter
