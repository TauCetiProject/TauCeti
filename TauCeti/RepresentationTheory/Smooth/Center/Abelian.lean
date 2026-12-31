/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Center.Basic
public import TauCeti.RepresentationTheory.Smooth.CompletedGroupAlgebra
import TauCeti.RepresentationTheory.Smooth.Center.Level

/-!
# The smooth centre of an abelian group

Let `G` be an abelian topological group and `A` a commutative ring. For an open subgroup `U`, the
permutation representation `A[G ⧸ U]` is the group algebra of the quotient group, and an element
`z` of the smooth centre `Z(G, A)` (`TauCeti.SmoothCenter`) acts on it as the multiplication by the
value `z_{A[G ⧸ U]}([U])` at the unit coset. These values are compatible along the quotient maps.
The main result is that they identify the smooth centre with the inverse limit of the group algebras
(`TauCeti.SmoothCenter.equivCompletedGroupAlgebra`),

`Z(G, A) ≃ lim_U A[G ⧸ U]`,

where the limit over the open subgroups `U` is `TauCeti.completedGroupAlgebra A G`. In the other
direction an element `x` of the limit acts on every smooth representation by the action
`Representation.completedSMul` of the completed group algebra: on a vector fixed by `U`, through the
component of `x` at `U`.

For a general group the smooth centre is the limit of the centres of the Hecke algebras
`End_G(A[G ⧸ K])` when `K` runs through a cofinal family of compact open subgroups of invertible
pro-order (`TauCeti.SmoothCenter.levelCenterEquiv`). For an abelian group there is no condition on
the orders. The limit can be computed on any cofinal family of open subgroups
(`TauCeti.SmoothCenter.existsUnique_forall_app_single_one_eq`), for instance on the compact open
subgroups when `G` is locally profinite.

## Main definitions

* `TauCeti.SmoothCenter.equivCompletedGroupAlgebra`: for `G` abelian, the isomorphism of
  `A`-algebras `Z(G, A) ≃ lim_U A[G ⧸ U]`.

## Main results

* `TauCeti.SmoothCenter.proj_equivCompletedGroupAlgebra`: the component at `U` is the value of `z`
  at the unit coset of `A[G ⧸ U]`.
* `TauCeti.SmoothCenter.app_ofMulAction_quotient_apply`: `z` acts on `A[G ⧸ U]` as the
  multiplication by its component.
* `TauCeti.SmoothCenter.equivCompletedGroupAlgebra_symm_app_apply`: the action of an element of the
  limit on a smooth representation.
* `TauCeti.SmoothCenter.proj_equivCompletedGroupAlgebra_ofCenter`,
  `TauCeti.SmoothCenter.equivCompletedGroupAlgebra_ofCenter_single`: the images of the elements of
  the group algebra and of the group elements.
* `TauCeti.SmoothCenter.existsUnique_forall_app_single_one_eq`: the limit over a cofinal family.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Definition I.9.2(i), p. 34, and §IX.6.4, p. 333.
-/

public section
noncomputable section

open CategoryTheory Representation

universe u v

namespace TauCeti.SmoothCenter

variable {A : Type u} [CommRing A] {G : Type v} [CommGroup G] [TopologicalSpace G]

/-! ### The action of an element of the limit -/

section Action

variable (x : completedGroupAlgebra A G) (V : SmoothRep.{max u v} A G)

/-- The action `Representation.completedSMul` of `x` on a smooth representation of an abelian group
is an intertwining map. -/
private def completedSMulHom : IntertwiningMap V.obj.ρ V.obj.ρ where
  toFun := V.obj.ρ.completedSMul x
  map_add' := V.obj.ρ.completedSMul_add x
  map_smul' := V.obj.ρ.completedSMul_smul x
  -- Each group element is central, so its action is an intertwining map.
  isIntertwining' g := LinearMap.ext fun v ↦
    ((IntertwiningMap.centralMul V.obj.ρ g
      (Submonoid.mem_center_iff.2 fun h ↦ mul_comm h g)).map_completedSMul x v).symm

/-- An element of the limit, acting on every smooth representation, as an element of the smooth
centre. -/
private def ofCompletedGroupAlgebra : SmoothCenter.{max u v} A G :=
  .of
    { app V := ObjectProperty.homMk (Rep.ofHom (completedSMulHom x V))
      naturality V W f := by
        ext v
        exact (f.hom.hom.map_completedSMul x v).symm }

/-- The element of the smooth centre given by `x` acts on `v` as `x` does. -/
private theorem ofCompletedGroupAlgebra_app_hom_hom_apply (v : V.obj) :
    ((ofCompletedGroupAlgebra x).app V).hom.hom v = V.obj.ρ.completedSMul x v :=
  (rfl)

end Action

/-! ### The comparison -/

variable [SeparatelyContinuousMul G]

/-- The value of `z` at the unit coset of `A[G ⧸ U]`. It is multiplicative in `z` because the
quotient group is commutative. -/
private def evalSingleOne (U : OpenNormalSubgroup G) :
    SmoothCenter.{max u v} A G →ₐ[A] MonoidAlgebra A (G ⧸ U.toSubgroup) :=
  AlgHom.ofLinearMap
    (Submodule.subtype _ ∘ₗ ((ofMulAction A G (G ⧸ U.toSubgroup)).ofMulActionQuotientMapEquiv
      U.toSubgroup).toLinearMap ∘ₗ
        ((Subalgebra.val _).comp (levelCenter U.toOpenSubgroup)).toLinearMap)
    (by simp [MonoidAlgebra.one_def])
    fun z z' ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        coe_ofMulActionQuotientMapEquiv_apply, IntertwiningMap.mul_apply]
      rw [mul_comm]
      exact IntertwiningMap.apply_eq_mul_apply_single_mk_one _ _

/-- The defining value of `evalSingleOne`. -/
private theorem evalSingleOne_apply (U : OpenNormalSubgroup G) (z : SmoothCenter.{max u v} A G) :
    evalSingleOne U z = (z.app (SmoothRep.of (ofMulAction A G (G ⧸ U.toSubgroup)))).hom.hom
      (MonoidAlgebra.single ((1 : G) : G ⧸ U.toSubgroup) 1) := by
  simp [evalSingleOne]

/-- `z` acts on a vector fixed by `U` through its value at the unit coset of `A[G ⧸ U]`. -/
private theorem app_apply_eq_cosetLift_evalSingleOne (z : SmoothCenter.{max u v} A G)
    (V : SmoothRep.{max u v} A G) {U : OpenNormalSubgroup G} {v : V.obj}
    (hU : U.toSubgroup ≤ V.obj.ρ.stabilizer v) :
    (z.app V).hom.hom v = V.obj.ρ.cosetLift _ v hU (evalSingleOne U z) := by
  rw [evalSingleOne_apply]
  exact app_apply_eq_cosetLift z V U.toOpenSubgroup hU

/-- The values at the unit cosets are compatible along the quotient maps. -/
private theorem mapDomain_evalSingleOne {U V : OpenNormalSubgroup G} (hUV : U ≤ V)
    (z : SmoothCenter.{max u v} A G) :
    MonoidAlgebra.mapDomain (QuotientGroup.mapOfLE hUV) (evalSingleOne U z) =
      evalSingleOne V z := by
  have hle : U.toSubgroup ≤ V.toSubgroup := hUV
  -- The action of `z` commutes with the projection `A[G ⧸ U] → A[G ⧸ V]`.
  have h := congr($(comp_levelCenter U.toOpenSubgroup z
    (SmoothRep.of (ofMulAction A G (G ⧸ V.toSubgroup))) (cosetProjection A hle))
      (MonoidAlgebra.single ((1 : G) : G ⧸ U.toSubgroup) 1))
  rw [evalSingleOne_apply, evalSingleOne_apply, ← cosetProjection_apply_eq_mapDomain hle]
  simpa only [IntertwiningMap.comp_apply, coe_levelCenter, cosetProjection_single] using h

variable (A G) in
/-- **The smooth centre of an abelian group is the inverse limit of the group algebras of its
discrete quotients.** For `G` abelian, the values of `z` at the unit cosets of the permutation
representations `A[G ⧸ U]`, `U` open, identify `Z(G, A)` with `lim_U A[G ⧸ U]`, as an algebra
over `A`. The orders of the quotients need not be invertible in `A`. -/
def equivCompletedGroupAlgebra :
    SmoothCenter.{max u v} A G ≃ₐ[A] completedGroupAlgebra A G where
  __ := completedGroupAlgebra.lift A G evalSingleOne fun _ _ hUV z ↦ mapDomain_evalSingleOne hUV z
  invFun := ofCompletedGroupAlgebra
  left_inv z := by
    ext V v
    obtain ⟨U, hv⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := V.obj.ρ) v
    have hU := mem_invariants_comp_subtype_iff.1 hv
    rw [ofCompletedGroupAlgebra_app_hom_hom_apply, completedSMul_eq_completedAsAlgebraHom _ _ hv,
      completedAsAlgebraHom_apply, coe_asAlgebraHom_quotientToInvariants_apply _ _ _ hU,
      app_apply_eq_cosetLift_evalSingleOne z V hU]
    exact congrArg _ (completedGroupAlgebra.proj_lift A G _ _ _ z)
  right_inv x := completedGroupAlgebra.ext fun U ↦ by
    have hU := le_stabilizer_ofMulAction_single_one A U.toSubgroup
    refine (completedGroupAlgebra.proj_lift A G _ _ U _).trans ?_
    rw [evalSingleOne_apply, ofCompletedGroupAlgebra_app_hom_hom_apply,
      completedSMul_eq_completedAsAlgebraHom _ _ (mem_invariants_comp_subtype_iff.2 hU),
      completedAsAlgebraHom_apply, coe_asAlgebraHom_quotientToInvariants_apply _ _ _ hU]
    -- The coset lift of the unit coset is the identity.
    simpa only [IntertwiningMap.id_apply] using
      congr($((IntertwiningMap.id (ofMulAction A G (G ⧸ U.toSubgroup))).eq_cosetLift.symm) _)

/-- The component at `U` of the image of `z` is the value of `z` at the unit coset of
`A[G ⧸ U]`. -/
@[simp]
theorem proj_equivCompletedGroupAlgebra (z : SmoothCenter.{max u v} A G)
    (U : OpenNormalSubgroup G) :
    completedGroupAlgebra.proj A G U (equivCompletedGroupAlgebra A G z) =
      (z.app (SmoothRep.of (ofMulAction A G (G ⧸ U.toSubgroup)))).hom.hom
        (MonoidAlgebra.single ((1 : G) : G ⧸ U.toSubgroup) 1) :=
  (completedGroupAlgebra.proj_lift A G _ _ U z).trans (evalSingleOne_apply U z)

/-- The element of the smooth centre given by an element `x` of the limit acts on every smooth
representation by the action `Representation.completedSMul` of the completed group algebra. On a
vector fixed by `U` this is the action of the component of `x` at `U`
(`Representation.completedSMul_eq_completedAsAlgebraHom`). -/
@[simp]
theorem equivCompletedGroupAlgebra_symm_app_apply (x : completedGroupAlgebra A G)
    (V : SmoothRep.{max u v} A G) (v : V.obj) :
    (((equivCompletedGroupAlgebra A G).symm x).app V).hom.hom v =
      V.obj.ρ.completedSMul x v :=
  ofCompletedGroupAlgebra_app_hom_hom_apply x V v

/-- An element `z` of the smooth centre of an abelian group acts on the group algebra `A[G ⧸ U]` as
the multiplication by its component at `U`. -/
theorem app_ofMulAction_quotient_apply (z : SmoothCenter.{max u v} A G)
    (U : OpenNormalSubgroup G) (y : MonoidAlgebra A (G ⧸ U.toSubgroup)) :
    (z.app (SmoothRep.of (ofMulAction A G (G ⧸ U.toSubgroup)))).hom.hom y =
      y * completedGroupAlgebra.proj A G U (equivCompletedGroupAlgebra A G z) := by
  rw [proj_equivCompletedGroupAlgebra]
  exact IntertwiningMap.apply_eq_mul_apply_single_mk_one _ y

/-- The component at `U` of the image of an element `c` of the group algebra `A[G]`, acting on all
smooth representations, is the image of `c` in `A[G ⧸ U]`. -/
theorem proj_equivCompletedGroupAlgebra_ofCenter (c : Subalgebra.center A (MonoidAlgebra A G))
    (U : OpenNormalSubgroup G) :
    completedGroupAlgebra.proj A G U (equivCompletedGroupAlgebra A G (ofCenter c)) =
      MonoidAlgebra.mapDomain (QuotientGroup.mk : G → G ⧸ U.toSubgroup) c.val := by
  rw [proj_equivCompletedGroupAlgebra, ofCenter_app_hom_hom_apply]
  exact MonoidAlgebra.coeff_injective
    ((MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single_one _ _).trans
      (MonoidAlgebra.coeff_mapDomain _ _).symm)

/-- The action of a group element `g` on all smooth representations corresponds to the group element
`g` of the limit. -/
@[simp]
theorem equivCompletedGroupAlgebra_ofCenter_single (g : G)
    (hg : MonoidAlgebra.single g 1 ∈ Subalgebra.center A (MonoidAlgebra A G)) :
    equivCompletedGroupAlgebra A G (ofCenter ⟨MonoidAlgebra.single g 1, hg⟩) =
      completedGroupAlgebra.of A G g :=
  completedGroupAlgebra.ext fun U ↦ by
    rw [proj_equivCompletedGroupAlgebra_ofCenter, completedGroupAlgebra.proj_of,
      MonoidAlgebra.mapDomain_single]

/-- **The limit over a cofinal family of levels.** Let `𝒦` be a family of open subgroups of an
abelian group `G` such that every open subgroup contains a member of `𝒦`. For every family of
elements of the group algebras `A[G ⧸ K]`, `K ∈ 𝒦`, that is compatible along the quotient maps,
exactly one element of the smooth centre has these values at the unit cosets. -/
theorem existsUnique_forall_app_single_one_eq {𝒦 : Set (OpenNormalSubgroup G)}
    (hcof : ∀ U : OpenNormalSubgroup G, ∃ K ∈ 𝒦, K ≤ U)
    (x : ∀ K : 𝒦, MonoidAlgebra A (G ⧸ K.val.toSubgroup))
    (hx : ∀ ⦃K L : 𝒦⦄ (hKL : K.val ≤ L.val),
      MonoidAlgebra.mapDomain (QuotientGroup.mapOfLE hKL) (x K) = x L) :
    ∃! z : SmoothCenter.{max u v} A G, ∀ K : 𝒦,
      (z.app (SmoothRep.of (ofMulAction A G (G ⧸ K.val.toSubgroup)))).hom.hom
        (MonoidAlgebra.single ((1 : G) : G ⧸ K.val.toSubgroup) 1) = x K := by
  simpa only [proj_equivCompletedGroupAlgebra] using
    (equivCompletedGroupAlgebra A G).bijective.existsUnique_iff.1
      (completedGroupAlgebra.existsUnique_forall_proj_eq hcof x hx)

end TauCeti.SmoothCenter
