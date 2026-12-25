/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Invariants.Ext

/-!
# Restriction and corestriction for `Ext` groups out of `A[G ⧸ U]`

Let `U' ≤ U` be open subgroups of a nonarchimedean topological group `G`. The projection
`A[G ⧸ U'] ⟶ A[G ⧸ U]`, `g U' ↦ g U`, and, for finite index, the transfer `A[G ⧸ U] ⟶ A[G ⧸ U']`,
`g U ↦ ∑_{u ∈ U ⧸ U'} g u U'`, act on the groups `Extⁿ(A[G ⧸ U], V)` and `Extⁿ(A[G ⧸ U'], V)` in the
opposite directions. In degree zero they are the inclusion `V^U ⊆ V^{U'}` and the trace
`V^{U'} ⟶ V^U`. This file computes them in every degree, in terms of the isomorphism
`Extⁿ(A[G ⧸ U], V) ≅ Hⁿ(Q, V^{ker φ})` of `TauCeti.SmoothRep.extCosetEquiv`, where `φ : U → Q` is a
discrete quotient with compact kernel of invertible pro-order.

* Let `φ' : U' → Q'` be another such quotient and `f : Q' →* Q` a homomorphism with `f ∘ φ' = φ` on
  `U'`. Then `ker φ' ≤ ker φ`, and the projection acts as the change-of-group map
  `Hⁿ(Q, V^{ker φ}) ⟶ Hⁿ(Q', V^{ker φ'})` attached to `f` and the inclusion
  `V^{ker φ} ⊆ V^{ker φ'}`. It is a restriction map if `f` is injective, and an inflation map if
  `f` is surjective.
* Let `U' = φ⁻¹(S)` be the preimage of a subgroup `S` of finite index in `Q`, and `φ'` the
  restriction of `φ`. Then `V^{ker φ'} = V^{ker φ}`, and the transfer acts as the corestriction
  `Hⁿ(S, V^{ker φ}) ⟶ Hⁿ(Q, V^{ker φ})`.

## Main definitions

* `TauCeti.SmoothRep.levelInvariantsInclusion`: the inclusion `V^{ker φ} ⊆ V^{ker φ'}`, natural in
  `V` and compatible with `f`.
* `TauCeti.SmoothRep.levelInvariantsIso`: the equality `V^{ker φ'} = V^{ker φ}` for the preimage of
  a subgroup of `Q`, as a natural isomorphism.

## Main results

* `TauCeti.SmoothRep.extCosetEquiv_cosetProjection_comp`: the projection is the change-of-group map.
* `TauCeti.SmoothRep.extCosetEquiv_cosetTransfer_comp`: the transfer is corestriction.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §8 and §9.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Representation

universe w u

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type u} [Group G] [TopologicalSpace G]
  {U U' : OpenSubgroup G} {Q : Type u} [Group Q] [TopologicalSpace Q]
  {φ : (U : Subgroup G) →ₜ* Q} (hφ : IsOpenQuotientMap φ)

section Projection

variable {Q' : Type u} [Group Q'] [TopologicalSpace Q']
  {φ' : (U' : Subgroup G) →ₜ* Q'} (hφ' : IsOpenQuotientMap φ')
  (hU : (U' : Subgroup G) ≤ U) (f : Q' →* Q) (hf : ∀ x, f (φ' x) = φ (Subgroup.inclusion hU x))

/-- The inclusion `V^{ker φ} ⊆ V^{ker φ'}`, for `U' ≤ U` and quotients `φ : U → Q` and
`φ' : U' → Q'` with a homomorphism `f : Q' →* Q` such that `f ∘ φ' = φ` on `U'`. It is a natural
map of representations of `Q'`. -/
noncomputable def levelInvariantsInclusion :
    levelInvariantsFunctor A φ hφ ⋙ Rep.resFunctor f ⟶ levelInvariantsFunctor A φ' hφ' where
  app V := levelInvariantsLift A φ' hφ' (M := Rep.res f ((levelInvariantsFunctor A φ hφ).obj V))
    (invariants ((V.obj.ρ.comp (U : Subgroup G).subtype).comp
      (φ : (U : Subgroup G) →* Q).ker.subtype)).subtype fun x v ↦
        (congrArg (fun q ↦ Subtype.val (((levelInvariantsFunctor A φ hφ).obj V).ρ q v))
          (hf x)).trans (coe_levelInvariantsFunctor_obj_ρ_apply A φ hφ V _ v)
  naturality _ _ _ := rfl

/-- The inclusion `levelInvariantsInclusion` does not change the vector of `V`. It is not a `simp`
lemma, since `simp` rewrites the functor objects in the type of its left-hand side. -/
theorem coe_levelInvariantsInclusion_app_hom_apply (V : SmoothRep.{u} A G)
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    Subtype.val (((levelInvariantsInclusion hφ hφ' hU f hf).app V).hom v) = Subtype.val v :=
  (rfl)

variable [NonarchimedeanGroup G] [DiscreteTopology Q] [DiscreteTopology Q']
  [CompactSpace (φ : (U : Subgroup G) →* Q).ker] [CompactSpace (φ' : (U' : Subgroup G) →* Q').ker]
  [HasExt.{w} (SmoothRep.{u} A G)]

/-- **The projection `A[G ⧸ U'] ⟶ A[G ⧸ U]` acts on `Ext` groups as a change-of-group map.** Under
the isomorphisms `extCosetEquiv`, precomposition with the projection is the map
`Hⁿ(Q, V^{ker φ}) ⟶ Hⁿ(Q', V^{ker φ'})` attached to `f : Q' →* Q` and the inclusion of
`V^{ker φ}` in `V^{ker φ'}`. -/
theorem extCosetEquiv_cosetProjection_comp
    (hN : HasUnitProOrder A (φ : (U : Subgroup G) →* Q).ker)
    (hN' : HasUnitProOrder A (φ' : (U' : Subgroup G) →* Q').ker) {V : SmoothRep.{u} A G} {n : ℕ}
    (e : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    extCosetEquiv hφ' hN' V n
        ((Ext.mk₀ (ObjectProperty.homMk (Rep.ofHom (cosetProjection A hU)))).comp e (zero_add n)) =
      groupCohomology.map f ((levelInvariantsInclusion hφ hφ' hU f hf).app V) n
        (extCosetEquiv hφ hN V n e) := by
  have := preservesFiniteColimits_levelInvariantsFunctor hφ hN
  have := preservesFiniteColimits_levelInvariantsFunctor hφ' hN'
  rw [extCosetEquiv_apply, extCosetEquiv_apply, Functor.extToGroupCohomology_mk₀_comp,
    Functor.map_extToGroupCohomology]
  refine congrArg (fun η ↦ Functor.extToGroupCohomology _ η V n e)
    (trivial_hom_levelInvariantsFunctor_ext ?_)
  exact (coe_cosetInvariant_comp_map_hom_one A φ' hφ' _).trans
    ((cosetProjection_single hU 1 1).trans (coe_cosetInvariant_hom_one A φ hφ).symm)

end Projection

section Transfer

variable {S : Subgroup Q} {φ' : (U' : Subgroup G) →ₜ* S} (hφ' : IsOpenQuotientMap φ')
  (hU : (U' : Subgroup G) ≤ U) (hS : ∀ x, (φ' x : Q) = φ (Subgroup.inclusion hU x))
  (hU' : ∀ x : (U : Subgroup G), φ x ∈ S → (x : G) ∈ U')

/-- If `U'` is the preimage under `φ : U → Q` of a subgroup `S` of `Q`, and `φ' : U' → S` is the
restriction of `φ`, then `V^{ker φ'} = V^{ker φ}` as representations of `S`, naturally in `V`. -/
noncomputable def levelInvariantsIso :
    levelInvariantsFunctor A φ' hφ' ≅ levelInvariantsFunctor A φ hφ ⋙ Rep.resFunctor S.subtype where
  hom :=
    { app V :=
        let f : (levelInvariantsFunctor A φ' hφ').obj V →ₗ[A]
            (levelInvariantsFunctor A φ hφ).obj V :=
          -- A vector fixed by `ker φ'` is fixed by `ker φ`, which is contained in `U'`.
          (invariants ((V.obj.ρ.comp (U' : Subgroup G).subtype).comp
            (φ' : (U' : Subgroup G) →* S).ker.subtype)).subtype.codRestrict
              (invariants ((V.obj.ρ.comp (U : Subgroup G).subtype).comp
                (φ : (U : Subgroup G) →* Q).ker.subtype)) fun v x ↦ by
          have hx : φ (x : (U : Subgroup G)) = 1 := x.property
          exact v.property ⟨⟨x, hU' x (hx ▸ S.one_mem)⟩, Subtype.ext ((hS _).trans hx)⟩
        Rep.ofHom ⟨f, fun q ↦ by
          obtain ⟨x, rfl⟩ := hφ'.surjective q
          refine LinearMap.ext fun v ↦ levelInvariantsFunctor_obj_ext (V := V) ?_
          exact (coe_levelInvariantsFunctor_obj_ρ_apply A φ' hφ' V x v).trans
            ((congrArg (fun q ↦ Subtype.val (((levelInvariantsFunctor A φ hφ).obj V).ρ q (f v)))
              (hS x)).trans (coe_levelInvariantsFunctor_obj_ρ_apply A φ hφ V _ (f v))).symm⟩
      naturality _ _ _ := rfl }
  inv := levelInvariantsInclusion hφ hφ' hU S.subtype hS
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The isomorphism `levelInvariantsIso` does not change the vector of `V`. It is not a `simp`
lemma, since `simp` rewrites the functor objects in the type of its left-hand side. -/
theorem coe_levelInvariantsIso_hom_app_hom_apply (V : SmoothRep.{u} A G)
    (v : (levelInvariantsFunctor A φ' hφ').obj V) :
    Subtype.val (((levelInvariantsIso hφ hφ' hU hS hU').hom.app V).hom v) = Subtype.val v :=
  (rfl)

/-- The inverse of `levelInvariantsIso` is the inclusion `levelInvariantsInclusion`. -/
@[simp]
theorem levelInvariantsIso_inv :
    (levelInvariantsIso (A := A) hφ hφ' hU hS hU').inv =
      levelInvariantsInclusion hφ hφ' hU S.subtype hS :=
  (rfl)

include hS hU' in
/-- `φ` induces a bijection `U ⧸ U' ≃ Q ⧸ S`, so lifts of representatives of `Q ⧸ S` to `U`
represent `U ⧸ U'`. -/
private theorem bijective_mk_of_lift {u : Q ⧸ S → (U : Subgroup G)} (hu : ∀ q, φ (u q) = q.out) :
    Function.Bijective fun q ↦ (u q : (U : Subgroup G) ⧸ (U' : Subgroup G).subgroupOf U) := by
  refine ⟨fun q q' h ↦ ?_, fun x ↦ ?_⟩
  · have h' : ((u q)⁻¹ * u q' : (U : Subgroup G)) ∈ (U' : Subgroup G).subgroupOf U :=
      QuotientGroup.eq.1 h
    have hmem : φ ((u q)⁻¹ * u q') ∈ S := hS ⟨_, h'⟩ ▸ (φ' ⟨_, h'⟩).property
    rw [map_mul, map_inv, hu, hu] at hmem
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 hmem
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨(φ x : Q ⧸ S), QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (hU' _ ?_))⟩
    rw [map_mul, map_inv, hu]
    exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)

/-- The relative norm of a vector of `V^{ker φ}` for `S ≤ Q` is the sum of its translates by lifts
of representatives of `Q ⧸ S`. -/
private theorem coe_relNorm_levelInvariants [Fintype (Q ⧸ S)] {V : SmoothRep.{u} A G}
    {u : Q ⧸ S → (U : Subgroup G)} (hu : ∀ q, φ (u q) = q.out)
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    (Subtype.val (relNorm ((levelInvariantsFunctor A φ hφ).obj V).ρ S v) : V.obj) =
      ∑ q : Q ⧸ S, V.obj.ρ (u q : G) (Subtype.val v) := by
  rw [relNorm_apply]
  refine (map_sum (invariants ((V.obj.ρ.comp (U : Subgroup G).subtype).comp
    (φ : (U : Subgroup G) →* Q).ker.subtype)).subtype _ _).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [← hu]
  exact coe_levelInvariantsFunctor_obj_ρ_apply A φ hφ V (u q) v

include hS hU' in
/-- The transfer of the coset `U` is the sum of the translates of the coset `U'` by lifts of
representatives of `Q ⧸ S`. -/
private theorem cosetTransfer_single_one_eq_sum [Fintype (Q ⧸ S)]
    [Fintype ((U : Subgroup G) ⧸ (U' : Subgroup G).subgroupOf U)]
    {u : Q ⧸ S → (U : Subgroup G)} (hu : ∀ q, φ (u q) = q.out) :
    cosetTransfer A (U' : Subgroup G) (U := (U : Subgroup G))
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) (1 : A)) =
      ∑ q : Q ⧸ S, ofMulAction A G (G ⧸ (U' : Subgroup G)) (u q)
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U' : Subgroup G)) (1 : A)) := by
  have hc (x : (U' : Subgroup G).subgroupOf U) :
      ofMulAction A G (G ⧸ (U' : Subgroup G)) (x : (U : Subgroup G))
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U' : Subgroup G)) (1 : A)) =
          MonoidAlgebra.single ((1 : G) : G ⧸ (U' : Subgroup G)) (1 : A) :=
    mem_stabilizer.1 (le_stabilizer_ofMulAction_single_one A (U' : Subgroup G)
      (Subgroup.mem_subgroupOf.1 x.property))
  have h := relNorm_apply_eq_sum_of_bijective (H := (U' : Subgroup G).subgroupOf U)
    (ρ := (ofMulAction A G (G ⧸ (U' : Subgroup G))).comp (U : Subgroup G).subtype) u
    (bijective_mk_of_lift hU hS hU' hu)
    (x := MonoidAlgebra.single ((1 : G) : G ⧸ (U' : Subgroup G)) (1 : A)) hc
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply] at h
  rw [← h]
  simp [relNorm_apply, ofMulAction_single, Subgroup.smul_def]

/-- The transfer of the coset `U` is the relative norm of the coset `U'`. -/
private theorem cosetInvariant_comp_map_cosetTransfer_hom_one [SeparatelyContinuousMul G]
    [Fintype (Q ⧸ S)] [Fintype ((U : Subgroup G) ⧸ (U' : Subgroup G).subgroupOf U)] :
    (cosetInvariant A φ hφ ≫ (levelInvariantsFunctor A φ hφ).map (ObjectProperty.homMk
        (Rep.ofHom (cosetTransfer A (U' : Subgroup G) (U := (U : Subgroup G)))))).hom 1 =
      relNorm ((levelInvariantsFunctor A φ hφ).obj
          (of (ofMulAction A G (G ⧸ (U' : Subgroup G))))).ρ S
        (((Rep.resFunctor (MonoidHom.id S)).map (cosetInvariant A φ' hφ') ≫
          (levelInvariantsIso hφ hφ' hU hS hU').hom.app _).hom 1) := by
  choose u hu using fun q : Q ⧸ S ↦ hφ.surjective q.out
  have hv : (Subtype.val (((Rep.resFunctor (MonoidHom.id S)).map (cosetInvariant A φ' hφ') ≫
      (levelInvariantsIso hφ hφ' hU hS hU').hom.app _).hom 1) : MonoidAlgebra A _) =
      MonoidAlgebra.single ((1 : G) : G ⧸ (U' : Subgroup G)) (1 : A) :=
    coe_cosetInvariant_hom_one A φ' hφ'
  refine levelInvariantsFunctor_obj_ext ((coe_cosetInvariant_comp_map_hom_one A φ hφ _).trans
    ((cosetTransfer_single_one_eq_sum hU hS hU' hu).trans (Eq.symm ?_)))
  refine (coe_relNorm_levelInvariants hφ hu _).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
  exact congrArg (ofMulAction A G (G ⧸ (U' : Subgroup G)) (u q)) hv

variable [NonarchimedeanGroup G] [DiscreteTopology Q]
  [CompactSpace (φ : (U : Subgroup G) →* Q).ker] [CompactSpace (φ' : (U' : Subgroup G) →* S).ker]
  [HasExt.{w} (SmoothRep.{u} A G)]

/-- **The transfer `A[G ⧸ U] ⟶ A[G ⧸ U']` acts on `Ext` groups as corestriction.** Let `U'` be the
preimage under `φ : U → Q` of a subgroup `S` of finite index in `Q`. Under the isomorphisms
`extCosetEquiv`, precomposition with the transfer is the corestriction
`Hⁿ(S, V^{ker φ}) ⟶ Hⁿ(Q, V^{ker φ})`. -/
theorem extCosetEquiv_cosetTransfer_comp [S.FiniteIndex]
    [Fintype ((U : Subgroup G) ⧸ (U' : Subgroup G).subgroupOf U)]
    (hN : HasUnitProOrder A (φ : (U : Subgroup G) →* Q).ker)
    (hN' : HasUnitProOrder A (φ' : (U' : Subgroup G) →* S).ker) {V : SmoothRep.{u} A G} {n : ℕ}
    (e : Ext.{w} (of (ofMulAction A G (G ⧸ (U' : Subgroup G)))) V n) :
    extCosetEquiv hφ hN V n
        ((Ext.mk₀ (ObjectProperty.homMk (Rep.ofHom
          (cosetTransfer A (U' : Subgroup G) (U := (U : Subgroup G)))))).comp e (zero_add n)) =
      groupCohomology.corestriction S ((levelInvariantsFunctor A φ hφ).obj V) n
        (_root_.groupCohomology.map (MonoidHom.id S)
          ((levelInvariantsIso hφ hφ' hU hS hU').hom.app V) n (extCosetEquiv hφ' hN' V n e)) := by
  have := preservesFiniteColimits_levelInvariantsFunctor hφ hN
  have := preservesFiniteColimits_levelInvariantsFunctor hφ' hN'
  have := Fintype.ofFinite (Q ⧸ S)
  rw [extCosetEquiv_apply, extCosetEquiv_apply, Functor.extToGroupCohomology_mk₀_comp]
  refine Eq.symm ((congrArg (groupCohomology.corestriction S _ n)
    ((levelInvariantsFunctor A φ' hφ').map_extToGroupCohomology (MonoidHom.id S)
      (T' := levelInvariantsFunctor A φ hφ ⋙ Rep.resFunctor S.subtype)
      (levelInvariantsIso hφ hφ' hU hS hU').hom (cosetInvariant A φ' hφ') e)).trans ?_)
  exact Functor.corestriction_extToGroupCohomology _ S _ _
    (cosetInvariant_comp_map_cosetTransfer_hom_one hφ hφ' hU hS hU') e

end Transfer

end TauCeti.SmoothRep
