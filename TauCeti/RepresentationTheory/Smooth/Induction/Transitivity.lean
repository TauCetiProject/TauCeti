/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import TauCeti.RepresentationTheory.Smooth.Induction
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Transitivity of smooth induction

Let `K ≤ H` be subgroups of a topological group `G`. Smooth induction `Ind_K^H` takes smooth
representations of `K` seen as a subgroup `K.subgroupOf H` of `H`, and `Ind_K^G` takes smooth
representations of `K` seen as a subgroup of `G`. The two copies of `K` are identified by a
continuous isomorphism `Subgroup.subgroupOfContinuousMulEquivOfLe`.

Restriction from `G` to `K` is the same as restriction from `G` to `H` followed by restriction
from `H` to `K.subgroupOf H`, up to this identification. By Frobenius reciprocity
(`TauCeti.SmoothRep.resIndAdjunction`) the right adjoints are isomorphic as well. This gives the
**transitivity of induction** `Ind_H^G ∘ Ind_K^H ≅ Ind_K^G`. Neither closedness of the subgroups
nor any condition on the coefficient ring beyond commutativity is needed.

## Main results

* `TauCeti.SmoothRep.indCompIndIso`: the natural isomorphism
  `Ind_K^G ≅ Ind_K^H ⋙ Ind_H^G`, with `Ind_K^G` precomposed with the restriction along the
  identification of `K` with `K.subgroupOf H`.
* `TauCeti.SmoothRep.indCompIndIso_hom_app_apply_one`: the isomorphism keeps the value at `1`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.4.
-/

public section

open CategoryTheory

namespace TauCeti.SmoothRep

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}

variable (A : Type u) [CommRing A]

/-- Restriction from `G` to `K.subgroupOf H` through `H` is restriction from `G` to `K` followed by
restriction along the identification of `K.subgroupOf H` with `K`. -/
private noncomputable def resCompResIso (h : K ≤ H) :
    resFunctor.{max v w} A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ⋙
        resFunctor.{max v w} A
          (⟨(K.subgroupOf H).subtype, continuous_subtypeVal⟩ : K.subgroupOf H →ₜ* H) ≅
      resFunctor.{max v w} A (⟨K.subtype, continuous_subtypeVal⟩ : K →ₜ* G) ⋙
        (resEquiv.{max v w} A (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm).inverse :=
  NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun k ↦ by
      -- Both sides act on the same module by the element of `G` underlying `k`.
      ext v
      rfl)
    fun _ ↦ rfl

/-- Induction from `K` to `G` is right adjoint to restriction from `G` to `K.subgroupOf H`. -/
private noncomputable def resIndAdjunctionOfLe (h : K ≤ H) :
    resFunctor.{max v w} A (⟨K.subtype, continuous_subtypeVal⟩ : K →ₜ* G) ⋙
        (resEquiv.{max v w} A (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm).inverse ⊣
      resFunctor.{max v w} A
          (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom ⋙
        indFunctor.{u, v, w} A K :=
  (resIndAdjunction A K).comp (resEquiv.{max v w} A
    (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm).symm.toAdjunction

/-- Induction in two steps is right adjoint to restriction from `G` to `K.subgroupOf H`. -/
private noncomputable def resIndCompAdjunction (h : K ≤ H) :
    resFunctor.{max v w} A (⟨K.subtype, continuous_subtypeVal⟩ : K →ₜ* G) ⋙
        (resEquiv.{max v w} A (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm).inverse ⊣
      indFunctor.{u, v, w} A (K.subgroupOf H) ⋙ indFunctor.{u, v, w} A H :=
  Adjunction.ofNatIsoLeft ((resIndAdjunction A H).comp (resIndAdjunction A (K.subgroupOf H)))
    (resCompResIso A h)

/-- The counit of `resIndAdjunctionOfLe` is evaluation at `1`. -/
private theorem resIndAdjunctionOfLe_counit_apply (h : K ≤ H)
    (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (f : ((indFunctor.{u, v, w} A K).obj ((resFunctor.{max v w} A
      (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom).obj W)).obj) :
    ((resIndAdjunctionOfLe A h).counit.app W).hom.hom f = f.val.val 1 := by
  have hc : (resIndAdjunctionOfLe A h).counit.app W = _ :=
    Adjunction.comp_counit_app (resIndAdjunction A K) _ W
  exact (congrArg (fun φ ↦ φ.hom.hom f) hc).trans
    ((congrArg (fun φ ↦ φ.hom f) (resIndAdjunction_counit_app_hom _)).trans
      (indEvalOne_hom_apply _ f))

/-- The counit of `resIndCompAdjunction` is evaluation at `1` twice. -/
private theorem resIndCompAdjunction_counit_apply (h : K ≤ H)
    (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (f : ((indFunctor.{u, v, w} A H).obj ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W)).obj) :
    ((resIndCompAdjunction A h).counit.app W).hom.hom f = (f.val.val 1).val.val 1 := by
  -- The inner counit evaluates `f` at `1`, and the outer counit evaluates the result at `1`.
  have h₁ := (congrArg (fun φ ↦ φ.hom f) (resIndAdjunction_counit_app_hom
    ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W))).trans (indEvalOne_hom_apply _ f)
  have h₂ := (congrArg (fun φ ↦ φ.hom (f.val.val 1)) (resIndAdjunction_counit_app_hom W)).trans
    (indEvalOne_hom_apply W (f.val.val 1))
  exact (congrArg ((resIndAdjunction A (K.subgroupOf H)).counit.app W).hom.hom h₁).trans h₂

/-- **Transitivity of smooth induction.** For subgroups `K ≤ H` of a topological group `G`, smooth
induction from `K` to `G` is naturally isomorphic to smooth induction from `K` to `H` followed by
smooth induction from `H` to `G`. Here `K` is a subgroup of `H` as `K.subgroupOf H`, and smooth
induction from `K` to `G` is precomposed with restriction along the identification
`K ≃ₜ* K.subgroupOf H`. -/
noncomputable def indCompIndIso (h : K ≤ H) :
    resFunctor.{max v w} A
        (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom ⋙
      indFunctor.{u, v, w} A K ≅
    indFunctor.{u, v, w} A (K.subgroupOf H) ⋙ indFunctor.{u, v, w} A H :=
  -- Both functors are right adjoint to restriction from `G` to `K.subgroupOf H`.
  Adjunction.rightAdjointUniq (resIndAdjunctionOfLe A h) (resIndCompAdjunction A h)

/-- **The isomorphism of `indCompIndIso` keeps the value at `1`.** A vector `f` of `Ind_K^G W` is
sent to a function on `G` whose value at `1` is a function on `H` with value `f 1` at `1`. By
Frobenius reciprocity this property determines the isomorphism. -/
theorem indCompIndIso_hom_app_apply_one (h : K ≤ H) (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (f : ((indFunctor.{u, v, w} A K).obj ((resFunctor.{max v w} A
      (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom).obj W)).obj) :
    ((((indCompIndIso A h).hom.app W).hom.hom f).val.val 1).val.val 1 = f.val.val 1 := by
  -- Both counits are evaluation at `1`, and the isomorphism is compatible with the counits.
  have key := congrArg (fun φ ↦ φ.hom.hom f) (Adjunction.rightAdjointUniq_hom_app_counit
    (resIndAdjunctionOfLe A h) (resIndCompAdjunction A h) W)
  exact (resIndCompAdjunction_counit_apply A h W _).symm.trans
    (key.trans (resIndAdjunctionOfLe_counit_apply A h W f))

end TauCeti.SmoothRep
