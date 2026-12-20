/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Res
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Transitivity of smooth induction

Let `K ≤ H` be subgroups of a group `G` with a topology for which multiplication is separately
continuous. Smooth induction `Ind_K^H` takes smooth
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
  `Ind_K^H ⋙ Ind_H^G ≅ Ind_K^G`, with `Ind_K^G` precomposed with the restriction along the
  identification of `K` with `K.subgroupOf H`.
* `TauCeti.SmoothRep.indCompIndIso_hom_app_hom_hom_apply_val_val`: it sends `F` to `g ↦ F(g)(1)`.
* `TauCeti.SmoothRep.indCompIndIso_inv_app_hom_hom_apply_val_val_val_val`: its inverse sends `f` to
  `g ↦ (h ↦ f(h g))`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.4.
-/

public section

open CategoryTheory

namespace TauCeti.SmoothRep

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {H K : Subgroup G}

variable (A : Type u) [CommRing A]

/-- Restriction from `G` to `K`, followed by restriction along the identification of
`K.subgroupOf H` with `K`, is restriction from `G` to `K.subgroupOf H` through `H`. -/
private noncomputable def resCompResIso (h : K ≤ H) :
    resFunctor.{max v w} A (⟨K.subtype, continuous_subtypeVal⟩ : K →ₜ* G) ⋙
        (resEquiv.{max v w} A (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm).inverse ≅
      resFunctor.{max v w} A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ⋙
        resFunctor.{max v w} A
          (⟨(K.subgroupOf H).subtype, continuous_subtypeVal⟩ : K.subgroupOf H →ₜ* H) :=
  -- The two composite homomorphisms `K.subgroupOf H → G` are equal by definition.
  resFunctorCompIso A _ _ ≪≫ (resFunctorCompIso A _ _).symm

omit [SeparatelyContinuousMul G] in
/-- The isomorphism `resCompResIso` is the identity on the underlying module. -/
private theorem resCompResIso_hom_app_hom_hom_apply (h : K ≤ H) (V : SmoothRep.{max v w} A G)
    (v : V.obj.V) : ((resCompResIso A h).hom.app V).hom.hom v = v := by
  -- The isomorphism is the composite of two components of `resFunctorCompIso`. Each of them is the
  -- identity on the underlying module.
  have h₀ : (resCompResIso A h).hom.app V = _ :=
    (NatTrans.congr_app (Iso.trans_hom (resFunctorCompIso A _ _)
      (resFunctorCompIso A _ _).symm) V).trans (NatTrans.comp_app _ _ V)
  have h₁ := resFunctorCompIso_hom_app_hom_hom_apply A
    (⟨K.subtype, continuous_subtypeVal⟩ : K →ₜ* G)
    (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.symm.toContinuousMonoidHom V v
  have h₂ := resFunctorCompIso_inv_app_hom_hom_apply A
    (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)
    (⟨(K.subgroupOf H).subtype, continuous_subtypeVal⟩ : K.subgroupOf H →ₜ* H) V v
  exact (congrArg (fun φ ↦ φ.hom.hom v) h₀).trans
    ((congrArg ((resFunctorCompIso A _ _).inv.app V).hom.hom h₁).trans h₂)

/-- Induction from `K` to `G` is right adjoint to restriction from `G` to `K.subgroupOf H`. -/
private noncomputable def resIndAdjunctionOfLe (h : K ≤ H) :
    resFunctor.{max v w} A (⟨K.subtype, continuous_subtypeVal⟩ : K →ₜ* G) ⋙
        (resEquiv.{max v w} A (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm).inverse ⊣
      resFunctor.{max v w} A
          (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom ⋙
        indFunctor.{u, v, w} A K :=
  (resIndAdjunction A K).comp (resEquiv.{max v w} A
    (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm).symm.toAdjunction

/-- Induction in two steps is right adjoint to restriction in two steps. -/
private noncomputable def resIndCompAdjunction :
    resFunctor.{max v w} A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ⋙
        resFunctor.{max v w} A
          (⟨(K.subgroupOf H).subtype, continuous_subtypeVal⟩ : K.subgroupOf H →ₜ* H) ⊣
      indFunctor.{u, v, w} A (K.subgroupOf H) ⋙ indFunctor.{u, v, w} A H :=
  (resIndAdjunction A H).comp (resIndAdjunction A (K.subgroupOf H))

/-- The counit of `resIndAdjunctionOfLe` is evaluation at `1`. -/
private theorem resIndAdjunctionOfLe_counit_apply (h : K ≤ H)
    (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (f : ((indFunctor.{u, v, w} A K).obj ((resFunctor.{max v w} A
      (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom).obj W)).obj) :
    ((resIndAdjunctionOfLe A h).counit.app W).hom.hom f = f.val.val 1 := by
  -- The types of the two sides of each step agree only after the restriction functors are unfolded,
  -- so `rw` and `calc` do not apply. The steps are joined with `Eq.trans`.
  have hc : (resIndAdjunctionOfLe A h).counit.app W = _ :=
    Adjunction.comp_counit_app (resIndAdjunction A K) _ W
  -- The second factor of the counit, the inverse of the unit of `resEquiv`, is the identity on the
  -- underlying module.
  have h₁ : ((resIndAdjunctionOfLe A h).counit.app W).hom.hom f =
      ((resIndAdjunction A K).counit.app _).hom.hom f :=
    (congrArg (fun φ ↦ φ.hom.hom f) hc).trans (resEquiv_unitIso_inv_app_hom_hom_apply _ W _)
  -- The first factor, the counit of `resIndAdjunction`, is evaluation at `1`.
  have h₂ : ((resIndAdjunction A K).counit.app _).hom.hom f = f.val.val 1 :=
    (congrArg (fun φ ↦ φ.hom f) (resIndAdjunction_counit_app_hom _)).trans
      (indEvalOne_hom_apply _ f)
  exact h₁.trans h₂

/-- The counit of `resIndCompAdjunction` is evaluation at `1` twice. -/
private theorem resIndCompAdjunction_counit_apply (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (f : ((indFunctor.{u, v, w} A H).obj ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W)).obj) :
    ((resIndCompAdjunction A).counit.app W).hom.hom f = (f.val.val 1).val.val 1 := by
  -- As in `resIndAdjunctionOfLe_counit_apply`, the rewriting steps are joined with `Eq.trans`.
  let X := (indFunctor.{u, v, w} A (K.subgroupOf H)).obj W
  -- The counit of the composite is the inner counit followed by the outer one.
  have h₁ : ((resIndCompAdjunction A).counit.app W).hom.hom f =
      ((resIndAdjunction A (K.subgroupOf H)).counit.app W).hom.hom
        (((resIndAdjunction A H).counit.app X).hom.hom f) :=
    congrArg (fun φ ↦ φ.hom.hom f) (Adjunction.comp_counit_app
      (resIndAdjunction A H) (resIndAdjunction A (K.subgroupOf H)) W)
  -- The inner counit evaluates `f` at `1`.
  have h₂ : ((resIndAdjunction A H).counit.app X).hom.hom f = f.val.val 1 :=
    (congrArg (fun φ ↦ φ.hom f) (resIndAdjunction_counit_app_hom X)).trans
      (indEvalOne_hom_apply X f)
  -- The outer counit evaluates the result at `1`.
  have h₃ : ((resIndAdjunction A (K.subgroupOf H)).counit.app W).hom.hom (f.val.val 1) =
      (f.val.val 1).val.val 1 :=
    (congrArg (fun φ ↦ φ.hom (f.val.val 1)) (resIndAdjunction_counit_app_hom W)).trans
      (indEvalOne_hom_apply W (f.val.val 1))
  exact h₁.trans
    ((congrArg ((resIndAdjunction A (K.subgroupOf H)).counit.app W).hom.hom h₂).trans h₃)

/-- **Transitivity of smooth induction.** For subgroups `K ≤ H` of a group `G`
with separately continuous multiplication, smooth
induction from `K` to `H` followed by smooth induction from `H` to `G` is naturally isomorphic to
smooth induction from `K` to `G`. Here `K` is a subgroup of `H` as `K.subgroupOf H`, and smooth
induction from `K` to `G` is precomposed with restriction along the identification
`K ≃ₜ* K.subgroupOf H`. -/
noncomputable def indCompIndIso (h : K ≤ H) :
    indFunctor.{u, v, w} A (K.subgroupOf H) ⋙ indFunctor.{u, v, w} A H ≅
      resFunctor.{max v w} A
          (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom ⋙
        indFunctor.{u, v, w} A K :=
  -- The left adjoints of the two functors are isomorphic by `resCompResIso`.
  conjugateIsoEquiv (resIndCompAdjunction A) (resIndAdjunctionOfLe A h) (resCompResIso A h)

/-- The isomorphism `indCompIndIso` is compatible with the evaluations at `1`. -/
private theorem indCompIndIso_hom_app_apply_one (h : K ≤ H)
    (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (F : ((indFunctor.{u, v, w} A H).obj ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W)).obj) :
    (((indCompIndIso A h).hom.app W).hom.hom F).val.val 1 = (F.val.val 1).val.val 1 := by
  -- Both counits are evaluations at `1`, and the isomorphism is compatible with the counits.
  have key := congrArg (fun φ ↦ φ.hom.hom F) (conjugateEquiv_counit
    (resIndCompAdjunction A) (resIndAdjunctionOfLe A h) (resCompResIso A h).hom W)
  have hiso := congrArg ((resIndCompAdjunction A).counit.app W).hom.hom
    (resCompResIso_hom_app_hom_hom_apply A h _ F)
  exact (resIndAdjunctionOfLe_counit_apply A h W _).symm.trans
    (key.trans (hiso.trans (resIndCompAdjunction_counit_apply A W F)))

/-- The value of a twice induced vector at `k * g`, for `k` in `H`, is the translate by `k` of its
value at `g`. -/
private theorem indIndFunctor_apply_coe_mul (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (F : ((indFunctor.{u, v, w} A H).obj ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W)).obj)
    (g : G) (k : H) : (F.val.val (k * g)).val.val 1 = (F.val.val g).val.val k := by
  have h₁ := congrArg (fun v : ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W).obj ↦ v.val.val 1)
    (F.val.property k g)
  have h₂ := indFunctor_obj_ρ_apply_val_val W k (F.val.val g) 1
  exact h₁.trans (h₂.trans (congrArg (F.val.val g).val.val (one_mul k)))

/-- The translate of a twice induced vector `F` by `g` has the value `F(g)` at `1`. -/
private theorem indIndFunctor_ρ_apply_one (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (F : ((indFunctor.{u, v, w} A H).obj ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W)).obj)
    (g : G) :
    ((((indFunctor.{u, v, w} A H).obj
      ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W)).obj.ρ g F).val.val 1).val.val 1 =
        (F.val.val g).val.val 1 := by
  have h₁ := indFunctor_obj_ρ_apply_val_val ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W) g F 1
  have h₂ := h₁.trans (congrArg F.val.val (one_mul g))
  exact congrArg (fun v : ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W).obj ↦ v.val.val 1) h₂

-- The formulas below are not `@[simp]`, as the evaluation lemmas for `indFunctor`: `simp` first
-- normalizes the functor objects in the types of their left-hand sides.

/-- **The isomorphism `Ind_H^G (Ind_K^H W) ≅ Ind_K^G W` sends `F` to `g ↦ F(g)(1)`.** -/
theorem indCompIndIso_hom_app_hom_hom_apply_val_val (h : K ≤ H)
    (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (F : ((indFunctor.{u, v, w} A H).obj ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W)).obj)
    (g : G) :
    (((indCompIndIso.{u, v, w} A h).hom.app W).hom.hom F).val.val g = (F.val.val g).val.val 1 := by
  -- Both values are the values at `1` for the translate of `F` by `g`.
  have h₁ := hom_hom_apply_val_val_eq_hom_hom_ρ_apply_val_val_one
    (X := (indFunctor.{u, v, w} A H).obj ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W))
    (Y := (resFunctor.{max v w} A
      (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom).obj W)
    ((indCompIndIso.{u, v, w} A h).hom.app W) F g
  have h₂ := indCompIndIso_hom_app_apply_one A h W
    (((indFunctor.{u, v, w} A H).obj ((indFunctor.{u, v, w} A (K.subgroupOf H)).obj W)).obj.ρ g F)
  exact h₁.trans (h₂.trans (indIndFunctor_ρ_apply_one A W F g))

/-- **The isomorphism `Ind_K^G W ≅ Ind_H^G (Ind_K^H W)` sends `f` to `g ↦ (k ↦ f(k g))`**, for
`g` in `G` and `k` in `H`. -/
theorem indCompIndIso_inv_app_hom_hom_apply_val_val_val_val (h : K ≤ H)
    (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (f : ((indFunctor.{u, v, w} A K).obj ((resFunctor.{max v w} A
      (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom).obj W)).obj)
    (g : G) (k : H) :
    ((((indCompIndIso.{u, v, w} A h).inv.app W).hom.hom f).val.val g).val.val k =
      f.val.val (k * g) := by
  -- Apply the formula for the isomorphism to the image `F` of `f` under its inverse.
  let F := ((indCompIndIso.{u, v, w} A h).inv.app W).hom.hom f
  have h₁ : (F.val.val g).val.val k = (F.val.val (k * g)).val.val 1 :=
    (indIndFunctor_apply_coe_mul A W F g k).symm
  have h₂ : (F.val.val (k * g)).val.val 1 =
      (((indCompIndIso.{u, v, w} A h).hom.app W).hom.hom F).val.val (k * g) :=
    (indCompIndIso_hom_app_hom_hom_apply_val_val A h W F (k * g)).symm
  have h₃ : ((indCompIndIso.{u, v, w} A h).hom.app W).hom.hom F = f :=
    congrArg (fun φ ↦ φ.hom.hom f) ((indCompIndIso.{u, v, w} A h).inv_hom_id_app W)
  -- The steps are joined with `Eq.trans`, as in `resIndAdjunctionOfLe_counit_apply`.
  exact (h₁.trans h₂).trans (congrArg (fun x ↦ x.val.val ((k : G) * g)) h₃)

end TauCeti.SmoothRep
