/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.LocallyConstantCocycles
public import TauCeti.RepresentationTheory.Langlands.LParameter.Basic

/-!
# The functor of L-parameters

Let `Γ` be a topological group with a continuous homomorphism `η` to a topological group `Q` that
acts on an affine group `G` over a topological ring `R`. The L-parameters of `Γ` with values in
`G(A)` form a functor of the commutative `R`-algebra `A`, by change of coefficients. For general `Γ`
this functor need not be representable. If `Γ` is the Weil group of a nonarchimedean local field, a
scheme represents it under the hypotheses of `TauCeti.LParameter.weilParameterSchemePointsIso`.

A crossed cocycle that is locally constant is an L-parameter. If all L-parameters are locally
constant, then the functor of L-parameters is the functor of locally constant crossed cocycles.

## Main definitions

* `TauCeti.LParameter.functor`: the functor of L-parameters.
* `TauCeti.LParameter.comapNatTrans`: restriction along a continuous homomorphism, as a natural
  transformation.
* `TauCeti.LParameter.locallyConstantEquiv`: the locally constant L-parameters are the locally
  constant crossed cocycles.
* `TauCeti.LParameter.functorIsoLocallyConstantCocycles`: the comparison with the functor of locally
  constant crossed cocycles, if all L-parameters are locally constant.

## Main results

* `TauCeti.LParameter.functorIsoLocallyConstantCocycles_hom_app_smul`: this comparison is
  equivariant for gauge if `Q` is discrete.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), §VIII.1.1.
-/

public section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat (locallyConstantCocycles mapValue_pointsAction
  mem_locallyConstantCocycles_iff pointsAction pointsAction_congr)

universe u v w w' q

namespace TauCeti.LParameter

variable {R : Type u} [CommRing R] [TopologicalSpace R] {H : _root_.CommHopfAlgCat.{v} R}
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ] {Q : Type q} [Group Q] [TopologicalSpace Q]

section Functor

variable (ρ : Q →* Aut H) (η : Γ →ₜ* Q)

/-- **The functor of L-parameters** of `Γ` on commutative `R`-algebras. An algebra homomorphism acts
by change of coefficients. -/
-- The objects must unfold, so that they are seen as types of L-parameters.
@[expose] noncomputable def functor : CommAlgCat.{w'} R ⥤ Type (max v w w') where
  obj A := LParameter ρ η A
  map f := ↾fun φ ↦ φ.map f.hom
  map_id _ := ConcreteCategory.hom_ext _ _ fun (φ : LParameter ρ η _) ↦ φ.map_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun (φ : LParameter ρ η _) ↦
    (φ.map_map f.hom g.hom).symm

/-- The value of the functor of L-parameters at `A` is the type of L-parameters with values in
`G(A)`. -/
theorem functor_obj (A : CommAlgCat.{w'} R) : (functor ρ η).obj A = LParameter ρ η A :=
  (rfl)

/-- The functor of L-parameters acts on morphisms by change of coefficients. -/
@[simp]
theorem functor_map_apply {A B : CommAlgCat.{w'} R} (f : A ⟶ B) (φ : LParameter ρ η A) :
    (functor ρ η).map f φ = φ.map f.hom :=
  (rfl)

/-- Restriction of L-parameters along a continuous homomorphism, as a natural transformation. -/
noncomputable def comapNatTrans {Δ : Type w} [Group Δ] [TopologicalSpace Δ] (f : Δ →ₜ* Γ) :
    functor.{u, v, w, w'} ρ η ⟶ functor ρ (η.comp f) where
  app _ := ↾fun φ ↦ φ.comap f
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun (φ : LParameter ρ η _) ↦ φ.comap_map f g.hom

/-- The natural transformation `comapNatTrans` restricts an L-parameter. -/
@[simp]
theorem comapNatTrans_app_apply {Δ : Type w} [Group Δ] [TopologicalSpace Δ] (f : Δ →ₜ* Γ)
    {A : CommAlgCat.{w'} R} (φ : LParameter ρ η A) :
    (comapNatTrans ρ η f).app A φ = φ.comap f :=
  (rfl)

end Functor

section LocallyConstant

variable {ρ : Q →* Aut H} {η : Γ →ₜ* Q} {ρ' : Γ →* Aut H} (hρ : ∀ γ, ρ' γ = ρ (η γ))

/-- The locally constant L-parameters with values in `G(A)` are the locally constant crossed
cocycles. The action `ρ'` of `Γ` is the action through `η`. -/
noncomputable def locallyConstantEquiv {A : Type*} [CommRing A] [Algebra R A] :
    {φ : LParameter ρ η A // IsLocallyConstant φ} ≃
      {c : CrossedCocycle (pointsAction ρ' A) // IsLocallyConstant c} where
  toFun φ :=
    have h := MonoidHom.ext fun γ ↦ (pointsAction_congr (hρ γ) A).symm
    ⟨φ.val.toCrossedCocycle.comapOfEq (.id Γ) h,
      funext (φ.val.toCrossedCocycle.comapOfEq_apply (.id Γ) h) ▸ φ.property⟩
  invFun c :=
    have h := MonoidHom.ext fun γ ↦ pointsAction_congr (hρ γ) A
    have hc := funext (c.val.comapOfEq_apply (.id Γ) h) ▸ c.property
    ⟨⟨c.val.comapOfEq (.id Γ) h, .of_isLocallyConstant hc⟩, hc⟩
  left_inv φ := by ext; simp
  right_inv c := by ext; simp

@[simp]
theorem coe_locallyConstantEquiv_apply {A : Type*} [CommRing A] [Algebra R A]
    (φ : {φ : LParameter ρ η A // IsLocallyConstant φ}) (γ : Γ) :
    (locallyConstantEquiv hρ φ).val γ = φ.val γ := by
  simp [locallyConstantEquiv]

@[simp]
theorem coe_locallyConstantEquiv_symm_apply {A : Type*} [CommRing A] [Algebra R A]
    (c : {c : CrossedCocycle (pointsAction ρ' A) // IsLocallyConstant c}) (γ : Γ) :
    ((locallyConstantEquiv (ρ := ρ) (η := η) hρ).symm c).val γ = c.val γ := by
  simp [locallyConstantEquiv]

variable (h : ∀ (A : CommAlgCat.{w'} R) (φ : LParameter ρ η A), IsLocallyConstant φ)

/-- **L-parameters as locally constant crossed cocycles.** If all L-parameters of `Γ` are locally
constant, then the functor of L-parameters is the functor of locally constant crossed cocycles. The
action `ρ'` of `Γ` is the action through `η`. -/
noncomputable def functorIsoLocallyConstantCocycles :
    functor ρ η ≅ (locallyConstantCocycles ρ').toFunctor :=
  NatIso.ofComponents
    (fun A ↦ ((Equiv.subtypeUnivEquiv (h A)).symm.trans <| (locallyConstantEquiv hρ).trans <|
      Equiv.subtypeEquivRight fun _ ↦ mem_locallyConstantCocycles_iff.symm).toIso)
    fun {A B} f ↦ ConcreteCategory.hom_ext _ _ fun (φ : LParameter ρ η A) ↦
      have hη (C : CommAlgCat.{w'} R) :
          ((pointsAction ρ C).comp (η : Γ →* Q)).comp (.id Γ) = pointsAction ρ' C :=
        MonoidHom.ext fun γ ↦ (pointsAction_congr (hρ γ) C).symm
      -- By definition, `locallyConstantEquiv` is `CrossedCocycle.comapOfEq` along the identity, and
      -- the functor of crossed cocycles acts on morphisms by `CrossedCocycle.map`.
      Subtype.ext <| (congrArg (·.comapOfEq (.id Γ) (hη B)) (toCrossedCocycle_map f.hom φ)).trans <|
        φ.toCrossedCocycle.comapOfEq_map (.id Γ) (hη A) (hη B) (AlgHom.mapValue f.hom)
          fun γ ↦ mapValue_pointsAction ρ f.hom (η γ)

/-- The crossed cocycle of an L-parameter has the same values. -/
-- `simp↓`: otherwise `CategoryTheory.Subfunctor.toFunctor_obj` first rewrites a type on the left.
@[simp↓]
theorem functorIsoLocallyConstantCocycles_hom_app_apply {A : CommAlgCat.{w'} R}
    (φ : LParameter ρ η A) (γ : Γ) :
    DFunLike.coe (F := CrossedCocycle (pointsAction ρ' A))
      ((functorIsoLocallyConstantCocycles hρ h).hom.app A φ).val γ = φ γ :=
  -- By definition, the component at `A` is `locallyConstantEquiv`, between identifications of
  -- subtypes that do not change the underlying function.
  coe_locallyConstantEquiv_apply hρ ⟨φ, h A φ⟩ γ

/-- The L-parameter of a locally constant crossed cocycle has the same values. -/
-- `simp↓`: otherwise `CategoryTheory.Subfunctor.toFunctor_obj` first rewrites a type on the left.
@[simp↓]
theorem functorIsoLocallyConstantCocycles_inv_app_apply {A : CommAlgCat.{w'} R}
    (c : (locallyConstantCocycles ρ').toFunctor.obj A) (γ : Γ) :
    DFunLike.coe (F := LParameter ρ η A)
      ((functorIsoLocallyConstantCocycles hρ h).inv.app A c) γ =
        DFunLike.coe (F := CrossedCocycle (pointsAction ρ' A)) c.val γ :=
  -- By definition, as for `hom`.
  coe_locallyConstantEquiv_symm_apply hρ
    ⟨c.val, mem_locallyConstantCocycles_iff.1 c.property⟩ γ

/-- The comparison with locally constant crossed cocycles is equivariant for gauge if `Q` is
discrete. -/
-- `simp↓`: otherwise `CategoryTheory.Subfunctor.toFunctor_obj` first rewrites a type on the left.
@[simp↓]
theorem functorIsoLocallyConstantCocycles_hom_app_smul [IsTopologicalRing R] [DiscreteTopology Q]
    {A : CommAlgCat.{w'} R} (g : WithConv (H →ₐ[R] A)) (φ : LParameter ρ η A) :
    ((functorIsoLocallyConstantCocycles hρ h).hom.app A (g • φ)).val =
      HSMul.hSMul (β := CrossedCocycle (pointsAction ρ' A)) g
        ((functorIsoLocallyConstantCocycles hρ h).hom.app A φ).val :=
  -- By definition, the underlying crossed cocycle is `CrossedCocycle.comapOfEq` along the identity.
  φ.toCrossedCocycle.comapOfEq_smul (.id Γ)
    (MonoidHom.ext fun γ ↦ (pointsAction_congr (hρ γ) A).symm) g

end LocallyConstant

end TauCeti.LParameter
