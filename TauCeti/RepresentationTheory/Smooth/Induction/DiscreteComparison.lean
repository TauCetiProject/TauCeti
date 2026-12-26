/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Smooth.DiscreteComparison
public import TauCeti.RepresentationTheory.Smooth.Induction
import TauCeti.RepresentationTheory.Smooth.CompactInduction

/-!
# Continuous coinduction as smooth induction from the trivial subgroup

Let `G` be a compact topological group, `A` a discrete ring and `X` a smooth discrete
representation of `G` over `A`. The representation `C(G, X)` of continuous maps, with the action
`(g • F) x = g • F (g⁻¹ * x)`, is again smooth and discrete. This file identifies it with the smooth
induction of `X` from the trivial subgroup, whose action is right translation. The isomorphism sends
`F` to `g ↦ g • F g⁻¹`, and it is natural in `X`.

## Main definitions

* `TauCeti.SmoothRep.coind₁IsoIndFunctorBot`: the isomorphism from `C(G, X)` to the smooth induction
  of `X` from the trivial subgroup, for compact `G` and smooth discrete `X`.

## Main results

Under the same hypotheses:

* `TauCeti.SmoothRep.coind₁IsoIndFunctorBot_hom_apply_val_val` and
  `TauCeti.SmoothRep.coind₁IsoIndFunctorBot_inv_apply`: the values of the isomorphism and of its
  inverse.
* `TauCeti.SmoothRep.coind₁IsoIndFunctorBot_hom_naturality`: the isomorphism is natural in `X`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §6
  (induced modules).
-/

public section

open CategoryTheory Representation

universe u v w

namespace TauCeti.SmoothRep

variable {A : Type u} [Ring A] [TopologicalSpace A] [DiscreteTopology A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The smooth induction from the trivial subgroup of the representation underlying `X`. -/
-- An abbreviation, so that the lemmas on `indFunctor` apply to it.
private noncomputable abbrev indBot (X : SmoothDiscreteTopRep.{u, v, max v w} A G) :
    SmoothRep.{max v w} A G :=
  (indFunctor.{u, v, w} A (⊥ : Subgroup G)).obj ((resFunctor.{max v w} A
    (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
      ((equivSmoothDiscreteTopRep A G).inverse.obj X))

/-- The continuous map `x ↦ x • f x⁻¹` of a smoothly induced function `f`. -/
private noncomputable def indBotToCoind₁ (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (f : (indBot.{u, v, w} X).obj) : C(G, X.obj.V) where
  toFun x := X.obj.ρ x (f.val.val x⁻¹)
  continuous_toFun := by
    let := TopRep.distribMulAction X.obj
    have : ContinuousSMul G X.obj.V := X.property.continuousSMul
    have hf₀ := isLocallyConstant_coindV_inv_of_mem_smoothVectors f.property
    -- the same function, with values in `X.obj.V`, where the topology and the action are found
    let f' : G → X.obj.V := fun x ↦ f.val.val x⁻¹
    have hf : IsLocallyConstant f' := hf₀
    exact continuous_id.smul hf.continuous

private theorem indBotToCoind₁_apply (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (f : (indBot.{u, v, w} X).obj) (x : G) :
    indBotToCoind₁ X f x = X.obj.ρ x (f.val.val x⁻¹) := rfl

variable [CompactSpace G]

/-- The `G`-map from `C(G, X)` to the smooth induction of `X` from the trivial subgroup that
corresponds to evaluation at `1`. -/
-- It is written out, because `resIndHomEquiv` asks for a commutative ring `A`.
private noncomputable def coind₁ToIndBot (X : SmoothDiscreteTopRep.{u, v, max v w} A G) :
    (equivSmoothDiscreteTopRep A G).inverse.obj ⟨X.obj.coind₁, X.property.coind₁⟩ ⟶
      indBot.{u, v, w} X :=
  let ρ := ((equivSmoothDiscreteTopRep A G).inverse.obj ⟨X.obj.coind₁, X.property.coind₁⟩).obj.ρ
  ObjectProperty.homMk <| Rep.ofHom <| IntertwiningMap.liftSmoothVectors
    ⟨(LinearMap.pi fun g ↦ (ContinuousMap.evalCLM A (1 : G)).toLinearMap ∘ₗ ρ g).codRestrict _
        fun F h g ↦ by
          rw [Subsingleton.elim h 1, map_one, map_one, one_mul]
          rfl,
      fun g ↦ LinearMap.ext fun F ↦ Subtype.ext <| funext fun x ↦
        congrArg (ContinuousMap.evalCLM A (1 : G)) (LinearMap.congr_fun (map_mul ρ x g) F).symm⟩

private theorem coind₁ToIndBot_apply (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (F : C(G, X.obj.V)) (g : G) :
    ((coind₁ToIndBot.{u, v, w} X).hom.hom F).val.val g = X.obj.ρ g (F g⁻¹) :=
  -- the action on `C(G, X)` is `(g • F) x = g • F (g⁻¹ * x)`, here at `x = 1`
  (congrFun (congrArg Subtype.val (IntertwiningMap.coe_liftSmoothVectors_apply
    (ρ := ((equivSmoothDiscreteTopRep A G).inverse.obj ⟨X.obj.coind₁, X.property.coind₁⟩).obj.ρ)
      _ F)) g).trans <|
    (ContRepresentation.coind₁_apply_apply X.obj.ρ g F 1).trans (by rw [mul_one])

private theorem indBotToCoind₁_coind₁ToIndBot (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (F : C(G, X.obj.V)) :
    indBotToCoind₁.{u, v, w} X ((coind₁ToIndBot.{u, v, w} X).hom.hom F) = F :=
  ContinuousMap.ext fun x ↦ (indBotToCoind₁_apply X _ x).trans <|
    (congrArg (X.obj.ρ x) (coind₁ToIndBot_apply X F x⁻¹)).trans <|
      (ContRepresentation.apply_inv_apply A X.obj.V X.obj.ρ x _).trans (congrArg F (inv_inv x))

private theorem coind₁ToIndBot_indBotToCoind₁ (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (f : (indBot.{u, v, w} X).obj) :
    (coind₁ToIndBot.{u, v, w} X).hom.hom (indBotToCoind₁.{u, v, w} X f) = f :=
  indFunctor_obj_ext fun g ↦ (coind₁ToIndBot_apply X _ g).trans <|
    (congrArg (X.obj.ρ g) (indBotToCoind₁_apply X f g⁻¹)).trans <|
      (ContRepresentation.apply_inv_apply A X.obj.V X.obj.ρ g _).trans
        (congrArg f.val.val (inv_inv g))

/-- **Continuous coinduction is smooth induction from the trivial subgroup.** For a smooth discrete
representation `X` of a compact group `G`, the representation `C(G, X)` with the action
`(g • F) x = g • F (g⁻¹ * x)` is isomorphic to the smooth induction of `X` from the trivial
subgroup. The isomorphism sends `F` to `g ↦ g • F g⁻¹`. -/
noncomputable def coind₁IsoIndFunctorBot (X : SmoothDiscreteTopRep.{u, v, max v w} A G) :
    (equivSmoothDiscreteTopRep A G).inverse.obj ⟨X.obj.coind₁, X.property.coind₁⟩ ≅
      (indFunctor.{u, v, w} A (⊥ : Subgroup G)).obj ((resFunctor.{max v w} A
        (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
          ((equivSmoothDiscreteTopRep A G).inverse.obj X)) :=
  mkIso
    { (coind₁ToIndBot.{u, v, w} X).hom.hom.toLinearMap with
      invFun := indBotToCoind₁.{u, v, w} X
      left_inv := indBotToCoind₁_coind₁ToIndBot.{u, v, w} X
      right_inv := coind₁ToIndBot_indBotToCoind₁.{u, v, w} X }
    (coind₁ToIndBot.{u, v, w} X).hom.hom.isIntertwining'

-- The two evaluation lemmas are not `@[simp]`, like those of `indFunctor`: `simp` first normalizes
-- the functor objects in the types of their left-hand sides, after which they no longer match.

/-- The isomorphism `coind₁IsoIndFunctorBot` sends `F : C(G, X)` to `g ↦ g • F g⁻¹`. -/
theorem coind₁IsoIndFunctorBot_hom_apply_val_val (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (F : C(G, X.obj.V)) (g : G) :
    ((coind₁IsoIndFunctorBot.{u, v, w} X).hom.hom.hom F).val.val g = X.obj.ρ g (F g⁻¹) :=
  coind₁ToIndBot_apply X F g

/-- The inverse of `coind₁IsoIndFunctorBot` sends a smoothly induced function `f` to the continuous
map `x ↦ x • f x⁻¹`. -/
theorem coind₁IsoIndFunctorBot_inv_apply (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (f : ((indFunctor.{u, v, w} A (⊥ : Subgroup G)).obj ((resFunctor.{max v w} A
      (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
        ((equivSmoothDiscreteTopRep A G).inverse.obj X))).obj) (x : G) :
    DFunLike.coe (F := C(G, X.obj.V)) ((coind₁IsoIndFunctorBot.{u, v, w} X).inv.hom.hom f) x =
      X.obj.ρ x (f.val.val x⁻¹) :=
  indBotToCoind₁_apply X f x

/-- The isomorphism `coind₁IsoIndFunctorBot` is natural in the smooth discrete representation. -/
@[reassoc]
theorem coind₁IsoIndFunctorBot_hom_naturality {X Y : SmoothDiscreteTopRep.{u, v, max v w} A G}
    (f : X ⟶ Y) :
    (equivSmoothDiscreteTopRep A G).inverse.map
        (X := ⟨X.obj.coind₁, X.property.coind₁⟩) (Y := ⟨Y.obj.coind₁, Y.property.coind₁⟩)
        (ObjectProperty.homMk ((TopRep.coind₁Functor A G).map f.hom)) ≫
        (coind₁IsoIndFunctorBot.{u, v, w} Y).hom =
      (coind₁IsoIndFunctorBot.{u, v, w} X).hom ≫
        (indFunctor.{u, v, w} A (⊥ : Subgroup G)).map ((resFunctor.{max v w} A
          (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).map
            ((equivSmoothDiscreteTopRep A G).inverse.map f)) := by
  refine ObjectProperty.hom_ext _ (Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext
    fun F ↦ indFunctor_obj_ext fun g ↦ ?_)))
  have h₁ := coind₁IsoIndFunctorBot_hom_apply_val_val Y
    (((TopRep.coind₁Functor A G).map f.hom).hom F) g
  have h₂ := congrArg f.hom.hom (coind₁IsoIndFunctorBot_hom_apply_val_val X F g)
  have h₃ := indFunctor_map_hom_hom_apply_val_val ((resFunctor.{max v w} A
    (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).map
      ((equivSmoothDiscreteTopRep A G).inverse.map f))
    ((coind₁IsoIndFunctorBot.{u, v, w} X).hom.hom.hom F) g
  exact h₁.trans ((TopRep.hom_comm_apply f.hom g _).symm.trans (h₂.symm.trans h₃.symm))

end TauCeti.SmoothRep
