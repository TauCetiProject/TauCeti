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

omit [DiscreteTopology A] in
/-- The action map `(g, v) ↦ g • v` of a smooth discrete representation is jointly continuous. -/
private theorem continuous_ρ (X : SmoothDiscreteTopRep.{u, v, w} A G) :
    Continuous fun gv : G × X.obj.V ↦ X.obj.ρ gv.1 gv.2 := by
  let := TopRep.distribMulAction X.obj
  have : ContinuousSMul G X.obj.V := X.property.continuousSMul
  exact continuous_smul

/-- The continuous map `x ↦ x • f x⁻¹` of a smoothly induced function `f`: the value of
`ContRepresentation.coindEquivCoind₁` at `f`, as a function in the continuous coinduction along
`1 : Unit →ₜ* G`. -/
private noncomputable def indBotToCoind₁ (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (f : (indBot.{u, v, w} X).obj) : C(G, X.obj.V) :=
  have hf₀ := isLocallyConstant_coindV_of_mem_smoothVectors f.property
  -- the same function, with values in `X.obj.V`, where the topology is found
  let f' : G → X.obj.V := f.val.val
  have hf : IsLocallyConstant f' := hf₀
  let e := ContRepresentation.coindEquivCoind₁ X.obj.ρ (continuous_ρ X)
  e ⟨⟨f', hf.continuous⟩, fun _ x ↦ congrArg f' (one_mul x)⟩

variable [CompactSpace G]

/-- The `G`-map from `C(G, X)` to the smooth induction of `X` from the trivial subgroup that
sends `F` to the function `g ↦ g • F g⁻¹`: the inverse of
`ContRepresentation.coindEquivCoind₁`, with values in the smooth vectors, because `C(G, X)` is
smooth. -/
private noncomputable def coind₁ToIndBot (X : SmoothDiscreteTopRep.{u, v, max v w} A G) :
    (equivSmoothDiscreteTopRep A G).inverse.obj ⟨X.obj.coind₁, X.property.coind₁⟩ ⟶
      indBot.{u, v, w} X :=
  let e := (ContRepresentation.coindEquivCoind₁ X.obj.ρ (continuous_ρ X)).symm
  ObjectProperty.homMk <| Rep.ofHom <| IntertwiningMap.liftSmoothVectors
    ⟨(FunLike.coeLinearMap A C(G, X.obj.V) ∘ₗ Submodule.subtype _ ∘ₗ
        e.toContinuousLinearEquiv.toLinearEquiv.toLinearMap).codRestrict _ fun F h g ↦ by
          rw [Subsingleton.elim h 1, map_one, map_one, one_mul]
          -- both sides are now the same value, up to the action of `1` as the identity map
          rfl,
      fun g ↦ LinearMap.ext fun F ↦ Subtype.ext <| funext fun x ↦
        DFunLike.congr_fun (congrArg Subtype.val (e.toContIntertwiningMap.isIntertwining g F)) x⟩

/-- The function of `coind₁ToIndBot X F` is that of the inverse of
`ContRepresentation.coindEquivCoind₁`. -/
private theorem coind₁ToIndBot_apply (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (F : C(G, X.obj.V)) (g : G) :
    ((coind₁ToIndBot.{u, v, w} X).hom.hom F).val.val g =
      ((ContRepresentation.coindEquivCoind₁ X.obj.ρ (continuous_ρ X)).symm F).val g :=
  -- `coind₁ToIndBot X` is by definition the lift of this inverse to the smooth vectors
  (congrFun (congrArg Subtype.val (IntertwiningMap.coe_liftSmoothVectors_apply
    (ρ := ((equivSmoothDiscreteTopRep A G).inverse.obj ⟨X.obj.coind₁, X.property.coind₁⟩).obj.ρ)
      _ F)) g).trans rfl

private theorem indBotToCoind₁_coind₁ToIndBot (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (F : C(G, X.obj.V)) :
    indBotToCoind₁.{u, v, w} X ((coind₁ToIndBot.{u, v, w} X).hom.hom F) = F :=
  (congrArg (ContRepresentation.coindEquivCoind₁ X.obj.ρ (continuous_ρ X))
    (Subtype.ext (ContinuousMap.ext (coind₁ToIndBot_apply X F)))).trans
      (ContRepresentation.Equiv.apply_symm_apply _ F)

private theorem coind₁ToIndBot_indBotToCoind₁ (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (f : (indBot.{u, v, w} X).obj) :
    (coind₁ToIndBot.{u, v, w} X).hom.hom (indBotToCoind₁.{u, v, w} X f) = f :=
  indFunctor_obj_ext fun g ↦ (coind₁ToIndBot_apply X _ g).trans <| by
    rw [indBotToCoind₁, ContRepresentation.Equiv.symm_apply_apply]
    -- `indBotToCoind₁` keeps the function of `f`
    rfl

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
  -- `ContRepresentation.coindEquivCoind₁` is the twist `f ↦ (g ↦ g • f g⁻¹)` in both directions
  (coind₁ToIndBot_apply X F g).trans
    (ContRepresentation.coindLEquivCoind₁_symm_apply_coe_apply X.obj.ρ (continuous_ρ X) F g)

/-- The inverse of `coind₁IsoIndFunctorBot` sends a smoothly induced function `f` to the continuous
map `x ↦ x • f x⁻¹`. -/
theorem coind₁IsoIndFunctorBot_inv_apply (X : SmoothDiscreteTopRep.{u, v, max v w} A G)
    (f : ((indFunctor.{u, v, w} A (⊥ : Subgroup G)).obj ((resFunctor.{max v w} A
      (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
        ((equivSmoothDiscreteTopRep A G).inverse.obj X))).obj) (x : G) :
    DFunLike.coe (F := C(G, X.obj.V)) ((coind₁IsoIndFunctorBot.{u, v, w} X).inv.hom.hom f) x =
      X.obj.ρ x (f.val.val x⁻¹) :=
  -- The inverse of mkIso uses indBotToCoind₁, which applies coindEquivCoind₁ to the
  -- function of f. Its underlying linear equivalence is coindLEquivCoind₁.
  ContRepresentation.coindLEquivCoind₁_apply_apply X.obj.ρ (continuous_ρ X) _ x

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
  -- `TopRep.coind₁Functor` maps `F` to `f ∘ F`, and `resFunctor` and the inverse of
  -- `equivSmoothDiscreteTopRep` keep the underlying map of `f`, all by definition
  exact h₁.trans ((TopRep.hom_comm_apply f.hom g _).symm.trans (h₂.symm.trans h₃.symm))

end TauCeti.SmoothRep
