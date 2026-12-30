/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Res
import TauCeti.RepresentationTheory.Dual

/-!
# The smooth dual of an inflation

Let `φ : H → G` be a quotient map of topological groups and `V` a representation of `G`. A vector of
`V` is smooth for `G` exactly when it is smooth for the inflation of `V` to `H` along `φ`. So
inflation commutes with the smooth dual, naturally in `V`, and does not change the underlying module
of linear forms. For a parabolic subgroup `P` with Levi quotient `M`, this applies to the projection
`P → M`.

For a general homomorphism there are more smooth linear forms on the inflation. For instance, for
the inclusion of the trivial subgroup every linear form is smooth.

## Main definitions

* `TauCeti.SmoothRep.smoothDualResIso`: the smooth dual of an inflation is the inflation of the
  smooth dual.

## Main results

* `TauCeti.SmoothRep.smoothDualObjMap_resFunctor_comp_smoothDualResIso_hom`: naturality in `V`.
-/

public section

open CategoryTheory Representation Topology

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} {G : Type v} {H : Type v'} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
  {φ : H →ₜ* G} (hφ : IsQuotientMap φ)

/-- **The smooth dual of an inflation** along a quotient map `φ : H → G` is the inflation of the
smooth dual. The isomorphism does not change the underlying linear forms. -/
noncomputable def smoothDualResIso (V : SmoothRep.{max u w} A G) :
    smoothDualObj ((resFunctor A φ).obj V) ≅ (resFunctor A φ).obj (smoothDualObj V) :=
  -- By `resFunctor_obj_obj`, restriction keeps the module and composes the action with `φ`.
  have h : ((resFunctor A φ).obj V).obj.ρ.dual = V.obj.ρ.dual.comp (φ : H →* G) :=
    dual_comp V.obj.ρ (φ : H →* G)
  let e : (smoothDualObj ((resFunctor A φ).obj V)).obj.V ≃ₗ[A] (smoothDualObj V).obj.V :=
    LinearEquiv.ofEq _ _ <| Submodule.ext fun _ ↦ by
      rw [h]
      exact mem_smoothVectors_comp_iff_of_isQuotientMap (ρ := V.obj.ρ.dual) (φ := (φ : H →* G)) hφ
  mkIso e fun x ↦ LinearMap.ext fun l ↦ Subtype.ext <|
    (LinearMap.congr_fun (DFunLike.congr_fun h x) l.val).trans <| congrArg Subtype.val
      (LinearMap.congr_fun (resFunctor_obj_obj_ρ_apply φ (smoothDualObj V) x) (e l)).symm

/-- The isomorphism `smoothDualResIso` does not change the underlying linear form. -/
theorem smoothDualResIso_hom_hom_hom_apply_val (V : SmoothRep.{max u w} A G)
    (l : (smoothDualObj ((resFunctor A φ).obj V)).obj) :
    ((smoothDualResIso.{w} hφ V).hom.hom.hom l).val = l.val :=
  (rfl)

/-- The inverse of `smoothDualResIso` does not change the underlying linear form. -/
theorem smoothDualResIso_inv_hom_hom_apply_val (V : SmoothRep.{max u w} A G)
    (l : ((resFunctor A φ).obj (smoothDualObj V)).obj) :
    ((smoothDualResIso.{w} hφ V).inv.hom.hom l).val = l.val :=
  (rfl)

/-- The isomorphism between the smooth dual of an inflation and the inflation of the smooth dual is
natural. -/
@[reassoc]
theorem smoothDualObjMap_resFunctor_comp_smoothDualResIso_hom {V W : SmoothRep.{max u w} A G}
    (f : V ⟶ W) :
    smoothDualObjMap ((resFunctor A φ).map f) ≫ (smoothDualResIso.{w} hφ V).hom =
      (smoothDualResIso.{w} hφ W).hom ≫ (resFunctor A φ).map (smoothDualObjMap f) :=
  hom_ext_apply fun l ↦ Subtype.ext <| LinearMap.ext fun v ↦ by
    let f' := (resFunctor A φ).map f
    let l' := (smoothDualResIso.{w} hφ W).hom.hom.hom l
    rw [comp_hom_hom_apply, comp_hom_hom_apply, resFunctor_map_hom φ (smoothDualObjMap f)]
    -- Restriction does not change linear maps, so both sides are the linear form `l ∘ f`.
    calc
      _ = ((smoothDualObjMap.{w} f').hom.hom l).val v :=
        LinearMap.congr_fun (smoothDualResIso_hom_hom_hom_apply_val.{w} hφ V
          ((smoothDualObjMap.{w} f').hom.hom l)) v
      _ = l.val (f.hom.hom v) := smoothDualObjMap_hom_hom_apply_val_apply.{w} f' l v
      _ = l'.val (f.hom.hom v) :=
        (LinearMap.congr_fun (smoothDualResIso_hom_hom_hom_apply_val.{w} hφ W l) _).symm
      _ = ((smoothDualObjMap.{w} f).hom.hom l').val v :=
        (smoothDualObjMap_hom_hom_apply_val_apply.{w} f l' v).symm
      _ = _ := LinearMap.congr_fun (congrArg Subtype.val
        (Rep.resMap_hom_apply (φ : H →* G) (smoothDualObjMap.{w} f).hom l').symm) v

end TauCeti.SmoothRep
