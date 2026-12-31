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
# The smooth dual of a restriction along an open homomorphism

Let `φ : H → G` be a continuous open homomorphism of topological groups and `V` a representation of
`G`. A vector of `V` is smooth for `G` exactly when it is smooth for the restriction of `V` to `H`
along `φ`. So restriction along `φ` commutes with the smooth dual, naturally in `V`, and does not
change the underlying module of linear forms. This applies to the inclusion of an open subgroup and
to the inflation along a quotient map, such as the projection `P → M` of a parabolic subgroup onto
its Levi quotient.

Restriction along a continuous homomorphism that is not open can introduce additional smooth linear
forms. For instance, for the inclusion of the trivial subgroup every linear form is smooth.

## Main definitions

* `TauCeti.SmoothRep.smoothDualResIso`: the smooth dual of a restriction is the restriction of
  the smooth dual.

## Main results

* `TauCeti.SmoothRep.smoothDualObjMap_resFunctor_comp_smoothDualResIso_hom`: naturality in `V`.
-/

public section

open CategoryTheory Representation Topology

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} {G : Type v} {H : Type v'} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
  {φ : H →ₜ* G} (hφ : IsOpenMap φ)

omit [SeparatelyContinuousMul G] [SeparatelyContinuousMul H] in
/-- The dual of the restriction of `V` along `φ` is the restriction of the dual of `V`. -/
private theorem dual_resFunctor_obj (V : SmoothRep.{max u w} A G) :
    ((resFunctor A φ).obj V).obj.ρ.dual = V.obj.ρ.dual.comp (φ : H →* G) :=
  -- By `resFunctor_obj_obj`, restriction keeps the module and composes the action with `φ`.
  dual_comp V.obj.ρ (φ : H →* G)

/-- The linear equivalence underlying `smoothDualResIso`: the identity on linear forms. -/
private noncomputable def smoothDualResLinearEquiv (V : SmoothRep.{max u w} A G) :
    (smoothDualObj ((resFunctor A φ).obj V)).obj ≃ₗ[A]
      ((resFunctor A φ).obj (smoothDualObj V)).obj :=
  LinearEquiv.ofEq _ V.obj.ρ.dual.smoothVectors.toSubmodule <| Submodule.ext fun _ ↦ by
    rw [dual_resFunctor_obj]
    exact mem_smoothVectors_comp_iff (ρ := V.obj.ρ.dual) (φ := (φ : H →* G)) φ.continuous hφ

private theorem smoothDualResLinearEquiv_apply_val (V : SmoothRep.{max u w} A G)
    (l : (smoothDualObj ((resFunctor A φ).obj V)).obj) :
    (smoothDualResLinearEquiv.{w} hφ V l).val = l.val :=
  -- The two sides have the type `Dual A V`, because restriction keeps the module.
  LinearEquiv.coe_ofEq_apply _ l

private theorem smoothDualResLinearEquiv_symm_apply_val (V : SmoothRep.{max u w} A G)
    (l : ((resFunctor A φ).obj (smoothDualObj V)).obj) :
    ((smoothDualResLinearEquiv.{w} hφ V).symm l).val = l.val := by
  rw [← smoothDualResLinearEquiv_apply_val.{w} hφ V, LinearEquiv.apply_symm_apply]

/-- **The smooth dual of the restriction** along a continuous open homomorphism `φ : H → G` is the
restriction of the smooth dual. The isomorphism does not change the underlying linear forms. -/
noncomputable def smoothDualResIso (V : SmoothRep.{max u w} A G) :
    smoothDualObj ((resFunctor A φ).obj V) ≅ (resFunctor A φ).obj (smoothDualObj V) :=
  mkIso (smoothDualResLinearEquiv.{w} hφ V) fun x ↦ LinearMap.ext fun l ↦ Subtype.ext <| by
    -- Both sides are the linear form `V.obj.ρ.dual (φ x) l`.
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      smoothDualResLinearEquiv_apply_val, Subrepresentation.coe_toRepresentation_apply]
    -- By `resFunctor_obj_obj`, the linear forms on the restriction are those on `V`.
    let l' : V.obj.ρ.dual.smoothVectors.toSubmodule := smoothDualResLinearEquiv.{w} hφ V l
    have h₁ : ((resFunctor A φ).obj V).obj.ρ.dual x l.val = V.obj.ρ.dual (φ x) l.val :=
      LinearMap.congr_fun (DFunLike.congr_fun (dual_resFunctor_obj (φ := φ) V) x) l.val
    have h₂ : V.obj.ρ.dual (φ x) l.val = V.obj.ρ.dual (φ x) l'.val :=
      congrArg _ (smoothDualResLinearEquiv_apply_val.{w} hφ V l).symm
    have h₃ : V.obj.ρ.dual (φ x) l'.val = (V.obj.ρ.smoothDual (φ x) l').val :=
      (Subrepresentation.coe_toRepresentation_apply _ (φ x) l').symm
    exact h₁.trans <| h₂.trans <| h₃.trans <| congrArg Subtype.val
      (LinearMap.congr_fun (resFunctor_obj_obj_ρ_apply φ (smoothDualObj V) x) l').symm

/-- The isomorphism `smoothDualResIso` does not change the underlying linear form. This is not a
`simp` lemma, because `simp` first rewrites the representations in the type of the left side. -/
theorem smoothDualResIso_hom_hom_hom_apply_val (V : SmoothRep.{max u w} A G)
    (l : (smoothDualObj ((resFunctor A φ).obj V)).obj) :
    ((smoothDualResIso.{w} hφ V).hom.hom.hom l).val = l.val := by
  rw [smoothDualResIso, mkIso_hom_hom_hom_apply, smoothDualResLinearEquiv_apply_val]

/-- The inverse of `smoothDualResIso` does not change the underlying linear form. This is not a
`simp` lemma, for the same reason as `smoothDualResIso_hom_hom_hom_apply_val`. -/
theorem smoothDualResIso_inv_hom_hom_apply_val (V : SmoothRep.{max u w} A G)
    (l : ((resFunctor A φ).obj (smoothDualObj V)).obj) :
    ((smoothDualResIso.{w} hφ V).inv.hom.hom l).val = l.val := by
  rw [smoothDualResIso, mkIso_inv_hom_hom_apply, smoothDualResLinearEquiv_symm_apply_val]

/-- The isomorphism between the smooth dual of a restriction and the restriction of the smooth dual
is natural. -/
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
      _ = l.val (f'.hom.hom v) := smoothDualObjMap_hom_hom_apply_val_apply.{w} f' l v
      _ = l.val (f.hom.hom v) := by
        rw [resFunctor_map_hom φ f]
        exact congrArg l.val (Rep.resMap_hom_apply (φ : H →* G) f.hom v)
      _ = l'.val (f.hom.hom v) :=
        (LinearMap.congr_fun (smoothDualResIso_hom_hom_hom_apply_val.{w} hφ W l) _).symm
      _ = ((smoothDualObjMap.{w} f).hom.hom l').val v :=
        (smoothDualObjMap_hom_hom_apply_val_apply.{w} f l' v).symm
      _ = _ := LinearMap.congr_fun (congrArg Subtype.val
        (Rep.resMap_hom_apply (φ : H →* G) (smoothDualObjMap.{w} f).hom l').symm) v

end TauCeti.SmoothRep
