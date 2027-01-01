/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Twist

/-!
# The smooth dual of a twist

Let `χ` be a smooth character of a topological group `G` with values in a commutative ring `A`. A
linear form on a representation `V` of `G` is smooth for `V` exactly when it is smooth for the twist
`V ⊗ χ`, since `χ` is trivial on an open subgroup. So the smooth dual of `V ⊗ χ` is `V^∨ ⊗ χ⁻¹`,
with the same underlying module of linear forms, naturally in `V`.

## Main definitions

* `TauCeti.SmoothRep.smoothDualTwistIso`: the isomorphism `(V ⊗ χ)^∨ ≅ V^∨ ⊗ χ⁻¹`.

## Main results

* `TauCeti.SmoothRep.smoothDualObjMap_twist_comp_smoothDualTwistIso_hom`: naturality in `V`.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe w u v

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)

/-- The linear equivalence underlying `smoothDualTwistIso`: the identity on linear forms. -/
private noncomputable def smoothDualTwistLinearEquiv (V : SmoothRep.{max u w} A G) :
    (smoothDualObj ((twist χ hχ).obj V)).obj ≃ₗ[A]
      ((twist χ⁻¹ hχ.inv).obj (smoothDualObj V)).obj :=
  LinearEquiv.ofEq _ V.obj.ρ.dual.smoothVectors.toSubmodule <|
    (congrArg (fun ρ ↦ ρ.smoothVectors.toSubmodule) (dual_charTwist χ V.obj.ρ)).trans
      (hχ.inv.toSubmodule_smoothVectors_charTwist V.obj.ρ.dual)

private theorem smoothDualTwistLinearEquiv_apply_val (V : SmoothRep.{max u w} A G)
    (l : (smoothDualObj ((twist χ hχ).obj V)).obj) :
    (smoothDualTwistLinearEquiv.{w} hχ V l).val = l.val :=
  -- The two sides have the type `Dual A V`, because a twist keeps the module.
  LinearEquiv.coe_ofEq_apply _ l

private theorem smoothDualTwistLinearEquiv_symm_apply_val (V : SmoothRep.{max u w} A G)
    (l : ((twist χ⁻¹ hχ.inv).obj (smoothDualObj V)).obj) :
    ((smoothDualTwistLinearEquiv.{w} hχ V).symm l).val = l.val := by
  rw [← smoothDualTwistLinearEquiv_apply_val.{w} hχ V, LinearEquiv.apply_symm_apply]

/-- **The smooth dual of a twist** by a smooth character `χ` is the twist of the smooth dual by
`χ⁻¹`. The isomorphism does not change the underlying linear forms. -/
noncomputable def smoothDualTwistIso (V : SmoothRep.{max u w} A G) :
    smoothDualObj ((twist χ hχ).obj V) ≅ (twist χ⁻¹ hχ.inv).obj (smoothDualObj V) :=
  mkIso (smoothDualTwistLinearEquiv.{w} hχ V) fun g ↦ LinearMap.ext fun l ↦ Subtype.ext <| by
    -- Both sides are the linear form `χ⁻¹ g • V.obj.ρ.dual g l`.
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      smoothDualTwistLinearEquiv_apply_val, Subrepresentation.coe_toRepresentation_apply]
    refine (LinearMap.congr_fun (DFunLike.congr_fun (dual_charTwist χ V.obj.ρ) g) l.val).trans ?_
    rw [charTwist_apply_apply, twist_obj_obj_ρ_apply, Submodule.coe_smul_of_tower,
      Subrepresentation.coe_toRepresentation_apply, smoothDualTwistLinearEquiv_apply_val,
      Units.smul_def]

/-- The isomorphism `smoothDualTwistIso` does not change the underlying linear form. This is not a
`simp` lemma, because `simp` first rewrites the representations in the type of the left side. -/
theorem smoothDualTwistIso_hom_hom_hom_apply_val (V : SmoothRep.{max u w} A G)
    (l : (smoothDualObj ((twist χ hχ).obj V)).obj) :
    ((smoothDualTwistIso.{w} hχ V).hom.hom.hom l).val = l.val := by
  rw [smoothDualTwistIso, mkIso_hom_hom_hom_apply, smoothDualTwistLinearEquiv_apply_val]

/-- The inverse of `smoothDualTwistIso` does not change the underlying linear form. This is not a
`simp` lemma, for the same reason as `smoothDualTwistIso_hom_hom_hom_apply_val`. -/
theorem smoothDualTwistIso_inv_hom_hom_apply_val (V : SmoothRep.{max u w} A G)
    (l : ((twist χ⁻¹ hχ.inv).obj (smoothDualObj V)).obj) :
    ((smoothDualTwistIso.{w} hχ V).inv.hom.hom l).val = l.val := by
  rw [smoothDualTwistIso, mkIso_inv_hom_hom_apply, smoothDualTwistLinearEquiv_symm_apply_val]

/-- The isomorphism `(V ⊗ χ)^∨ ≅ V^∨ ⊗ χ⁻¹` is natural in `V`. -/
@[reassoc]
theorem smoothDualObjMap_twist_comp_smoothDualTwistIso_hom {V W : SmoothRep.{max u w} A G}
    (f : V ⟶ W) :
    smoothDualObjMap ((twist χ hχ).map f) ≫ (smoothDualTwistIso.{w} hχ V).hom =
      (smoothDualTwistIso.{w} hχ W).hom ≫ (twist χ⁻¹ hχ.inv).map (smoothDualObjMap f) :=
  hom_ext_apply fun l ↦ Subtype.ext <| LinearMap.ext fun v ↦ by
    -- A twist does not change linear maps, so both sides are the linear form `l ∘ f`.
    rw [comp_hom_hom_apply, comp_hom_hom_apply, smoothDualTwistIso_hom_hom_hom_apply_val.{w},
      smoothDualObjMap_hom_hom_apply_val_apply.{w}, twist_map_hom_hom_apply,
      twist_map_hom_hom_apply, smoothDualObjMap_hom_hom_apply_val_apply.{w},
      smoothDualTwistIso_hom_hom_hom_apply_val.{w}]

end TauCeti.SmoothRep
