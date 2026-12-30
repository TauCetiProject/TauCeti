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

/-- **The smooth dual of a twist** by a smooth character `χ` is the twist of the smooth dual by
`χ⁻¹`. The isomorphism does not change the underlying linear forms. -/
noncomputable def smoothDualTwistIso (V : SmoothRep.{max u w} A G) :
    smoothDualObj ((twist χ hχ).obj V) ≅ (twist χ⁻¹ hχ.inv).obj (smoothDualObj V) :=
  have h : (charTwist χ V.obj.ρ).dual = charTwist χ⁻¹ V.obj.ρ.dual := dual_charTwist χ V.obj.ρ
  let e : (smoothDualObj ((twist χ hχ).obj V)).obj.V ≃ₗ[A] (smoothDualObj V).obj.V :=
    LinearEquiv.ofEq _ _ <| (congrArg (fun ρ ↦ ρ.smoothVectors.toSubmodule) h).trans
      (hχ.inv.toSubmodule_smoothVectors_charTwist V.obj.ρ.dual)
  mkIso e fun g ↦ LinearMap.ext fun l ↦ Subtype.ext <|
    (LinearMap.congr_fun (DFunLike.congr_fun h g) l.val).trans <|
      (charTwist_apply_apply χ⁻¹ V.obj.ρ.dual g l.val).trans
        (congrArg Subtype.val (twist_obj_obj_ρ_apply χ⁻¹ hχ.inv (smoothDualObj V) g (e l))).symm

/-- The isomorphism `smoothDualTwistIso` does not change the underlying linear form. -/
theorem smoothDualTwistIso_hom_hom_hom_apply_val (V : SmoothRep.{max u w} A G)
    (l : (smoothDualObj ((twist χ hχ).obj V)).obj) :
    ((smoothDualTwistIso.{w} hχ V).hom.hom.hom l).val = l.val :=
  (rfl)

/-- The inverse of `smoothDualTwistIso` does not change the underlying linear form. -/
theorem smoothDualTwistIso_inv_hom_hom_apply_val (V : SmoothRep.{max u w} A G)
    (l : ((twist χ⁻¹ hχ.inv).obj (smoothDualObj V)).obj) :
    ((smoothDualTwistIso.{w} hχ V).inv.hom.hom l).val = l.val :=
  (rfl)

/-- The isomorphism `(V ⊗ χ)^∨ ≅ V^∨ ⊗ χ⁻¹` is natural in `V`. -/
@[reassoc]
theorem smoothDualObjMap_twist_comp_smoothDualTwistIso_hom {V W : SmoothRep.{max u w} A G}
    (f : V ⟶ W) :
    smoothDualObjMap ((twist χ hχ).map f) ≫ (smoothDualTwistIso.{w} hχ V).hom =
      (smoothDualTwistIso.{w} hχ W).hom ≫ (twist χ⁻¹ hχ.inv).map (smoothDualObjMap f) :=
  hom_ext_apply fun l ↦ Subtype.ext <| LinearMap.ext fun v ↦ by
    let f' := (twist χ hχ).map f
    let l' := (smoothDualTwistIso.{w} hχ W).hom.hom.hom l
    -- A twist does not change linear maps, so both sides are the linear form `l ∘ f`.
    calc
      _ = ((smoothDualObjMap.{w} f').hom.hom l).val v :=
        LinearMap.congr_fun (smoothDualTwistIso_hom_hom_hom_apply_val.{w} hχ V
          ((smoothDualObjMap.{w} f').hom.hom l)) v
      _ = l.val (f'.hom.hom v) := smoothDualObjMap_hom_hom_apply_val_apply.{w} f' l v
      _ = l.val (f.hom.hom v) := congrArg l.val (twist_map_hom_hom_apply χ hχ f v)
      _ = l'.val (f.hom.hom v) :=
        (LinearMap.congr_fun (smoothDualTwistIso_hom_hom_hom_apply_val.{w} hχ W l) _).symm
      _ = ((smoothDualObjMap.{w} f).hom.hom l').val v :=
        (smoothDualObjMap_hom_hom_apply_val_apply.{w} f l' v).symm
      _ = _ := LinearMap.congr_fun (congrArg Subtype.val
        (twist_map_hom_hom_apply χ⁻¹ hχ.inv (smoothDualObjMap.{w} f) l').symm) v

end TauCeti.SmoothRep
