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
with the same underlying module of linear forms, naturally in `V`. The smooth dual of the line
`A(χ)` is the line `A(χ⁻¹)`.

## Main definitions

* `TauCeti.SmoothRep.smoothDualTwistIso`: the isomorphism `(V ⊗ χ)^∨ ≅ V^∨ ⊗ χ⁻¹`.
* `TauCeti.IsSmoothCharacter.smoothDualSmoothRepIso`: the isomorphism `A(χ)^∨ ≅ A(χ⁻¹)`.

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

namespace TauCeti.IsSmoothCharacter

universe u v

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)

/-- The linear equivalence underlying `smoothDualSmoothRepIso`: every linear form on `A(χ)` is
smooth, and it is determined by its value at `1`. -/
private noncomputable def smoothDualSmoothRepLinearEquiv :
    (SmoothRep.smoothDualObj.{u} hχ.smoothRep).obj ≃ₗ[A] hχ.inv.smoothRep.obj :=
  have : IsSmooth (ofLinearCharacter χ) := isSmooth_ofLinearCharacter_iff.2 hχ
  (LinearEquiv.ofTop _ (congrArg Subrepresentation.toSubmodule smoothVectors_dual_eq_top)).trans
    (LinearMap.ringLmapEquivSelf A A A)

private theorem smoothDualSmoothRepLinearEquiv_apply
    (l : (SmoothRep.smoothDualObj.{u} hχ.smoothRep).obj) :
    smoothDualSmoothRepLinearEquiv hχ l = l.val (1 : A) :=
  -- The value has the type `A`, because `hχ.inv.smoothRep` is a representation on `A`.
  LinearMap.ringLmapEquivSelf_apply A A A l.val

private theorem smoothDualSmoothRepLinearEquiv_symm_apply_val_apply (x y : A) :
    ((smoothDualSmoothRepLinearEquiv hχ).symm x).val y = y * x := by
  -- The linear form is on `A`, because `hχ.smoothRep` is a representation on `A`.
  let l : A →ₗ[A] A := ((smoothDualSmoothRepLinearEquiv hχ).symm x).val
  have h : x = l 1 := ((smoothDualSmoothRepLinearEquiv hχ).apply_symm_apply x).symm.trans
    (smoothDualSmoothRepLinearEquiv_apply hχ _)
  have hl : l y = y * l 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact hl.trans (congrArg (y * ·) h.symm)

/-- **The smooth dual of a character line** `A(χ)` is the line `A(χ⁻¹)`. The isomorphism sends a
linear form to its value at `1`. -/
noncomputable def smoothDualSmoothRepIso :
    SmoothRep.smoothDualObj.{u} hχ.smoothRep ≅ hχ.inv.smoothRep :=
  SmoothRep.mkIso (smoothDualSmoothRepLinearEquiv hχ) fun g ↦ LinearMap.ext fun l ↦ by
    -- Both sides are `χ g⁻¹ * l 1`.
    have hl : ((SmoothRep.smoothDualObj.{u} hχ.smoothRep).obj.ρ g l).val (1 : A) =
        ((χ g⁻¹ : Aˣ) : A) * l.val (1 : A) := by
      rw [Subrepresentation.coe_toRepresentation_apply, dual_apply, Module.Dual.transpose_apply]
      refine (congrArg l.val (ofLinearCharacter_apply χ g⁻¹ 1)).trans ?_
      rw [← smul_eq_mul, map_smul, smul_eq_mul]
    refine (smoothDualSmoothRepLinearEquiv_apply hχ _).trans (hl.trans ?_)
    refine Eq.trans ?_ (ofLinearCharacter_apply χ⁻¹ g _).symm
    rw [map_inv, inv_apply, LinearEquiv.coe_toLinearMap, smoothDualSmoothRepLinearEquiv_apply]

/-- The isomorphism `A(χ)^∨ ≅ A(χ⁻¹)` sends a linear form to its value at `1`. -/
theorem smoothDualSmoothRepIso_hom_hom_hom_apply
    (l : (SmoothRep.smoothDualObj.{u} hχ.smoothRep).obj) :
    hχ.smoothDualSmoothRepIso.hom.hom.hom l = l.val (1 : A) := by
  rw [smoothDualSmoothRepIso, SmoothRep.mkIso_hom_hom_hom_apply,
    smoothDualSmoothRepLinearEquiv_apply]

/-- The inverse of the isomorphism `A(χ)^∨ ≅ A(χ⁻¹)` sends `x` to the multiplication by `x`. -/
theorem smoothDualSmoothRepIso_inv_hom_hom_apply_val_apply (x y : A) :
    (hχ.smoothDualSmoothRepIso.inv.hom.hom x).val y = y * x := by
  rw [smoothDualSmoothRepIso, SmoothRep.mkIso_inv_hom_hom_apply,
    smoothDualSmoothRepLinearEquiv_symm_apply_val_apply]

end TauCeti.IsSmoothCharacter
