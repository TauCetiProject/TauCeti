/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.Character

/-!
# Twisting smooth representations by a smooth character

Let `G` be a topological group, `A` a commutative semiring and `χ : G →* Aˣ` a smooth character. The
twist `V ↦ V ⊗ χ`, the same module with `g` acting by `χ(g) ρ(g)` (`Representation.charTwist`),
preserves smoothness and keeps every intertwining map intertwining. So it is a functor
`SmoothRep.twist χ : SmoothRep A G ⥤ SmoothRep A G`, acting as the identity on underlying modules
and linear maps. Twisting by the trivial character is the identity, twisting by `ψ` and then by
`χ` is twisting by `χψ`, and twisting by `χ⁻¹` undoes twisting by `χ`. Hence the twist is an
autoequivalence of `SmoothRep A G` (`SmoothRep.twistEquiv`).

## Main definitions

* `TauCeti.SmoothRep.twist χ hχ`: the twist functor `V ↦ V ⊗ χ`.
* `TauCeti.SmoothRep.twistOneIso`: `twist 1 ≅ 𝟭`.
* `TauCeti.SmoothRep.twistCongr`: `twist χ ≅ twist ψ` when `χ = ψ`.
* `TauCeti.SmoothRep.twistCompTwistIso`: `twist ψ ⋙ twist χ ≅ twist (χψ)`.
* `TauCeti.SmoothRep.twistCompTwistInvIso`, `TauCeti.SmoothRep.twistInvCompTwistIso`:
  `twist χ ⋙ twist χ⁻¹ ≅ 𝟭` and `twist χ⁻¹ ⋙ twist χ ≅ 𝟭`.
* `TauCeti.SmoothRep.twistEquiv χ hχ`: the twist as an autoequivalence of `SmoothRep A G`.

## Main results

* `TauCeti.SmoothRep.twist_obj_obj_ρ_apply`, `TauCeti.SmoothRep.twist_map_hom_hom_apply`: the action
  on a twist, and the twist of a morphism.
* `TauCeti.SmoothRep.twistEquiv_symm_toAdjunction_homEquiv_apply_hom_hom_apply`: the bijection
  `Hom(V ⊗ χ⁻¹, W) ≃ Hom(V, W ⊗ χ)` keeps the underlying linear maps.
* `TauCeti.SmoothRep.additive_twist`, `TauCeti.SmoothRep.linear_twist`: over a commutative ring the
  twist is additive and linear.

## References

* I. Bernstein and A. Zelevinsky, *Representations of the group GL(n, F)*, Russian Math. Surveys
  31:3 (1976), 1–68, Ch. I §2, 2.25(c), p. 23.
-/

public section

noncomputable section

open CategoryTheory Representation

universe w u v

namespace TauCeti.SmoothRep

variable {A : Type u} {G : Type v} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- **The twist by a smooth character** `χ`, as an endofunctor of `SmoothRep A G`: it sends `V`
to the same module with `g` acting by `χ(g) ρ(g)`, and an intertwining map to the same linear map
(`Representation.IntertwiningMap.charTwistLinearEquiv`). -/
-- An abbreviation, so that the twisted objects are seen to have the same underlying modules.
abbrev twist (χ : G →* Aˣ) (hχ : IsSmoothCharacter χ) : SmoothRep.{w} A G ⥤ SmoothRep.{w} A G where
  obj V := ⟨Rep.of (charTwist χ V.obj.ρ), hχ.isSmooth_charTwist _⟩
  map f := ObjectProperty.homMk <| Rep.ofHom <| IntertwiningMap.charTwistLinearEquiv χ f.hom.hom
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- In the twist by `χ`, the element `g` acts by `χ g • ρ g`. This is not a `simp` lemma, because
`simp` first rewrites the twisted object on its left side. -/
theorem twist_obj_obj_ρ_apply (χ : G →* Aˣ) (hχ : IsSmoothCharacter χ) (V : SmoothRep.{w} A G)
    (g : G) (v : V.obj) : ((twist χ hχ).obj V).obj.ρ g v = χ g • V.obj.ρ g v :=
  charTwist_apply_apply χ V.obj.ρ g v

/-- The twist of a morphism is the same linear map. This is not a `simp` lemma, because `simp` first
rewrites the twisted morphism on its left side. -/
theorem twist_map_hom_hom_apply (χ : G →* Aˣ) (hχ : IsSmoothCharacter χ) {V W : SmoothRep.{w} A G}
    (f : V ⟶ W) (v : V.obj) : ((twist χ hχ).map f).hom.hom v = f.hom.hom v :=
  congrFun (IntertwiningMap.coe_charTwistLinearEquiv χ f.hom.hom) v

/-- **Twisting by the trivial character is the identity**: `twist 1 ≅ 𝟭`, with components the
identity of the underlying module. -/
@[expose, simps! hom_app inv_app]
def twistOneIso : twist.{w} (1 : G →* Aˣ) isSmoothCharacter_one ≅ 𝟭 (SmoothRep.{w} A G) :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _
      { hom := Rep.ofHom ⟨.id, fun g ↦ by ext; simp⟩
        inv := Rep.ofHom ⟨.id, fun g ↦ by ext; simp⟩ })
    fun _ ↦ by ext; simp

/-- **Twists by equal characters are isomorphic**: `twist χ ≅ twist ψ` when `χ = ψ`, with
components the identity of the underlying module. -/
@[expose, simps! hom_app inv_app]
def twistCongr {χ ψ : G →* Aˣ} {hχ : IsSmoothCharacter χ} {hψ : IsSmoothCharacter ψ}
    (h : χ = ψ) : twist.{w} χ hχ ≅ twist ψ hψ :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _
      { hom := Rep.ofHom ⟨.id, fun g ↦ by subst h; rfl⟩
        inv := Rep.ofHom ⟨.id, fun g ↦ by subst h; rfl⟩ })
    fun _ ↦ by ext; simp

/-- **Successive twists multiply the characters**: `twist ψ ⋙ twist χ ≅ twist (χψ)`, with
components the identity of the underlying module. -/
@[expose, simps! hom_app inv_app]
def twistCompTwistIso {χ ψ : G →* Aˣ} (hχ : IsSmoothCharacter χ) (hψ : IsSmoothCharacter ψ) :
    twist.{w} ψ hψ ⋙ twist χ hχ ≅ twist (χ * ψ) (hχ.mul hψ) :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _
      { hom := Rep.ofHom ⟨.id, fun g ↦ by ext; simp [mul_smul]⟩
        inv := Rep.ofHom ⟨.id, fun g ↦ by ext; simp [mul_smul]⟩ })
    fun _ ↦ by ext; simp

/-- **Twisting by `χ⁻¹` undoes twisting by `χ`**: `twist χ ⋙ twist χ⁻¹ ≅ 𝟭`. -/
-- The unsimplified right-hand sides keep the components as compositions `simp` can evaluate.
@[expose, simps! -simpRhs hom_app inv_app]
def twistCompTwistInvIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    twist.{w} χ hχ ⋙ twist χ⁻¹ hχ.inv ≅ 𝟭 (SmoothRep.{w} A G) :=
  twistCompTwistIso hχ.inv hχ ≪≫ twistCongr (inv_mul_cancel χ) ≪≫ twistOneIso

/-- **Twisting by `χ` undoes twisting by `χ⁻¹`**: `twist χ⁻¹ ⋙ twist χ ≅ 𝟭`. -/
-- The unsimplified right-hand sides keep the components as compositions `simp` can evaluate.
@[expose, simps! -simpRhs hom_app inv_app]
def twistInvCompTwistIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    twist.{w} χ⁻¹ hχ.inv ⋙ twist χ hχ ≅ 𝟭 (SmoothRep.{w} A G) :=
  twistCompTwistIso hχ hχ.inv ≪≫ twistCongr (mul_inv_cancel χ) ≪≫ twistOneIso

/-- **The twist by a smooth character is an autoequivalence** of `SmoothRep A G`, with inverse the
twist by `χ⁻¹`. -/
@[expose, simps functor inverse unitIso counitIso]
def twistEquiv (χ : G →* Aˣ) (hχ : IsSmoothCharacter χ) :
    SmoothRep.{w} A G ≌ SmoothRep.{w} A G where
  functor := twist χ hχ
  inverse := twist χ⁻¹ hχ.inv
  unitIso := (twistCompTwistInvIso hχ).symm
  counitIso := twistInvCompTwistIso hχ
  functor_unitIso_comp _ := by ext; simp

instance isEquivalence_twist (χ : G →* Aˣ) (hχ : IsSmoothCharacter χ) :
    (twist.{w} χ hχ).IsEquivalence :=
  (twistEquiv χ hχ).isEquivalence_functor

section Ring

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (χ : G →* Aˣ) (hχ : IsSmoothCharacter χ)

/-- Twisting preserves addition of morphisms. -/
instance additive_twist : (twist.{w} χ hχ).Additive where
  map_add {_ _ f k} := ObjectProperty.hom_ext _ <| Rep.hom_ext <|
    map_add (IntertwiningMap.charTwistLinearEquiv χ) f.hom.hom k.hom.hom

/-- Twisting is linear over the coefficient ring. -/
instance linear_twist : (twist.{w} χ hχ).Linear A where
  map_smul {_ _} f a := ObjectProperty.hom_ext _ <| Rep.hom_ext <|
    map_smul (IntertwiningMap.charTwistLinearEquiv χ) a f.hom.hom

end Ring

variable {χ ψ : G →* Aˣ} (hχ : IsSmoothCharacter χ) (hψ : IsSmoothCharacter ψ)
  (V : SmoothRep.{w} A G) (v : V.obj)

/-- The isomorphism `twistCongr` is the identity on vectors. -/
theorem twistCongr_hom_app_hom_hom_apply (h : χ = ψ) :
    ((twistCongr (hχ := hχ) (hψ := hψ) h).hom.app V).hom.hom v = v := (rfl)

/-- The inverse of `twistCongr` is the identity on vectors. -/
theorem twistCongr_inv_app_hom_hom_apply (h : χ = ψ) :
    ((twistCongr (hχ := hχ) (hψ := hψ) h).inv.app V).hom.hom v = v := (rfl)

/-- The isomorphism `twistCompTwistIso` is the identity on vectors. -/
theorem twistCompTwistIso_hom_app_hom_hom_apply :
    ((twistCompTwistIso hχ hψ).hom.app V).hom.hom v = v := (rfl)

/-- The inverse of `twistCompTwistIso` is the identity on vectors. -/
theorem twistCompTwistIso_inv_app_hom_hom_apply :
    ((twistCompTwistIso hχ hψ).inv.app V).hom.hom v = v := (rfl)

/-- The isomorphism `twistInvCompTwistIso` is the identity on vectors. -/
theorem twistInvCompTwistIso_hom_app_hom_hom_apply :
    ((twistInvCompTwistIso hχ).hom.app V).hom.hom v = v := (rfl)

/-- The inverse of `twistInvCompTwistIso` is the identity on vectors. -/
theorem twistInvCompTwistIso_inv_app_hom_hom_apply :
    ((twistInvCompTwistIso hχ).inv.app V).hom.hom v = v := (rfl)

variable {V} {W : SmoothRep.{w} A G}

/-- The bijection `Hom(V ⊗ χ, W) ≃ Hom(V, W ⊗ χ⁻¹)` keeps the underlying linear maps. -/
theorem twistEquiv_toAdjunction_homEquiv_apply_hom_hom_apply (f : (twist χ hχ).obj V ⟶ W) :
    ((twistEquiv χ hχ).toAdjunction.homEquiv V W f).hom.hom v = f.hom.hom v :=
  -- The bijection is the unit, an identity on vectors, followed by the twist of `f`.
  (congrArg (fun k : V ⟶ (twist χ⁻¹ hχ.inv).obj W ↦ k.hom.hom v)
    ((twistEquiv χ hχ).toAdjunction.homEquiv_unit (f := f))).trans
      (twist_map_hom_hom_apply χ⁻¹ hχ.inv f v)

/-- The bijection `Hom(V ⊗ χ⁻¹, W) ≃ Hom(V, W ⊗ χ)` keeps the underlying linear maps. -/
theorem twistEquiv_symm_toAdjunction_homEquiv_apply_hom_hom_apply
    (f : (twist χ⁻¹ hχ.inv).obj V ⟶ W) :
    ((twistEquiv χ hχ).symm.toAdjunction.homEquiv V W f).hom.hom v = f.hom.hom v :=
  -- The bijection is the unit, an identity on vectors, followed by the twist of `f`.
  (congrArg (fun k : V ⟶ (twist χ hχ).obj W ↦ k.hom.hom v)
    ((twistEquiv χ hχ).symm.toAdjunction.homEquiv_unit (f := f))).trans
      (twist_map_hom_hom_apply χ hχ f v)

end TauCeti.SmoothRep
