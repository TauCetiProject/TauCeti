/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Twist

/-!
# Twists and smooth induction

Let `H` be a subgroup of a topological group `G`, let `χ` be a smooth character of `G` with values
in a commutative ring `A`, and let `σ` be a smooth representation of `H`. Then

`Ind_H^G(σ) ⊗ χ ≅ Ind_H^G(σ ⊗ χ|_H)`

by `f ↦ (g ↦ χ(g) f(g))`, naturally in `σ`.

## Main definitions

* `TauCeti.SmoothRep.indCompTwistIso`: the natural isomorphism.

## Main results

* `TauCeti.SmoothRep.indCompTwistIso_hom_app_hom_hom_apply_val_val`,
  `TauCeti.SmoothRep.indCompTwistIso_inv_app_hom_hom_apply_val_val`: the isomorphism multiplies a
  function by `χ`, and its inverse multiplies a function by `χ⁻¹`.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe u v w

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Subgroup G}

/-- Multiplication by a smooth character `χ` of `G` sends smooth vectors of the coinduction of `σ`
to smooth vectors of the coinduction of `σ'`, if `σ' h = χ h • σ h`. -/
private noncomputable def coindMulChar {V : Type*} [AddCommGroup V] [Module A V]
    (σ σ' : Representation A H V) {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    (h : ∀ x v, σ' x v = χ x • σ x v) (f : (σ.coind H.subtype).smoothVectors) :
    (σ'.coind H.subtype).smoothVectors :=
  ⟨⟨fun g ↦ χ g • f.val.val g, mem_coindV.2 fun x g ↦ by
      -- The value at `x * g` is `χ (x * g) • σ x (f g)`.
      have hf := mem_coindV.1 f.val.property x g
      simp only [H.subtype_apply] at hf ⊢
      rw [hf, h, map_mul, mul_comm, mul_smul, Units.smul_def (χ g), Units.smul_def (χ g), map_smul,
        smul_comm]⟩, by
    obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 f.property
    obtain ⟨U', hU'⟩ := isSmoothCharacter_iff_exists_openSubgroup.1 hχ
    refine mem_smoothVectors_iff_exists_openSubgroup.2 ⟨U ⊓ U', fun u hu ↦ ?_⟩
    refine mem_stabilizer.2 (Subtype.ext (funext fun g ↦ ?_))
    have hf : f.val.val (g * u) = f.val.val g :=
      congrArg (fun x ↦ x.val g) (mem_stabilizer.1 (hU hu.1))
    have hχu : χ u = 1 := hU' hu.2
    have hχgu : χ (g * u) = χ g := by rw [map_mul, hχu, mul_one]
    exact congrArg₂ (· • ·) hχgu hf⟩

private theorem coindMulChar_val_val {V : Type*} [AddCommGroup V] [Module A V]
    (σ σ' : Representation A H V) {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    (h : ∀ x v, σ' x v = χ x • σ x v) (f : (σ.coind H.subtype).smoothVectors) (g : G) :
    (coindMulChar σ σ' hχ h f).val.val g = χ g • f.val.val g :=
  rfl

/-- **Smooth induction commutes with twists**: `Ind_H^G(σ) ⊗ χ ≅ Ind_H^G(σ ⊗ χ|_H)` for a smooth
character `χ` of `G`, by multiplication with `χ`. The character `ψ` of `H` is given separately, with
a proof that it is the restriction of `χ`. -/
noncomputable def indCompTwistIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : H →* Aˣ}
    (hψ : IsSmoothCharacter ψ) (h : ∀ x, ψ x = χ x) :
    indFunctor.{u, v, w} A H ⋙ twist χ hχ ≅ twist ψ hψ ⋙ indFunctor.{u, v, w} A H :=
  NatIso.ofComponents
    (fun X ↦
      have h₁ (x : H) (v : X.obj.V) : charTwist ψ X.obj.ρ x v = χ x • X.obj.ρ x v := by
        rw [charTwist_apply_apply, h, Units.smul_def]
      have h₂ (x : H) (v : X.obj.V) :
          X.obj.ρ x v = (χ⁻¹ : G →* Aˣ) x • charTwist ψ X.obj.ρ x v := by
        rw [h₁, inv_apply, inv_smul_smul]
      mkIso
        { toFun := coindMulChar X.obj.ρ (charTwist ψ X.obj.ρ) hχ h₁
          invFun := coindMulChar (charTwist ψ X.obj.ρ) X.obj.ρ hχ.inv h₂
          map_add' f f' := Subtype.ext <| Subtype.ext <| funext fun g ↦ smul_add (χ g) _ _
          map_smul' a f := Subtype.ext <| Subtype.ext <| funext fun g ↦
            smul_comm (χ g) a (f.val.val g)
          left_inv f := Subtype.ext <| Subtype.ext <| funext fun g ↦
            inv_smul_smul (χ g) (f.val.val g)
          right_inv f := Subtype.ext <| Subtype.ext <| funext fun g ↦
            smul_inv_smul (χ g) (f.val.val g) }
        fun x ↦ LinearMap.ext fun f ↦ Subtype.ext <| Subtype.ext <| funext fun g ↦ by
          -- The two sides at `g` are `χ g • χ x • f (g * x)` and `χ (g * x) • f (g * x)`.
          have h₃ := congrArg (fun k : ((indFunctor.{u, v, w} A H).obj X).obj ↦ k.val.val g)
            (twist_obj_obj_ρ_apply χ hχ ((indFunctor.{u, v, w} A H).obj X) x f)
          exact (congrArg (χ g • ·) h₃).trans <| (smul_smul (χ g) (χ x) (f.val.val (g * x))).trans
            (congrArg (· • f.val.val (g * x)) (map_mul χ g x).symm))
    fun {X Y} k ↦ by
      apply ObjectProperty.hom_ext
      apply Rep.hom_ext
      ext f
      refine indFunctor_obj_ext.{u, v, w} fun g ↦ ?_
      -- Both composites send `f` to `g ↦ χ g • k (f g)`.
      have h₀ := congrArg (fun x : ((indFunctor.{u, v, w} A H).obj Y).obj ↦ χ g • x.val.val g)
        (twist_map_hom_hom_apply χ hχ ((indFunctor.{u, v, w} A H).map k) f)
      have h₁ := indFunctor_map_hom_hom_apply_val_val.{u, v, w} k f g
      have h₂ := indFunctor_map_hom_hom_apply_val_val.{u, v, w} ((twist ψ hψ).map k)
        (coindMulChar X.obj.ρ (charTwist ψ X.obj.ρ) hχ
          (fun x v ↦ by rw [charTwist_apply_apply, h, Units.smul_def]) f) g
      have h₃ := twist_map_hom_hom_apply ψ hψ k (χ g • f.val.val g)
      exact (h₀.trans (congrArg (χ g • ·) h₁)).trans
        ((k.hom.hom.toLinearMap.map_smul (χ g : A) (f.val.val g)).symm.trans (h₂.trans h₃).symm)

variable {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : H →* Aˣ} (hψ : IsSmoothCharacter ψ)
  (h : ∀ x, ψ x = χ x)

-- The formulas below are not `@[simp]`, as the evaluation lemmas for `indFunctor`: `simp` first
-- normalizes the functor objects in the types of their left-hand sides.

/-- The isomorphism `Ind_H^G(σ) ⊗ χ ≅ Ind_H^G(σ ⊗ χ|_H)` sends `f` to `g ↦ χ(g) f(g)`. -/
theorem indCompTwistIso_hom_app_hom_hom_apply_val_val (X : SmoothRep.{max v w} A H)
    (f : ((indFunctor.{u, v, w} A H).obj X).obj) (g : G) :
    (((indCompTwistIso.{u, v, w} hχ hψ h).hom.app X).hom.hom f).val.val g = χ g • f.val.val g :=
  (rfl)

/-- The inverse isomorphism `Ind_H^G(σ ⊗ χ|_H) ≅ Ind_H^G(σ) ⊗ χ` sends `f` to
`g ↦ χ(g)⁻¹ f(g)`. -/
theorem indCompTwistIso_inv_app_hom_hom_apply_val_val (X : SmoothRep.{max v w} A H)
    (f : ((indFunctor.{u, v, w} A H).obj ((twist ψ hψ).obj X)).obj) (g : G) :
    (((indCompTwistIso.{u, v, w} hχ hψ h).inv.app X).hom.hom f).val.val g =
      (χ g)⁻¹ • f.val.val g :=
  (rfl)

end TauCeti.SmoothRep
