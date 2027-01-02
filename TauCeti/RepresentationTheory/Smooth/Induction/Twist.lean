/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Twist
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.RepresentationTheory.Coinduced.CharacterTwist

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

/-- Restrict the coinduction twist to smooth vectors. -/
private noncomputable def indCompTwistIsoApp {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    {ψ : H →* Aˣ} (hψ : IsSmoothCharacter ψ) (h : ∀ x, ψ x = χ x)
    (X : SmoothRep.{max v w} A H) :
    (indFunctor.{u, v, w} A H ⋙ twist χ hχ).obj X ≅
      (twist ψ hψ ⋙ indFunctor.{u, v, w} A H).obj X := by
  have hres : ψ = χ.comp H.subtype := MonoidHom.ext h
  subst ψ
  let σ := X.obj.ρ.coind H.subtype
  let e := X.obj.ρ.charTwistCoindEquiv H.subtype χ
  let e' := (charTwistToRepresentationEquiv χ σ.smoothVectors).trans <|
    e.ofSubrepresentations _ ((charTwist (χ.comp H.subtype) X.obj.ρ).coind H.subtype).smoothVectors
      (by
        rw [toSubmodule_subrepresentationCharTwistOrderIso_symm]
        exact Submodule.map_equiv_eq_iff.mpr fun _ ↦
          (e.toIntertwiningMap.mem_smoothVectors_apply_iff (EquivLike.injective e)).trans
            (hχ.mem_smoothVectors_charTwist_iff σ))
  exact mkIso e'.toLinearEquiv e'.isIntertwining'

private theorem indCompTwistIsoApp_hom_apply {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ)
    {ψ : H →* Aˣ} (hψ : IsSmoothCharacter ψ) (h : ∀ x, ψ x = χ x)
    (X : SmoothRep.{max v w} A H) (f : ((indFunctor.{u, v, w} A H).obj X).obj) (g : G) :
    ((indCompTwistIsoApp.{u, v, w} hχ hψ h X).hom.hom.hom f).val.val g = χ g • f.val.val g := by
  have hres : ψ = χ.comp H.subtype := MonoidHom.ext h
  subst ψ
  unfold indCompTwistIsoApp
  erw [mkIso_hom_hom_hom_apply]
  simp [Units.smul_def]

/-- **Smooth induction commutes with twists**: `Ind_H^G(σ) ⊗ χ ≅ Ind_H^G(σ ⊗ χ|_H)` for a smooth
character `χ` of `G`, by multiplication with `χ`. The character `ψ` of `H` is given separately, with
a proof that it is the restriction of `χ`. -/
noncomputable def indCompTwistIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : H →* Aˣ}
    (hψ : IsSmoothCharacter ψ) (h : ∀ x, ψ x = χ x) :
    indFunctor.{u, v, w} A H ⋙ twist χ hχ ≅ twist ψ hψ ⋙ indFunctor.{u, v, w} A H :=
  NatIso.ofComponents (indCompTwistIsoApp.{u, v, w} hχ hψ h)
    fun {X Y} k ↦ hom_ext_apply fun f ↦ by
      refine indFunctor_obj_ext.{u, v, w} fun g ↦ ?_
      -- Both composites send f to the function with value χ(g) • k(f(g)).
      let f' := (indCompTwistIsoApp.{u, v, w} hχ hψ h X).hom.hom.hom f
      trans (χ g : A) • k.hom.hom (f.val.val g)
      · refine (indCompTwistIsoApp_hom_apply.{u, v, w} hχ hψ h Y
          (((twist χ hχ).map ((indFunctor.{u, v, w} A H).map k)).hom.hom f) g).trans ?_
        apply congrArg (χ g • ·)
        exact (congrArg (fun x : ((indFunctor.{u, v, w} A H).obj Y).obj ↦ x.val.val g)
          (twist_map_hom_hom_apply χ hχ ((indFunctor.{u, v, w} A H).map k) f)).trans
            (indFunctor_map_hom_hom_apply_val_val.{u, v, w} k f g)
      · symm
        refine (indFunctor_map_hom_hom_apply_val_val.{u, v, w} ((twist ψ hψ).map k) f' g).trans ?_
        refine (twist_map_hom_hom_apply ψ hψ k (f'.val.val g)).trans ?_
        exact (congrArg k.hom.hom (indCompTwistIsoApp_hom_apply.{u, v, w} hχ hψ h X f g)).trans
          (k.hom.hom.toLinearMap.map_smul (χ g : A) (f.val.val g))

variable {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) {ψ : H →* Aˣ} (hψ : IsSmoothCharacter ψ)
  (h : ∀ x, ψ x = χ x)

-- The formulas below are not `@[simp]`, as the evaluation lemmas for `indFunctor`: `simp` first
-- normalizes the functor objects in the types of their left-hand sides.

/-- The isomorphism `Ind_H^G(σ) ⊗ χ ≅ Ind_H^G(σ ⊗ χ|_H)` sends `f` to `g ↦ χ(g) f(g)`. -/
theorem indCompTwistIso_hom_app_hom_hom_apply_val_val (X : SmoothRep.{max v w} A H)
    (f : ((indFunctor.{u, v, w} A H).obj X).obj) (g : G) :
    (((indCompTwistIso.{u, v, w} hχ hψ h).hom.app X).hom.hom f).val.val g = χ g • f.val.val g :=
  indCompTwistIsoApp_hom_apply hχ hψ h X f g

/-- The inverse isomorphism `Ind_H^G(σ ⊗ χ|_H) ≅ Ind_H^G(σ) ⊗ χ` sends `f` to
`g ↦ χ(g)⁻¹ f(g)`. -/
theorem indCompTwistIso_inv_app_hom_hom_apply_val_val (X : SmoothRep.{max v w} A H)
    (f : ((indFunctor.{u, v, w} A H).obj ((twist ψ hψ).obj X)).obj) (g : G) :
    (((indCompTwistIso.{u, v, w} hχ hψ h).inv.app X).hom.hom f).val.val g =
      (χ g)⁻¹ • f.val.val g := by
  let I := indCompTwistIso.{u, v, w} hχ hψ h
  have h₁ := indCompTwistIso_hom_app_hom_hom_apply_val_val.{u, v, w} hχ hψ h X
    ((I.inv.app X).hom.hom f) g
  have h₂ : (I.hom.app X).hom.hom ((I.inv.app X).hom.hom f) = f :=
    congrArg (fun ξ ↦ ξ.hom.hom f) (I.inv_hom_id_app X)
  exact eq_inv_smul_iff.2 (h₁.symm.trans (congrArg (fun x ↦ x.val.val g) h₂))

end TauCeti.SmoothRep
