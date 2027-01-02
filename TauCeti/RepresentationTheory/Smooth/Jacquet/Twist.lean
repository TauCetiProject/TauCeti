/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
public import TauCeti.RepresentationTheory.Smooth.Twist

/-!
# Twists and the Jacquet functor

Let `N` be a normal subgroup of a topological group `P`, let `φ : M →ₜ* P` be a continuous
homomorphism, and let `χ` be a smooth character of `P` that is trivial on `N`. For a smooth
representation `V` of `P`, the subgroup `N` acts in the same way on `V ⊗ χ` and on `V`. Hence the
Jacquet module of `V ⊗ χ` is the twist of the Jacquet module of `V` by the character `χ ∘ φ` of `M`.

## Main definitions

* `TauCeti.SmoothRep.twistCompJacquetIso`: the natural isomorphism `(V ⊗ χ)_N ≅ V_N ⊗ (χ ∘ φ)`,
  which sends the class of `v` to the class of `v`.

## Main results

* `TauCeti.SmoothRep.twist_obj_jacquetFunctor_obj_ρ_apply_mk`,
  `TauCeti.SmoothRep.twist_map_jacquetFunctor_map_hom_hom_apply_mk`: the action on a twisted Jacquet
  module and the twist of a morphism of Jacquet modules, in terms of representatives.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe w u v v'

variable (A : Type u) [CommRing A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] {N : Subgroup P} [N.Normal]

variable {A}

/-- An element `m` of `M` acts on the twist by `ψ` of a Jacquet module by `ψ m` times its action on
representatives. -/
theorem twist_obj_jacquetFunctor_obj_ρ_apply_mk {ψ : M →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (φ : M →ₜ* P) (V : SmoothRep.{w} A P) (m : M) (v : V.obj) :
    ((twist ψ hψ).obj ((jacquetFunctor A N φ).obj V)).obj.ρ m
        (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      ψ m • Coinvariants.mk (V.obj.ρ.comp N.subtype) (V.obj.ρ (φ m) v) :=
  (twist_obj_obj_ρ_apply ψ hψ ((jacquetFunctor A N φ).obj V) m _).trans <|
    congrArg (ψ m • ·) (jacquetFunctor_obj_obj_ρ_apply_mk N φ V m v)

/-- The Jacquet functor, followed by the twist by `ψ`, sends a morphism `f` to `[v] ↦ [f v]`. -/
theorem twist_map_jacquetFunctor_map_hom_hom_apply_mk {ψ : M →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (φ : M →ₜ* P) {V W : SmoothRep.{w} A P} (f : V ⟶ W) (v : V.obj) :
    ((twist ψ hψ).map ((jacquetFunctor A N φ).map f)).hom.hom
        (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      Coinvariants.mk (W.obj.ρ.comp N.subtype) (f.hom.hom v) :=
  (twist_map_hom_hom_apply ψ hψ ((jacquetFunctor A N φ).map f) _).trans
    (jacquetFunctor_map_hom_hom_apply_mk N φ f v)

/-- **The Jacquet functor commutes with twists**: `(V ⊗ χ)_N ≅ V_N ⊗ (χ ∘ φ)` for a smooth character
`χ` of `P` that is trivial on `N`. The character `ψ` of `M` is given separately, with a proof of
`ψ = χ ∘ φ`. -/
noncomputable def twistCompJacquetIso {χ : P →* Aˣ} (hχ : IsSmoothCharacter χ)
    (hN : ∀ n ∈ N, χ n = 1) (φ : M →ₜ* P) {ψ : M →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (h : ∀ m, ψ m = χ (φ m)) :
    twist.{w} χ hχ ⋙ jacquetFunctor A N φ ≅ jacquetFunctor A N φ ⋙ twist ψ hψ :=
  NatIso.ofComponents
    (fun V ↦ mkIso
      (Submodule.quotEquivOfEq _ _
        (congrArg Coinvariants.ker (charTwist_comp_subtype_of_le_ker χ V.obj.ρ
          fun n hn ↦ MonoidHom.mem_ker.2 (hN n hn))))
      fun m ↦ LinearMap.ext fun x ↦ by
        induction x using Coinvariants.induction_on with | h v => ?_
        -- On the class of `v` both sides are the class of `χ (φ m) • ρ (φ m) v`.
        have h₁ := congrArg (Coinvariants.mk (V.obj.ρ.comp N.subtype))
          (twist_obj_obj_ρ_apply χ hχ V (φ m) v)
        have h₂ := twist_obj_jacquetFunctor_obj_ρ_apply_mk (N := N) hψ φ V m v
        exact (h₁.trans ((Coinvariants.mk (V.obj.ρ.comp N.subtype)).map_smul (χ (φ m) : A)
          (V.obj.ρ (φ m) v))).trans <| (congrArg (· •
            Coinvariants.mk (V.obj.ρ.comp N.subtype) (V.obj.ρ (φ m) v)) (h m).symm).trans h₂.symm)
    fun {V W} f ↦ hom_ext_apply fun x ↦ by
        induction x using Coinvariants.induction_on with | h v => ?_
        -- Both composites send the class of `v` to the class of `f v`.
        have h₁ := congrArg (Coinvariants.mk (W.obj.ρ.comp N.subtype))
          (twist_map_hom_hom_apply χ hχ f v)
        have h₂ := twist_map_jacquetFunctor_map_hom_hom_apply_mk (N := N) hψ φ f v
        exact h₁.trans h₂.symm

variable {χ : P →* Aˣ} (hχ : IsSmoothCharacter χ) (hN : ∀ n ∈ N, χ n = 1) (φ : M →ₜ* P)
  {ψ : M →* Aˣ} (hψ : IsSmoothCharacter ψ) (h : ∀ m, ψ m = χ (φ m))

/-- The isomorphism `(V ⊗ χ)_N ≅ V_N ⊗ (χ ∘ φ)` sends the class of `v` to the class of `v`. -/
theorem twistCompJacquetIso_hom_app_hom_hom_apply_mk (V : SmoothRep.{w} A P) (v : V.obj) :
    ((twistCompJacquetIso hχ hN φ hψ h).hom.app V).hom.hom
        (Coinvariants.mk (((twist χ hχ).obj V).obj.ρ.comp N.subtype) v) =
      Coinvariants.mk (V.obj.ρ.comp N.subtype) v :=
  (rfl)

/-- The inverse isomorphism `V_N ⊗ (χ ∘ φ) ≅ (V ⊗ χ)_N` sends the class of `v` to the class of
`v`. -/
theorem twistCompJacquetIso_inv_app_hom_hom_apply_mk (V : SmoothRep.{w} A P) (v : V.obj) :
    ((twistCompJacquetIso hχ hN φ hψ h).inv.app V).hom.hom
        (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      Coinvariants.mk (((twist χ hχ).obj V).obj.ρ.comp N.subtype) v :=
  (rfl)

end TauCeti.SmoothRep
