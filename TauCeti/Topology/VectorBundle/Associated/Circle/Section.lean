/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.FiberInclusion
public import TauCeti.Topology.FiberBundle.Associated.Map
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character

/-!
# Lines of characters pulled back to an associated bundle

Let `P → B` be a principal `G`-bundle, let `X` be a space with a continuous action of `G`, and let
`π : P ×_G X → B` be the associated bundle with fibre `X`, for instance a Borel construction. For a
continuous character `χ : G → U(1)` the line `P ×_χ ℂ` over `B` has the first Chern class
`c₁(P ×_χ ℂ) ∈ H²(B; ℤ)` (`TauCeti.PrincipalBundle.characterFirstChernClass`). This file gives a
criterion for its pullback along `π` to vanish.

Suppose that `X` carries a continuous map `s : X → U(1)` of weight `χ`, that is
`s (g • x) = χ(g) s(x)`. Viewed in `ℂ`, `s` is a `G`-equivariant map from `X` to the line of `χ`
that never vanishes, so it induces the map `[p, x] ↦ [p, s x]` from `P ×_G X` to `P ×_χ ℂ`
(`TauCeti.AssociatedBundle.totalSpaceMap`), a nowhere-vanishing section of the pullback
`π^* (P ×_χ ℂ)`. Hence that pullback has Euler class zero, and by naturality

`π^* c₁(P ×_χ ℂ) = 0` in `H²(P ×_G X; ℤ)`

(`TauCeti.PrincipalBundle.singularCohomologyMap_projHom_characterFirstChernClass_eq_zero`).

The basic source of such maps is a homogeneous space. If `χ` is trivial on a subgroup `H` of `G`,
then `gH ↦ χ(g)` is a well-defined continuous map `G ⧸ H → U(1)` of weight `χ`, and it composes with
every continuous `G`-equivariant map `f : X → G ⧸ H`
(`singularCohomologyMap_projHom_characterFirstChernClass_eq_zero_of_quotient`, in the namespace
`TauCeti.PrincipalBundle`). This applies to the orbit `G ⧸ H` itself, with `f` the identity, and
to a tube `G ×_H V` around an orbit with stabilizer `H`, through its projection to `G ⧸ H`. So on
the equivariant cohomology of such a space, multiplication by the class `c₁(P ×_χ ℂ)` of the base
is zero, since `π^* c₁(P ×_χ ℂ) ⌣ a = 0` for every class `a` of `P ×_G X`. For a torus acting on a
manifold this is the reason why the part of the equivariant cohomology carried by orbits with
stabilizer `H` is torsion over the cohomology of the classifying space: it is killed by every
weight trivial on `H`. That is the starting point of the localization theorem for torus actions,
which inverts such weights. For the trivial subgroup `H` every character qualifies, consistent with
the equivariant cohomology of a free orbit being that of a point.

## Main results

In the namespace `TauCeti.PrincipalBundle`:

* `singularCohomologyMap_projHom_characterFirstChernClass_eq_zero`: a continuous circle-valued map
  of weight `χ` on `X` kills the pullback of `c₁(P ×_χ ℂ)` to `P ×_G X`.
* `singularCohomologyMap_projHom_characterFirstChernClass_eq_zero_of_quotient`: the same for a
  space with a continuous equivariant map to `G ⧸ H`, when `χ` is trivial on `H`.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3 (the equivariant cohomology of an orbit `T ⧸ H` is killed by the weights trivial on `H`).
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.PrincipalBundle

variable {G : Type} [Group G] [TopologicalSpace G] {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **A circle-valued map of weight `χ` kills the line of `χ` on the associated bundle.** Let `P`
be a principal `G`-bundle over `B`, let `X` carry a continuous action of `G`, and let
`s : X → U(1)` be continuous with `s (g • x) = χ(g) s(x)` for a continuous character `χ`. Then the
first Chern class of the line `P ×_χ ℂ` pulls back to zero along the projection
`P ×_G X → B`. -/
theorem singularCohomologyMap_projHom_characterFirstChernClass_eq_zero (χ : G →ₜ* Circle)
    {s : X → Circle} (hs : Continuous s) (hsχ : ∀ (g : G) (x : X), s (g • x) = χ g * s x) :
    TopCat.singularCohomologyMap (AssociatedBundle.projHom G P X) 2
      (characterFirstChernClass P χ) = 0 := by
  -- The map `s`, read in the line of `χ`, is equivariant and nowhere zero.
  let φ : X →[G] CharacterLine χ :=
    { toFun x := (CharacterLine.toComplex χ).symm (s x)
      map_smul' g x := (CharacterLine.toComplex χ).injective <| by
        rw [CharacterLine.toComplex_smul, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply, hsχ, Circle.coe_mul, Circle.smul_def,
          smul_eq_mul, id] }
  let f : C(TotalSpace X (AssociatedBundle G P X), B) :=
    ⟨TotalSpace.proj, FiberBundle.continuous_proj X (AssociatedBundle G P X)⟩
  rw [characterFirstChernClass_def, lineFirstChernClass_def]
  refine (complexEulerClass_pullback (CharacterLine χ)
    (AssociatedBundle G P (CharacterLine χ)) (CharacterLine.finrank_eq_one χ) f).symm.trans ?_
  -- The induced map `[p, x] ↦ [p, s x]` is a nowhere-vanishing section of the pulled back line.
  refine complexEulerClass_eq_zero_of_forall_ne_zero _ _ _
    (s := fun v ↦ AssociatedBundle.map φ v.snd) ?_ fun v ↦ ?_
  · refine Pullback.continuous_iff.2 ⟨continuous_id,
      (AssociatedBundle.continuous_totalSpaceMap φ ((CharacterLine.toComplex χ).symm.continuous.comp
        (continuous_subtypeVal.comp hs))).congr fun ⟨b, w⟩ ↦ ?_⟩
    rw [Pullback.lift_mk]
    exact AssociatedBundle.totalSpaceMap_mk' φ w
  · obtain ⟨p, x, hx⟩ := AssociatedBundle.exists_mk v.snd
    -- The fibre of the pulled back line at `v` is the fibre of `P ×_χ ℂ` at `v.proj`, with the same
    -- zero; `change` states the goal there, where the class lemmas apply.
    change AssociatedBundle.map φ v.snd ≠ 0
    rw [← hx, AssociatedBundle.map_mk, ← AssociatedBundle.mk_zero (G := G) p,
      (AssociatedBundle.mk_bijective p).injective.ne_iff]
    exact (CharacterLine.toComplex χ).symm.toLinearEquiv.map_ne_zero_iff.2
      (Circle.coe_ne_zero (s x))

/-- **An equivariant map to a homogeneous space kills the lines of the characters trivial on its
stabilizer.** Let `P` be a principal `G`-bundle over `B`, let `H` be a subgroup of `G`, and let
`X` carry a continuous action of `G` with a continuous equivariant map `f : X → G ⧸ H`, such as the
orbit `G ⧸ H` itself or a tube `G ×_H V` around an orbit with stabilizer `H`. Then for every
continuous character `χ` trivial on `H`, the first Chern class of the line `P ×_χ ℂ` pulls back to
zero along the projection `P ×_G X → B`. -/
theorem singularCohomologyMap_projHom_characterFirstChernClass_eq_zero_of_quotient
    (χ : G →ₜ* Circle) {H : Subgroup G} (hχ : ∀ h ∈ H, χ h = 1) {f : X → G ⧸ H}
    (hf : Continuous f) (hfG : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    TopCat.singularCohomologyMap (AssociatedBundle.projHom G P X) 2
      (characterFirstChernClass P χ) = 0 := by
  -- The character descends to the map `gH ↦ χ g` on `G ⧸ H`, of weight `χ`.
  have hlift : ∀ a b : G, QuotientGroup.leftRel H a b → χ a = χ b := fun a b hab ↦ by
    rw [← mul_inv_cancel_left a b, map_mul, hχ _ (QuotientGroup.leftRel_apply.1 hab), mul_one]
  let s : G ⧸ H → Circle := fun q ↦ Quotient.liftOn' q (fun a ↦ χ a) hlift
  have hs : Continuous s := (map_continuous χ).quotient_liftOn' hlift
  refine singularCohomologyMap_projHom_characterFirstChernClass_eq_zero P χ (hs.comp hf)
    fun g x ↦ ?_
  simp only [Function.comp_apply, hfG]
  induction f x using QuotientGroup.induction_on with
  | H a => exact map_mul χ g a

end TauCeti.PrincipalBundle
