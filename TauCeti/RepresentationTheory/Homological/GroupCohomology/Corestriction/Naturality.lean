/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Naturality of operators built from corestriction

Let `S` be a subgroup of finite index in a group `G`, let `A` be a `G`-representation and `M'` a
representation of a group `G'`. A homomorphism `f : S →* G'` and a compatible coefficient map
`ψ : Res_f M' ⟶ Res_S A` define an operator `Hⁿ(G', M') ⟶ Hⁿ(G, A)` in every degree: pullback along
the pair `(f, ψ)`, followed by corestriction from `S` to `G`. Restriction from `G'`, corestriction,
and the maps attached to double cosets all have this form.

## Main results

* `TauCeti.groupCohomology.map_comp_corestriction_comp_map`: these operators commute with the maps
  induced by homomorphisms `P →* G` and `P' →* G'`, when `P` meets every coset of `S`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §9.
-/

public section

open CategoryTheory Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G G' P P' : Type u} [CommRing k] [Group G] [Group G'] [Group P] [Group P']
  {S : Subgroup G} [S.FiniteIndex] {SP : Subgroup P} [SP.FiniteIndex]
  {α : P →* G} {α' : P' →* G'} {f : S →* G'} {g : SP →* P'}

/-- **Pullback to a finite-index subgroup followed by corestriction is natural in the group.** A
homomorphism `f : S →* G'` from a finite-index subgroup `S ≤ G` and a coefficient map
`ψ : Res_f M' ⟶ Res_S A` define the operator `cor_S ∘ (f, ψ)^* : Hⁿ(G', M') ⟶ Hⁿ(G, A)`. Let
`α : P →* G` and `α' : P' →* G'` be homomorphisms with coefficient maps `χ` and `χ'`, let
`SP = α⁻¹(S)`, and suppose that `P → G ⧸ S` is surjective. If `g : SP →* P'` satisfies
`f ∘ α = α' ∘ g` on `SP` and `ψP` satisfies `ψP ∘ χ' = χ ∘ ψ`, then

`(α, χ)^* ∘ cor_S ∘ (f, ψ)^* = cor_{SP} ∘ (g, ψP)^* ∘ (α', χ')^* : Hⁿ(G', M') ⟶ Hⁿ(P, B)`.

For `f` conjugation by an element, these operators are the double-coset maps
(`TauCeti.groupCohomology.doubleCosetTerm`). -/
@[reassoc]
theorem map_comp_corestriction_comp_map (hSP : ∀ x, x ∈ SP ↔ α x ∈ S)
    (hsurj : Function.Surjective fun x : P ↦ (α x : G ⧸ S))
    (hfg : ∀ (x : SP) (y : S), (y : G) = α x → f y = α' (g x))
    {A : Rep.{u} k G} {B : Rep.{u} k P} {M' : Rep.{u} k G'} {N' : Rep.{u} k P'}
    (χ : res α A ⟶ B) (χ' : res α' M' ⟶ N') (ψ : res f M' ⟶ res S.subtype A)
    (ψP : res g N' ⟶ res SP.subtype B)
    (hψ : ψP.hom.toLinearMap ∘ₗ χ'.hom.toLinearMap = χ.hom.toLinearMap ∘ₗ ψ.hom.toLinearMap)
    (n : ℕ) :
    (map f ψ n ≫ corestriction S A n) ≫ map α χ n =
      map α' χ' n ≫ map g ψP n ≫ corestriction SP B n := by
  let β : SP →* S := (α.comp SP.subtype).codRestrict S fun x ↦ (hSP x).1 x.property
  have hβ : α.comp SP.subtype = S.subtype.comp β := MonoidHom.ext fun _ ↦ rfl
  let χS : res β (res S.subtype A) ⟶ res SP.subtype B :=
    (Rep.isIntertwiningMap_res_res A hβ).toRes ≫ (resFunctor SP.subtype).map χ
  -- The linear map of `χS` is the composite of the identity and that of `χ`.
  have hχS : χS.hom.toLinearMap = χ.hom.toLinearMap :=
    LinearMap.ext fun x ↦ congrArg χ.hom <| LinearMap.congr_fun
      (Representation.IsIntertwiningMap.toRes_hom_toLinearMap
        (Rep.isIntertwiningMap_res_res A hβ)) x
  rw [Category.assoc, ← map_comp_corestriction_of_surjective_quotient (S' := SP) (f' := β)
    (fun _ ↦ rfl) (fun x ↦ (hSP x).2) hsurj χ χS hχS n, ← Category.assoc, ← Category.assoc,
    ← map_comp, ← map_comp]
  refine congrArg (· ≫ _) (map_congr (MonoidHom.ext fun x ↦ hfg x (β x) rfl) ?_ n)
  -- The linear maps of the two composites are `χ ∘ ψ` and `ψP ∘ χ'`.
  refine LinearMap.ext fun x ↦ Eq.trans ?_ (LinearMap.congr_fun hψ x).symm
  exact LinearMap.congr_fun hχS (ψ.hom x)

end TauCeti.groupCohomology
