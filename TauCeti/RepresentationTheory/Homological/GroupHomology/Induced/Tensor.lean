/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
public import TauCeti.RepresentationTheory.Induction.Projection
public import TauCeti.RepresentationTheory.Induction.TrivialSubgroup
import TauCeti.CategoryTheory.ObjectProperty.Retract
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Basic

/-!
# Homology of the tensor product with an induced representation

Let `S` be a subgroup of a group `G`, let `X` be a representation of `S`, and let `M` be a
representation of `G`. The projection formula `Ind_S^G (X ⊗ Res M) ≅ Ind_S^G X ⊗ M` and Shapiro's
lemma identify `Hₙ(G, Ind_S^G X ⊗ M)` with `Hₙ(S, X ⊗ Res M)`. This file makes the identification
explicit: its inverse is the map induced by the inclusion of `S` and by `x ⊗ m ↦ ⟦1 ⊗ x⟧ ⊗ m`
(`TauCeti.indTensorUnitHom`).

For the representation `X = k_χ` of a character `χ` of `S`, this computes the homology of the
monomial representation `Ind_S^G k_χ` with coefficients in `M`.

For the trivial subgroup, the projection formula says that the tensor product of any representation
with one induced from the trivial subgroup is again induced from the trivial subgroup. Hence, for a
normal subgroup `N` and a projective representation `P`, the coinvariants `(A ⊗ P)_N` are acyclic
for the homology of `G ⧸ N`, whatever `A` is.

## Main definitions and results

* `TauCeti.groupHomology.indTensorIso`: the isomorphism
  `Hₙ(G, Ind_S^G X ⊗ M) ≅ Hₙ(S, X ⊗ Res M)`.
* `TauCeti.groupHomology.isIso_map_indTensorUnitHom`: the explicit map is an isomorphism.
* `TauCeti.groupHomology.map_tensorHom_comp_map_indTensorUnitHom`: it is natural in `X` and `M`.
* `Rep.tensorIndBotIso`: `A ⊗ Ind_⊥^G X` is induced from the trivial subgroup.
* `TauCeti.groupHomology.isZero_quotientToCoinvariants_tensor_succ`: `(A ⊗ P)_N` is acyclic over
  `G ⧸ N` for `P` projective.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Rep

universe u

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-- The tensor product of a representation `A` of `G` with a representation induced from the trivial
subgroup is induced from the trivial subgroup: `A ⊗ Ind_⊥^G X ≅ Ind_⊥^G (X ⊗ A)`, where `X ⊗ A` is
the tensor product of the underlying modules. -/
def tensorIndBotIso (A : Rep.{u} k G) (X : Type u) [AddCommGroup X] [Module k X] :
    A ⊗ indBot k G X ≅
      indBot k G (trivial k (⊥ : Subgroup G) X ⊗ res (⊥ : Subgroup G).subtype A).V :=
  β_ _ _ ≪≫
    (TauCeti.indProjection (⊥ : Subgroup G).subtype (trivial k (⊥ : Subgroup G) X) A).symm ≪≫
    (indFunctor k (⊥ : Subgroup G).subtype).mapIso
      -- Every representation of the trivial group is trivial.
      (mkIso <| .mk (LinearEquiv.refl k _) fun s ↦ by
        obtain rfl : s = 1 := Subsingleton.elim s 1
        ext; simp)

end Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) (X : Rep.{u} k S) (M : Rep.{u} k G)

/-- **Shapiro's lemma for the tensor product with an induced representation.** The map
`Hₙ(S, X ⊗ Res M) ⟶ Hₙ(G, Ind_S^G X ⊗ M)` induced by the inclusion of `S` and by
`x ⊗ m ↦ ⟦1 ⊗ x⟧ ⊗ m` is an isomorphism. -/
instance isIso_map_indTensorUnitHom (n : ℕ) :
    IsIso (map S.subtype (indTensorUnitHom S.subtype X M) n) := by
  rw [← unit_comp_resMap_indProjection_hom, ← indIso_inv_comp_map]
  exact IsIso.comp_isIso' inferInstance
    ((functor k G n).map_isIso (indProjection S.subtype X M).hom)

/-- **Shapiro's lemma for the tensor product with an induced representation**, as an isomorphism
`Hₙ(G, Ind_S^G X ⊗ M) ≅ Hₙ(S, X ⊗ Res M)`. Its inverse is the map induced by the inclusion of `S`
and by `x ⊗ m ↦ ⟦1 ⊗ x⟧ ⊗ m` (`TauCeti.groupHomology.indTensorIso_inv`). -/
def indTensorIso (n : ℕ) :
    groupHomology (ind S.subtype X ⊗ M) n ≅ groupHomology (X ⊗ res S.subtype M) n :=
  (asIso (map S.subtype (indTensorUnitHom S.subtype X M) n)).symm

/-- The inverse of the isomorphism is the map induced by the inclusion of `S` and by
`x ⊗ m ↦ ⟦1 ⊗ x⟧ ⊗ m`. -/
@[simp]
theorem indTensorIso_inv (n : ℕ) :
    (indTensorIso S X M n).inv = map S.subtype (indTensorUnitHom S.subtype X M) n := by
  rw [indTensorIso, Iso.symm_inv, asIso_hom]

variable {X M}

/-- The map `Hₙ(S, X ⊗ Res M) ⟶ Hₙ(G, Ind_S^G X ⊗ M)` is natural in `X` and in `M`. -/
@[reassoc]
theorem map_tensorHom_comp_map_indTensorUnitHom {X' : Rep.{u} k S} (f : X ⟶ X') {M' : Rep.{u} k G}
    (g : M ⟶ M') (n : ℕ) :
    map (MonoidHom.id S) (f ⊗ₘ (resFunctor S.subtype).map g) n ≫
        map S.subtype (indTensorUnitHom S.subtype X' M') n =
      map S.subtype (indTensorUnitHom S.subtype X M) n ≫
        map (MonoidHom.id G) ((indFunctor k S.subtype).map f ⊗ₘ g) n := by
  rw [← map_comp, ← map_comp]
  exact map_congr rfl
    (congrArg (·.hom.toLinearMap) (tensorHom_comp_indTensorUnitHom S.subtype f g)) n

/-- **Acyclicity of `(A ⊗ P)_N`.** Let `N` be a normal subgroup of `G`, `A` a representation of `G`
and `P` a projective one. Then the representation `(A ⊗ P)_N` of `G ⧸ N` has no homology in positive
degrees. -/
theorem isZero_quotientToCoinvariants_tensor_succ (N : Subgroup G) [N.Normal] (A P : Rep.{u} k G)
    [Projective P] (n : ℕ) :
    IsZero (groupHomology ((A ⊗ P).quotientToCoinvariants N) (n + 1)) := by
  -- `P` is a retract of `Ind_⊥^G P`, and `A ⊗ Ind_⊥^G P` is induced from the trivial subgroup.
  let F := quotientToCoinvariantsFunctor k N ⋙ functor k (G ⧸ N) (n + 1)
  have r : Retract P (indBot k G P.V) := .mk _ _ (Projective.factorThru_comp (𝟙 P) (indBotCounit P))
  exact ObjectProperty.prop_of_retract IsZero (r.map (tensorLeft A ⋙ F))
    ((isZero_quotientToCoinvariants_indBot_succ N _ n).of_iso (F.mapIso (tensorIndBotIso A P.V)))

end TauCeti.groupHomology
