/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
public import TauCeti.RepresentationTheory.Induction.Projection

/-!
# Homology of the tensor product with an induced representation

Let `S` be a subgroup of a group `G`, let `X` be a representation of `S`, and let `M` be a
representation of `G`. The projection formula `Ind_S^G (X ⊗ Res M) ≅ Ind_S^G X ⊗ M` and Shapiro's
lemma identify `Hₙ(G, Ind_S^G X ⊗ M)` with `Hₙ(S, X ⊗ Res M)`. This file makes the identification
explicit: its inverse is the map induced by the inclusion of `S` and by `x ⊗ m ↦ ⟦1 ⊗ x⟧ ⊗ m`
(`TauCeti.indTensorUnitHom`).

For the representation `X = k_χ` of a character `χ` of `S`, this computes the homology of the
monomial representation `Ind_S^G k_χ` with coefficients in `M`.

## Main definitions and results

* `TauCeti.groupHomology.indTensorIso`: the isomorphism
  `Hₙ(G, Ind_S^G X ⊗ M) ≅ Hₙ(S, X ⊗ Res M)`.
* `TauCeti.groupHomology.isIso_map_indTensorUnitHom`: the explicit map is an isomorphism.
* `TauCeti.groupHomology.map_tensorHom_comp_map_indTensorUnitHom`: it is natural in `X` and `M`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

universe u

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

end TauCeti.groupHomology
