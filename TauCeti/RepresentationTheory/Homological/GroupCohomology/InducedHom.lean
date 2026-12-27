/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro.Basic
public import TauCeti.RepresentationTheory.Induction.IndHom

/-!
# Cohomology of the maps out of an induced representation

Let `S` be a subgroup of a group `G`, let `X` be a representation of `S`, and let `M` be a
representation of `G`. The isomorphism `Hom(Ind_S^G X, M) ≅ Coind_S^G Hom(X, Res M)` and Shapiro's
lemma identify `Hⁿ(G, Hom(Ind_S^G X, M))` with `Hⁿ(S, Hom(X, Res M))`. This file makes the
identification explicit: it is the map induced by the inclusion of `S` and by
`F ↦ (x ↦ F ⟦1 ⊗ x⟧)` (`MonoidHom.indHomEval`).

This is the cohomological form of `TauCeti.groupHomology.indTensorIso`.

## Main definitions and results

* `TauCeti.groupCohomology.ihomIndIso`: the isomorphism
  `Hⁿ(G, Hom(Ind_S^G X, M)) ≅ Hⁿ(S, Hom(X, Res M))`.
* `TauCeti.groupCohomology.isIso_map_indHomEval`: the explicit map is an isomorphism.
* `TauCeti.groupCohomology.map_ihom_map_comp_map_indHomEval`: it is natural in `M`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6.
-/

public section

noncomputable section

open CategoryTheory Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) (X : Rep.{u} k S) (M : Rep.{u} k G)

/-- **Shapiro's lemma for the maps out of an induced representation.** The map
`Hⁿ(G, Hom(Ind_S^G X, M)) ⟶ Hⁿ(S, Hom(X, Res M))` induced by the inclusion of `S` and by
`F ↦ (x ↦ F ⟦1 ⊗ x⟧)` is an isomorphism. -/
instance isIso_map_indHomEval (n : ℕ) : IsIso (map S.subtype (S.subtype.indHomEval X M) n) := by
  rw [← map_resCoindToHom_comp_coindIso_hom, MonoidHom.resCoindToHom_indHomEval]
  exact IsIso.comp_isIso' ((functor k G n).map_isIso (S.subtype.indHomCoindIso X M).hom)
    inferInstance

/-- **Shapiro's lemma for the maps out of an induced representation**, as an isomorphism
`Hⁿ(G, Hom(Ind_S^G X, M)) ≅ Hⁿ(S, Hom(X, Res M))`. It is the map induced by the inclusion of `S`
and by `F ↦ (x ↦ F ⟦1 ⊗ x⟧)` (`TauCeti.groupCohomology.ihomIndIso_hom`). -/
def ihomIndIso (n : ℕ) :
    groupCohomology ((Rep.ihom (ind S.subtype X)).obj M) n ≅
      groupCohomology ((Rep.ihom X).obj (res S.subtype M)) n :=
  asIso (map S.subtype (S.subtype.indHomEval X M) n)

/-- The isomorphism is the map induced by the inclusion of `S` and by `F ↦ (x ↦ F ⟦1 ⊗ x⟧)`. -/
@[simp]
theorem ihomIndIso_hom (n : ℕ) :
    (ihomIndIso S X M n).hom = map S.subtype (S.subtype.indHomEval X M) n :=
  asIso_hom _

variable {M}

/-- The map `Hⁿ(G, Hom(Ind_S^G X, M)) ⟶ Hⁿ(S, Hom(X, Res M))` is natural in `M`. -/
@[reassoc]
theorem map_ihom_map_comp_map_indHomEval {M' : Rep.{u} k G} (g : M ⟶ M') (n : ℕ) :
    map (MonoidHom.id G) ((Rep.ihom (ind S.subtype X)).map g) n ≫
        map S.subtype (S.subtype.indHomEval X M') n =
      map S.subtype (S.subtype.indHomEval X M) n ≫
        map (MonoidHom.id S) ((Rep.ihom X).map ((resFunctor S.subtype).map g)) n := by
  rw [← map_comp, ← map_comp]
  refine map_congr rfl ?_ n
  refine LinearMap.ext fun (F : Representation.IndV S.subtype X.ρ →ₗ[k] M) ↦
    LinearMap.ext fun (x : X) ↦ ?_
  -- By definition, `(Rep.ihom A).map g` sends a linear map `F` to `g ∘ F`.
  change DFunLike.coe (F := X →ₗ[k] M')
      ((S.subtype.indHomEval X M').hom (g.hom.toLinearMap ∘ₗ F)) x =
    g.hom (DFunLike.coe (F := X →ₗ[k] M) ((S.subtype.indHomEval X M).hom F) x)
  rw [MonoidHom.indHomEval_hom_apply, MonoidHom.indHomEval_hom_apply, LinearMap.comp_apply]
  simp

end TauCeti.groupCohomology
