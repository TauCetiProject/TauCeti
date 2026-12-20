/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Permutation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import TauCeti.RepresentationTheory.Rep.Ihom

/-!
# Cohomology with coefficients in the maps out of a transitive permutation representation

Let a group `G` act transitively on a set `X`, let `x` be a point of `X`, and let `M` be a
representation of `G`. The representation `Hom(k[X], M)` is coinduced from the restriction of `M` to
the stabilizer of `x` (`TauCeti.ihomOfMulActionIsoCoind`). So Shapiro's lemma identifies
`Hⁿ(G, Hom(k[X], M))` with `Hⁿ(Stab x, M)`. This file makes the identification explicit: it is the
map induced by the inclusion of the stabilizer and by the evaluation `F ↦ F [x]`
(`TauCeti.stabilizerEvalHom`). In this form it is natural in the permutation representation.

This is the cohomological form of `TauCeti.groupHomology.ofMulActionTensorStabilizerIso`.

## Main definitions

* `TauCeti.groupCohomology.ihomOfMulActionStabilizerIso`: for a transitive action,
  `Hⁿ(G, Hom(k[X], M)) ≅ Hⁿ(Stab x, M)`.

## Main results

* `TauCeti.groupCohomology.isIso_map_stabilizerEvalHom`: for a transitive action, the map induced by
  the inclusion of the stabilizer and by the evaluation is an isomorphism.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6.
-/

public section

noncomputable section

open CategoryTheory MulAction Rep

namespace TauCeti

universe u

variable {k G : Type u} [CommRing k] [Group G] {X : Type u} [MulAction G X]

namespace groupCohomology

open _root_.groupCohomology

/-- **Shapiro's lemma for the maps out of a transitive permutation representation.** If `G` acts
transitively on `X`, then for every point `x` and every representation `M`, the map
`Hⁿ(G, Hom(k[X], M)) ⟶ Hⁿ(Stab x, M)` induced by the inclusion of the stabilizer and by `F ↦ F [x]`
is an isomorphism. -/
instance isIso_map_stabilizerEvalHom [IsPretransitive G X] (x : X) (M : Rep.{u} k G) (n : ℕ) :
    IsIso (map (stabilizer G x).subtype (stabilizerEvalHom x M) n) := by
  have := isIso_resCoindToHom_stabilizerEvalHom x M
  rw [← map_resCoindToHom_comp_coindIso_hom]
  exact IsIso.comp_isIso' ((functor k G n).map_isIso _) inferInstance

/-- **Shapiro's lemma for the maps out of a transitive permutation representation**, as an
isomorphism `Hⁿ(G, Hom(k[X], M)) ≅ Hⁿ(Stab x, M)`. It is the map induced by the inclusion of the
stabilizer and by `F ↦ F [x]` (`TauCeti.groupCohomology.ihomOfMulActionStabilizerIso_hom`). -/
def ihomOfMulActionStabilizerIso [IsPretransitive G X] (x : X) (M : Rep.{u} k G) (n : ℕ) :
    groupCohomology ((Rep.ihom (Rep.ofMulAction k G X)).obj M) n ≅
      groupCohomology (res (stabilizer G x).subtype M) n :=
  asIso (map (stabilizer G x).subtype (stabilizerEvalHom x M) n)

/-- The isomorphism is the map induced by the inclusion of the stabilizer and by `F ↦ F [x]`. -/
@[simp]
theorem ihomOfMulActionStabilizerIso_hom [IsPretransitive G X] (x : X) (M : Rep.{u} k G) (n : ℕ) :
    (ihomOfMulActionStabilizerIso x M n).hom =
      map (stabilizer G x).subtype (stabilizerEvalHom x M) n :=
  asIso_hom _

/-- **Naturality in the coefficients.** For a morphism `f : M ⟶ N`, the maps
`Hⁿ(G, Hom(k[X], M)) ⟶ Hⁿ(Stab x, M)` and `Hⁿ(G, Hom(k[X], N)) ⟶ Hⁿ(Stab x, N)` commute with the
maps that `f` induces. -/
@[reassoc]
theorem map_ihom_map_comp_map_stabilizerEvalHom (x : X) {M N : Rep.{u} k G} (f : M ⟶ N) (n : ℕ) :
    map (MonoidHom.id G) ((Rep.ihom (Rep.ofMulAction k G X)).map f) n ≫
        map (stabilizer G x).subtype (stabilizerEvalHom x N) n =
      map (stabilizer G x).subtype (stabilizerEvalHom x M) n ≫
        map (MonoidHom.id (stabilizer G x)) (resMap (stabilizer G x).subtype f) n := by
  rw [← map_comp, ← map_comp]
  exact map_congr rfl (LinearMap.ext fun (ℓ : MonoidAlgebra k X →ₗ[k] M) ↦
    (congrArg (stabilizerEvalHom x N).hom (Rep.ihom_map_hom_apply _ f ℓ)).trans <|
      (stabilizerEvalHom_hom_apply x N _).trans
        (congrArg f.hom (stabilizerEvalHom_hom_apply x M ℓ)).symm) n

/-- **Naturality in the permutation representation.** Let `x : X` and `y : Y` be points such that
the stabilizer of `x` lies in that of `y`, and let the morphism
`F : Hom(k[Y], M) ⟶ Hom(k[X], M)` satisfy `(F ℓ) [x] = ℓ [y]`, for instance the precomposition with
a morphism `k[X] ⟶ k[Y]` that sends `[x]` to `[y]`. Then the map induced by `F` followed by
`Hⁿ(G, Hom(k[X], M)) ⟶ Hⁿ(Stab x, M)` is `Hⁿ(G, Hom(k[Y], M)) ⟶ Hⁿ(Stab y, M)` followed by the
restriction to `Stab x`. -/
@[reassoc]
theorem map_comp_map_stabilizerEvalHom {Y : Type u} [MulAction G Y] {M : Rep.{u} k G}
    (F : (Rep.ihom (Rep.ofMulAction k G Y)).obj M ⟶ (Rep.ihom (Rep.ofMulAction k G X)).obj M)
    {x : X} {y : Y}
    (hF : ∀ ℓ : MonoidAlgebra k Y →ₗ[k] M,
      DFunLike.coe (F := MonoidAlgebra k X →ₗ[k] M) (F.hom ℓ) (MonoidAlgebra.single x 1) =
        ℓ (MonoidAlgebra.single y 1))
    (h : stabilizer G x ≤ stabilizer G y) (n : ℕ) :
    map (MonoidHom.id G) F n ≫ map (stabilizer G x).subtype (stabilizerEvalHom x M) n =
      map (stabilizer G y).subtype (stabilizerEvalHom y M) n ≫
        map (Subgroup.inclusion h) (𝟙 (res (stabilizer G x).subtype M)) n := by
  refine (map_comp _ _ _ _ _).symm.trans (Eq.trans ?_ (map_comp _ _ _ _ _))
  exact map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext
    fun (ℓ : MonoidAlgebra k Y →ₗ[k] M) ↦ (stabilizerEvalHom_hom_apply x M (F.hom ℓ)).trans
      ((hF ℓ).trans (stabilizerEvalHom_hom_apply y M ℓ).symm)) n

end groupCohomology

end TauCeti
