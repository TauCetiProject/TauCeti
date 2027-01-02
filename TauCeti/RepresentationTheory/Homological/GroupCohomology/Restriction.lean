/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prime Agent
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import TauCeti.RepresentationTheory.Rep.Ihom

/-!
# Transitivity of restriction in group cohomology

Restriction along a tower of subgroups `K ≤ H ≤ G` is transitive: restriction of `Hⁿ⁺¹(G, M)` to
`H` and then to `K.subgroupOf H` is restriction to `K`, once `K.subgroupOf H` is identified with `K`
by the change-of-group map along `Subgroup.subgroupOfEquivOfLe hKH`. This lets the cohomology of a
small subgroup be computed in stages through an intermediate subgroup; it is what makes Tate
restriction in positive degrees (`TauCeti.TateCohomology.posRes`) functorial along a tower of
layers of a class formation.

The change-of-group map is unavoidable, because `Rep.res` does not compose: for `K ≤ H ≤ G` the
composite `Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M)` and the single restriction
`Rep.res K.subtype M` are representations of groups with different carrier types
(`↥(K.subgroupOf H)` and `↥K`), so the two cannot even be compared as representations. The
comparison morphism between them is built from
`Subgroup.subtype_comp_subgroupOfEquivOfLe` and `Rep.isIntertwiningMap_res_res`.

A subgroup `T` of `H` can also be regarded as the subgroup `T.map H.subtype` of `G`. The two groups
are isomorphic, and this gives an isomorphism between their cohomology groups, which identifies the
restriction from `G` in two steps with the restriction in one step.

With coefficients in an internal Hom, restriction along `f : H →* G` followed by the identification
`Res(f)(Homₖ(A, M)) ≅ Homₖ(Res(f)(A), Res(f)(M))` of `MonoidHom.ihomPrecomp` is transitive too.

## Main definitions

* `TauCeti.groupCohomology.resMapSubtypeIso`: the cohomology of a subgroup `T` of `H ≤ G` is the
  same whether `T` is regarded as a subgroup of `H` or of `G`.

## Main results

* `TauCeti.groupCohomology.map_subgroupOf_trans`: restriction along a tower of subgroups is
  transitive, in every degree `n` for `n : ℕ`.
* `TauCeti.groupCohomology.map_ihomPrecomp_comp_map_ihomPrecomp`: restriction with coefficients in
  an internal Hom is transitive along two group homomorphisms.
* `TauCeti.groupCohomology.map_id_ihomPrecomp`: it is the identity along the identity.
* `TauCeti.groupCohomology.map_pre_comp_ihom_map_comp_map_ihomPrecomp`: it is natural in both
  representations.
* `TauCeti.groupCohomology.map_subtype_comp_resMapSubtypeIso_hom`: under `resMapSubtypeIso`,
  restriction to `H` and then to `T` is restriction to `T.map H.subtype`.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter IV, §6 and Chapter XIV, §4.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter I, §5 for the composition law of the maps induced on cohomology by homomorphisms, and
  Chapter III, §9 for the dual transitivity of the transfer in group homology
  (`TauCeti.groupHomology.transfer_trans`).
* Formally: Mathlib's `groupCohomology.map` and its composition law `groupCohomology.map_comp`, of
  `Mathlib/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean`, of which this is
  the case of two inclusions composed with a change of group; and Tau Ceti's
  `Rep.isIntertwiningMap_res_res`, of
  `TauCeti/RepresentationTheory/Rep/ChangeOfGroup.lean`, which is what makes the two restrictions
  of `M` agree along `Subgroup.subgroupOfEquivOfLe`.
-/

public noncomputable section

universe u

open CategoryTheory Rep Representation

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {R G : Type u} [CommRing R] [Group G] (M : Rep.{u} R G)

/-- **Restriction along a tower of subgroups is transitive**: for `K ≤ H ≤ G` and `n : ℕ`, the map
`Hⁿ(G, M) ⟶ Hⁿ(H, Res_H M)` along `H.subtype` followed by the map along
`(K.subgroupOf H).subtype` and then the change-of-group map along
`Subgroup.subgroupOfEquivOfLe hKH` is restriction `Hⁿ(G, M) ⟶ Hⁿ(K, Res_K M)` along
`K.subtype`. Here `K.subgroupOf H`, which is `K` viewed as a subgroup of `H`, is identified with
`K` by `Subgroup.subgroupOfEquivOfLe hKH`, under which the two restrictions of `M` agree
(`Rep.isIntertwiningMap_res_res`). -/
@[reassoc]
theorem map_subgroupOf_trans {K H : Subgroup G} (hKH : K ≤ H) (n : ℕ) :
    map H.subtype (𝟙 (Rep.res H.subtype M)) n ≫
      map (K.subgroupOf H).subtype
        (𝟙 (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))) n ≫
      map (A := Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))
        (B := Rep.res K.subtype M) ((Subgroup.subgroupOfEquivOfLe hKH).symm)
        (Rep.isIntertwiningMap_res_res M
          (Subgroup.subtype_comp_subgroupOfEquivOfLe hKH)).ofRes n =
    map K.subtype (𝟙 (Rep.res K.subtype M)) n := by
  have h₁ := map_comp (A := M) (B := Rep.res H.subtype M)
      (C := Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))
      (f := H.subtype) (g := (K.subgroupOf H).subtype)
      (φ := 𝟙 (Rep.res H.subtype M))
      (ψ := 𝟙 (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))) n
  have h₃ := map_comp (A := M)
      (B := Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M)) (C := Rep.res K.subtype M)
      (f := H.subtype.comp (K.subgroupOf H).subtype)
      (g := (Subgroup.subgroupOfEquivOfLe hKH).symm)
      (φ := (Rep.resFunctor (K.subgroupOf H).subtype).map (𝟙 (Rep.res H.subtype M)))
      (ψ := (Rep.isIntertwiningMap_res_res M
        (Subgroup.subtype_comp_subgroupOfEquivOfLe hKH)).ofRes) n
  rw [← Category.assoc, h₁.symm]
  have h₁' :
      map (H.subtype.comp (K.subgroupOf H).subtype)
          ((Rep.resFunctor (K.subgroupOf H).subtype).map (𝟙 (Rep.res H.subtype M))) n =
        map (H.subtype.comp (K.subgroupOf H).subtype)
          ((Rep.resFunctor (K.subgroupOf H).subtype).map (𝟙 (Rep.res H.subtype M)) ≫
            𝟙 (Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M))) n :=
    map_congr rfl (by ext x; simp) n
  rw [h₁'.symm, h₃.symm]
  have hg : (H.subtype.comp (K.subgroupOf H).subtype).comp
      (Subgroup.subgroupOfEquivOfLe hKH).symm = K.subtype := by
    rw [← Subgroup.subtype_comp_subgroupOfEquivOfLe hKH]
    ext x
    simp
  exact map_congr hg (by ext x; simp) n

section MapSubtype

variable {H : Subgroup G} (T : Subgroup H) (n : ℕ)

/-- For a subgroup `T` of a subgroup `H` of `G`, the cohomology of `T` with values in a
representation of `G` does not depend on whether `T` is regarded as a subgroup of `H` or of `G`. -/
def resMapSubtypeIso :
    groupCohomology (Rep.res T.subtype (Rep.res H.subtype M)) n ≅
      groupCohomology (Rep.res (T.map H.subtype).subtype M) n :=
  mapIso (T.equivMapOfInjective H.subtype H.subtype_injective) (LinearEquiv.refl R M)
    (fun t ↦ by ext x; simp) n

/-- `resMapSubtypeIso` is the isomorphism `groupCohomology.mapIso` along the isomorphism of `T` with
its image in `G` and the identity of `M`. -/
theorem resMapSubtypeIso_def :
    resMapSubtypeIso M T n =
      mapIso (B := Rep.res T.subtype (Rep.res H.subtype M))
        (A := Rep.res (T.map H.subtype).subtype M)
        (T.equivMapOfInjective H.subtype H.subtype_injective) (LinearEquiv.refl R M)
        (fun t ↦ by ext x; simp) n :=
  (rfl)

/-- **Restriction in two steps**: under `resMapSubtypeIso`, restriction from `G` to `H` and then to
a subgroup `T` of `H` is restriction to the image of `T` in `G`. -/
@[reassoc (attr := simp)]
theorem map_subtype_comp_resMapSubtypeIso_hom :
    map H.subtype (𝟙 (Rep.res H.subtype M)) n ≫
        map T.subtype (𝟙 (Rep.res T.subtype (Rep.res H.subtype M))) n ≫
          (resMapSubtypeIso M T n).hom =
      map (T.map H.subtype).subtype (𝟙 (Rep.res (T.map H.subtype).subtype M)) n := by
  rw [resMapSubtypeIso_def, mapIso_hom, ← Category.assoc, ← map_comp, ← map_comp]
  refine map_congr (MonoidHom.ext fun x ↦ ?_) (by ext x; simp) n
  obtain ⟨t, rfl⟩ := (T.equivMapOfInjective H.subtype H.subtype_injective).surjective x
  simp

/-- `resMapSubtypeIso` is natural in the representation. -/
@[reassoc]
theorem map_comp_resMapSubtypeIso_hom {M N : Rep.{u} R G} (φ : M ⟶ N) :
    map (MonoidHom.id T) ((Rep.resFunctor T.subtype).map ((Rep.resFunctor H.subtype).map φ)) n ≫
        (resMapSubtypeIso N T n).hom =
      (resMapSubtypeIso M T n).hom ≫
        map (MonoidHom.id (T.map H.subtype))
          ((Rep.resFunctor (T.map H.subtype).subtype).map φ) n := by
  rw [resMapSubtypeIso_def, resMapSubtypeIso_def, mapIso_hom, mapIso_hom, ← map_comp, ← map_comp]
  exact map_congr rfl (by ext x; simp) n

end MapSubtype

section Ihom

variable {H K : Type u} [Group H] [Group K] (f : K →* H) (g : H →* G) (A : Rep.{u} R G) (n : ℕ)

/-- **Restriction with coefficients in an internal Hom is transitive.** The map
`Hⁿ(G, Homₖ(A, M)) ⟶ Hⁿ(H, Homₖ(Res A, Res M))` along `g : H →* G`, followed by the corresponding
map along `f : K →* H`, is the map along `g.comp f`. -/
@[reassoc]
theorem map_ihomPrecomp_comp_map_ihomPrecomp :
    map g (g.ihomPrecomp (𝟙 (Rep.res g A)) M) n ≫
        map f (f.ihomPrecomp (𝟙 (Rep.res f (Rep.res g A))) (Rep.res g M)) n =
      map (g.comp f) ((g.comp f).ihomPrecomp (𝟙 (Rep.res (g.comp f) A)) M) n := by
  refine (map_comp _ _ _ _ n).symm.trans (map_congr rfl ?_ n)
  -- The composite of the two identities is the identity, by definition of restriction.
  exact congrArg (fun φ ↦ φ.hom.toLinearMap) ((f.ihomPrecomp_comp g (𝟙 _) (𝟙 _) M).symm.trans rfl)

/-- `map_ihomPrecomp_comp_map_ihomPrecomp` on classes. -/
theorem _root_.groupCohomology.map_ihomPrecomp_map_ihomPrecomp_apply
    (x : groupCohomology ((ihom A).obj M) n) :
    map f (f.ihomPrecomp (𝟙 (Rep.res f (Rep.res g A))) (Rep.res g M)) n
        (map g (g.ihomPrecomp (𝟙 (Rep.res g A)) M) n x) =
      map (g.comp f) ((g.comp f).ihomPrecomp (𝟙 (Rep.res (g.comp f) A)) M) n x :=
  ConcreteCategory.congr_hom (map_ihomPrecomp_comp_map_ihomPrecomp M f g A n) x

/-- Restriction along the identity, with coefficients in an internal Hom, is the identity. -/
theorem map_id_ihomPrecomp :
    map (MonoidHom.id G) ((MonoidHom.id G).ihomPrecomp (𝟙 (Rep.res (MonoidHom.id G) A)) M) n =
      𝟙 (groupCohomology ((ihom A).obj M) n) :=
  (map_congr rfl (congrArg (fun φ ↦ φ.hom.toLinearMap) (MonoidHom.ihomPrecomp_id A M)) n).trans
    (map_id n)

/-- **Restriction with coefficients in an internal Hom is natural in both representations.** For
`φ : B ⟶ A` and `ψ : M ⟶ M'`, the map that `ℓ ↦ ψ ∘ ℓ ∘ φ` induces on `Hⁿ(G, -)`, followed by
restriction along `g : H →* G`, is restriction followed by the map for the restrictions of `φ`
and `ψ`. -/
@[reassoc]
theorem map_pre_comp_ihom_map_comp_map_ihomPrecomp {A B M M' : Rep.{u} R G} (φ : B ⟶ A)
    (ψ : M ⟶ M') :
    map (MonoidHom.id G) ((MonoidalClosed.pre φ).app M ≫ (ihom B).map ψ) n ≫
        map g (g.ihomPrecomp (𝟙 (Rep.res g B)) M') n =
      map g (g.ihomPrecomp (𝟙 (Rep.res g A)) M) n ≫
        map (MonoidHom.id H) ((MonoidalClosed.pre ((resFunctor g).map φ)).app (Rep.res g M) ≫
          (ihom (Rep.res g B)).map ((resFunctor g).map ψ)) n := by
  let χ : Rep.res (MonoidHom.id G) ((ihom A).obj M) ⟶ (ihom B).obj M' :=
    (MonoidalClosed.pre φ).app M ≫ (ihom B).map ψ
  let χ' : Rep.res (MonoidHom.id H) ((ihom (Rep.res g A)).obj (Rep.res g M)) ⟶
      (ihom (Rep.res g B)).obj (Rep.res g M') :=
    (MonoidalClosed.pre ((resFunctor g).map φ)).app (Rep.res g M) ≫
      (ihom (Rep.res g B)).map ((resFunctor g).map ψ)
  refine (map_comp (MonoidHom.id G) g χ (g.ihomPrecomp (𝟙 (Rep.res g B)) M') n).symm.trans
    (.trans ?_ (map_comp g (MonoidHom.id H) (g.ihomPrecomp (𝟙 (Rep.res g A)) M) χ' n))
  -- `(MonoidHom.id G).comp g` and `g.comp (MonoidHom.id H)` are both `g`, by definition.
  exact map_congr (f := (MonoidHom.id G).comp g) (g := g.comp (MonoidHom.id H))
    (φ := (resFunctor g).map χ ≫ g.ihomPrecomp (𝟙 (Rep.res g B)) M')
    (ψ := (resFunctor (MonoidHom.id H)).map (g.ihomPrecomp (𝟙 (Rep.res g A)) M) ≫ χ') rfl
    (congrArg (fun t ↦ t.hom.toLinearMap) (g.map_pre_app_comp_ihom_map_comp_ihomPrecomp φ ψ)) n

/-- `map_pre_comp_ihom_map_comp_map_ihomPrecomp` on classes. -/
theorem _root_.groupCohomology.map_ihomPrecomp_map_pre_comp_ihom_map_apply
    {A B M M' : Rep.{u} R G} (φ : B ⟶ A) (ψ : M ⟶ M') (x : groupCohomology ((ihom A).obj M) n) :
    map g (g.ihomPrecomp (𝟙 (Rep.res g B)) M') n
        (map (MonoidHom.id G) ((MonoidalClosed.pre φ).app M ≫ (ihom B).map ψ) n x) =
      map (MonoidHom.id H) ((MonoidalClosed.pre ((resFunctor g).map φ)).app (Rep.res g M) ≫
          (ihom (Rep.res g B)).map ((resFunctor g).map ψ)) n
        (map g (g.ihomPrecomp (𝟙 (Rep.res g A)) M) n x) :=
  ConcreteCategory.congr_hom (map_pre_comp_ihom_map_comp_map_ihomPrecomp g n φ ψ) x

end Ihom

end TauCeti.groupCohomology
