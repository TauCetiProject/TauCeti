/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.BarMap
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Basic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Naturality

/-!
# Functoriality of group hyperhomology

Let `f : G →* H` be a group homomorphism, `C` a chain complex of representations of `G` and `D` one
of `H`, and let `φ : C ⟶ res f D` be a chain map to the restriction of `D` along `f`. The pair
`(f, φ)` induces a map `H_n(G; C) ⟶ H_n(H; D)` of group hyperhomology
(`MonoidHom.groupHyperhomologyMap`), from the map of bicomplexes
`(C_p ⊗ P_q(G))_G ⟶ (D_p ⊗ P_q(H))_H` which is the change-of-group map on the bar coinvariants of
each column. For a fixed group `G`, group hyperhomology is a functor of the complex of coefficients
(`HomologicalComplex.groupHyperhomologyFunctor`), and its maps are the case `f = MonoidHom.id G` of
the preceding construction (`MonoidHom.groupHyperhomologyMap_id`).

A quasi-isomorphism of complexes of representations of `G` induces isomorphisms on group
hyperhomology (`HomologicalComplex.isIso_groupHyperhomologyFunctor_map`), since tensor
coinvariants with the terms of the bar resolution are exact. For representations placed in degree
`0`, the induced map is Mathlib's map `groupHomology.map`
(`Rep.groupHyperhomologySingleIso_hom_naturality`).

## Main definitions

* `MonoidHom.groupHyperhomologyBicomplexMap`: the induced map of bicomplexes.
* `HomologicalComplex.groupHyperhomologyFunctor`: group hyperhomology of a fixed group, as a functor
  of the complex of coefficients.
* `MonoidHom.groupHyperhomologyMap`: the induced map of group hyperhomology.

## Main results

* `MonoidHom.groupHyperhomologyMap_id`, `MonoidHom.groupHyperhomologyMap_comp`:
  compatibility with identities and composites.
* `MonoidHom.homologyMap_groupHyperhomologyBicomplexMap_f`: on the homology of a column, the induced
  map of bicomplexes is `groupHomology.map`.
* `HomologicalComplex.homologyMap_groupHyperhomologyBicomplex_d`: on the homology of the columns,
  the differential of the bicomplex is the map of group homology induced by that of `C`.
* `HomologicalComplex.isIso_groupHyperhomologyFunctor_map`: invariance under quasi-isomorphisms.
* `Rep.groupHyperhomologySingleIso_hom_naturality`: comparison with `groupHomology.map`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Sections III.8 and VII.5.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]

namespace HomologicalComplex

variable (k G) in
/-- The bicomplex `(C_p ⊗ P_q)_G` computing the group hyperhomology of `C`, as a functor of `C`. -/
abbrev groupHyperhomologyBicomplexFunctor : ChainComplex (Rep.{u} k G) ℕ ⥤
    HomologicalComplex₂ (ModuleCat.{u} k) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (Rep.coinvariantsTensor k G).mapBifunctorHomologicalComplex _ _ ⋙
    (evaluation _ _).obj (Rep.barComplex k G)

/-- On the column `p`, the map of bicomplexes induced by a chain map `φ` is the map of tensor
coinvariants induced by `φ.f p`. -/
lemma groupHyperhomologyBicomplexFunctor_map_f {C C' : ChainComplex (Rep.{u} k G) ℕ} (φ : C ⟶ C')
    (p : ℕ) :
    ((groupHyperhomologyBicomplexFunctor k G).map φ).f p =
      (C.groupHyperhomologyBicomplexXIso p).hom ≫
        (Rep.barComplex k G).coinvariantsTensorFunctor.map (φ.f p) ≫
          (C'.groupHyperhomologyBicomplexXIso p).inv := by
  ext q : 1
  simp

variable {C C' : ChainComplex (Rep.{u} k G) ℕ}

/-- The map of total complexes of the bicomplexes `(C_p ⊗ P_q)_G` induced by a chain map `φ` is the
map induced by `φ` and the identity of the bar resolution. -/
lemma total_map_groupHyperhomologyBicomplexFunctor_map (φ : C ⟶ C') :
    HomologicalComplex₂.total.map ((groupHyperhomologyBicomplexFunctor k G).map φ)
        (ComplexShape.down ℕ) =
      mapBifunctorMap φ (𝟙 (Rep.barComplex k G)) (Rep.coinvariantsTensor k G)
        (ComplexShape.down ℕ) := by
  rw [mapBifunctorMap, CategoryTheory.Functor.map_id, Category.comp_id, Functor.comp_map,
    evaluation_obj_map]

variable (k G) in
/-- Group hyperhomology `H_n(G; C)`, as a functor of the complex `C` of representations of `G`. -/
@[expose, implicit_reducible]
def groupHyperhomologyFunctor (n : ℕ) : ChainComplex (Rep.{u} k G) ℕ ⥤ ModuleCat.{u} k :=
  ((Rep.coinvariantsTensor k G).map₂HomologicalComplex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ)).flip.obj (Rep.barComplex k G) ⋙ homologyFunctor _ _ n

/-- The value of the hyperhomology functor on `C` is the group hyperhomology `H_n(G; C)`. -/
@[simp]
lemma groupHyperhomologyFunctor_obj (C : ChainComplex (Rep.{u} k G) ℕ) (n : ℕ) :
    (groupHyperhomologyFunctor k G n).obj C = C.groupHyperhomology n :=
  rfl

/-- The map of group hyperhomology induced by a chain map `φ` is induced by the map of total
complexes given by `φ` and the identity of the bar resolution. -/
lemma groupHyperhomologyFunctor_map (φ : C ⟶ C') (n : ℕ) :
    (groupHyperhomologyFunctor k G n).map φ =
      homologyMap (mapBifunctorMap φ (𝟙 (Rep.barComplex k G)) (Rep.coinvariantsTensor k G)
        (ComplexShape.down ℕ)) n :=
  (rfl)

/-- **Group hyperhomology is invariant under quasi-isomorphisms** of complexes of representations:
tensor coinvariants with the terms of the bar resolution are exact. -/
instance isIso_groupHyperhomologyFunctor_map (φ : C ⟶ C') [QuasiIso φ] (n : ℕ) :
    IsIso ((groupHyperhomologyFunctor k G n).map φ) := by
  have h : QuasiIso (HomologicalComplex₂.total.map
      ((groupHyperhomologyBicomplexFunctor k G).map φ) (ComplexShape.down ℕ)) := by
    refine HomologicalComplex₂.quasiIso_total_map_of_rows _ fun q ↦ ?_
    have : Projective ((Rep.barComplex k G).X q) := (Rep.barResolution k G).projective q
    -- The row `q` is by definition the image of `φ` under the functor `(- ⊗ P_q)_G`, which
    -- preserves homology since `P_q` is projective.
    exact inferInstanceAs (QuasiIso ((((Rep.coinvariantsTensor k G).flip.obj
      ((Rep.barComplex k G).X q)).mapHomologicalComplex _).map φ))
  rw [groupHyperhomologyFunctor_map, ← total_map_groupHyperhomologyBicomplexFunctor_map]
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 (h.quasiIsoAt n)

/-- The identification of the homology of the column `p` of the bicomplex computing group
hyperhomology with the group homology of `C_p` is natural for the differentials of `C`. -/
@[reassoc]
lemma homologyMap_groupHyperhomologyBicomplex_d (C : ChainComplex (Rep.{u} k G) ℕ)
    (p p' q : ℕ) :
    homologyMap (C.groupHyperhomologyBicomplex.d p p') q ≫
        (C.groupHyperhomologyBicomplexColumnHomologyIso p' q).hom =
      (C.groupHyperhomologyBicomplexColumnHomologyIso p q).hom ≫
        groupHomology.map (MonoidHom.id G) (C.d p p') q := by
  have h : (groupHomology.inhomogeneousChainsIso (C.X p)).inv ≫
      groupHomology.chainsMap (MonoidHom.id G) (C.d p p') =
        (Rep.barComplex k G).coinvariantsTensorFunctor.map (C.d p p') ≫
          (groupHomology.inhomogeneousChainsIso (C.X p')).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact TauCeti.groupHomology.inhomogeneousChainsIso_hom_naturality (C.d p p')
  rw [groupHomology.map]
  simp only [groupHyperhomologyBicomplexColumnHomologyIso_hom, groupHyperhomologyBicomplex_d,
    ← homologyMap_comp, Category.assoc, Iso.inv_hom_id_assoc, h]

end HomologicalComplex

namespace MonoidHom

open HomologicalComplex

variable {C C' : ChainComplex (Rep.{u} k G) ℕ} {D D' : ChainComplex (Rep.{u} k H) ℕ}
  {E : ChainComplex (Rep.{u} k K) ℕ}

/-- The map of bicomplexes `(C_p ⊗ P_q(G))_G ⟶ (D_p ⊗ P_q(H))_H` induced by a group homomorphism
`f : G →* H` and a chain map `φ : C ⟶ res f D`: on the column `p` it is the change-of-group map
`MonoidHom.barCoinvariantsMap` on bar coinvariants. -/
def groupHyperhomologyBicomplexMap (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) :
    C.groupHyperhomologyBicomplex ⟶ D.groupHyperhomologyBicomplex where
  f p := (C.groupHyperhomologyBicomplexXIso p).hom ≫ f.barCoinvariantsMap (φ.f p) ≫
    (D.groupHyperhomologyBicomplexXIso p).inv
  comm' p p' _ := by
    simp only [groupHyperhomologyBicomplex_d, Category.assoc, Iso.inv_hom_id_assoc,
      coinvariantsTensorFunctor_map_comp_barCoinvariantsMap_assoc,
      barCoinvariantsMap_comp_coinvariantsTensorFunctor_map_assoc, ← φ.comm,
      Functor.mapHomologicalComplex_obj_d]

/-- On the column `p`, the induced map of bicomplexes is the change-of-group map on bar
coinvariants. -/
@[simp]
lemma groupHyperhomologyBicomplexMap_f (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (p : ℕ) :
    (f.groupHyperhomologyBicomplexMap φ).f p =
      (C.groupHyperhomologyBicomplexXIso p).hom ≫ f.barCoinvariantsMap (φ.f p) ≫
        (D.groupHyperhomologyBicomplexXIso p).inv :=
  (rfl)

/-- On the homology of the column `p`, the induced map of bicomplexes is the map
`H_q(G, C_p) ⟶ H_q(H, D_p)` of group homology induced by `f` and `φ.f p`. -/
@[reassoc]
lemma homologyMap_groupHyperhomologyBicomplexMap_f (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (p q : ℕ) :
    homologyMap ((f.groupHyperhomologyBicomplexMap φ).f p) q ≫
        (D.groupHyperhomologyBicomplexColumnHomologyIso p q).hom =
      (C.groupHyperhomologyBicomplexColumnHomologyIso p q).hom ≫
        groupHomology.map f (φ.f p) q := by
  rw [groupHomology.map]
  simp only [groupHyperhomologyBicomplexColumnHomologyIso_hom, ← homologyMap_comp,
    groupHyperhomologyBicomplexMap_f, Category.assoc, Iso.inv_hom_id_assoc]
  rw [f.barCoinvariantsMap_inhomogeneousChainsIso_inv]

/-- Along the identity homomorphism, the induced map of bicomplexes is the functorial one. -/
lemma groupHyperhomologyBicomplexMap_id (φ : C ⟶ C') :
    (MonoidHom.id G).groupHyperhomologyBicomplexMap φ =
      (groupHyperhomologyBicomplexFunctor k G).map φ :=
  hom_ext _ _ fun p ↦ by
    rw [groupHyperhomologyBicomplexFunctor_map_f,
      ← barCoinvariantsMap_id_eq_coinvariantsTensorFunctor_map]
    exact groupHyperhomologyBicomplexMap_f (MonoidHom.id G) φ p

/-- The map of bicomplexes induced by a composite is the composite of the induced maps. -/
lemma groupHyperhomologyBicomplexMap_comp (f : G →* H) (g : H →* K)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D)
    (ψ : D ⟶ ((Rep.resFunctor g).mapHomologicalComplex _).obj E) :
    (g.comp f).groupHyperhomologyBicomplexMap (D := E)
        (φ ≫ ((Rep.resFunctor f).mapHomologicalComplex _).map ψ) =
      f.groupHyperhomologyBicomplexMap φ ≫ g.groupHyperhomologyBicomplexMap ψ :=
  hom_ext _ _ fun p ↦ by
    simp only [comp_f, groupHyperhomologyBicomplexMap_f, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← reassoc_of% barCoinvariantsMap_comp f g (φ.f p) (ψ.f p)]
    exact groupHyperhomologyBicomplexMap_f (D := E) (g.comp f) _ p

/-! ### The induced maps of hyperhomology -/

/-- The map `H_n(G; C) ⟶ H_n(H; D)` of group hyperhomology induced by a group homomorphism
`f : G →* H` and a chain map `φ : C ⟶ res f D`. -/
def groupHyperhomologyMap (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (n : ℕ) :
    C.groupHyperhomology n ⟶ D.groupHyperhomology n :=
  homologyMap (HomologicalComplex₂.total.map (f.groupHyperhomologyBicomplexMap φ)
    (ComplexShape.down ℕ)) n

/-- The change-of-group map of group hyperhomology is induced by the map of total complexes of the
bicomplexes `(C_p ⊗ P_q)_G`. -/
lemma groupHyperhomologyMap_def (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (n : ℕ) :
    f.groupHyperhomologyMap φ n =
      homologyMap (HomologicalComplex₂.total.map (f.groupHyperhomologyBicomplexMap φ)
        (ComplexShape.down ℕ)) n :=
  (rfl)

/-- Along the identity homomorphism, the change-of-group map is the functorial map of group
hyperhomology. -/
lemma groupHyperhomologyMap_id (φ : C ⟶ C') (n : ℕ) :
    (MonoidHom.id G).groupHyperhomologyMap φ n = (groupHyperhomologyFunctor k G n).map φ := by
  rw [groupHyperhomologyFunctor_map, ← total_map_groupHyperhomologyBicomplexFunctor_map,
    ← groupHyperhomologyBicomplexMap_id]
  exact groupHyperhomologyMap_def (MonoidHom.id G) φ n

/-- The change-of-group map of a composite is the composite of the change-of-group maps. -/
lemma groupHyperhomologyMap_comp (f : G →* H) (g : H →* K)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D)
    (ψ : D ⟶ ((Rep.resFunctor g).mapHomologicalComplex _).obj E) (n : ℕ) :
    (g.comp f).groupHyperhomologyMap (D := E)
        (φ ≫ ((Rep.resFunctor f).mapHomologicalComplex _).map ψ) n =
      f.groupHyperhomologyMap φ n ≫ g.groupHyperhomologyMap ψ n := by
  refine (congrArg (fun χ ↦ homologyMap (HomologicalComplex₂.total.map χ (ComplexShape.down ℕ)) n)
    (groupHyperhomologyBicomplexMap_comp f g φ ψ)).trans ?_
  rw [HomologicalComplex₂.total.map_comp]
  exact homologyMap_comp _ _ n

/-- The change-of-group map is natural in the complex of representations of the source group. -/
@[reassoc]
lemma groupHyperhomologyFunctor_map_comp_groupHyperhomologyMap (f : G →* H) (a : C' ⟶ C)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (n : ℕ) :
    (groupHyperhomologyFunctor k G n).map a ≫ f.groupHyperhomologyMap φ n =
      f.groupHyperhomologyMap (a ≫ φ) n := by
  rw [← groupHyperhomologyMap_id]
  exact (groupHyperhomologyMap_comp (MonoidHom.id G) f a φ n).symm

/-- The change-of-group map is natural in the complex of representations of the target group. -/
@[reassoc]
lemma groupHyperhomologyMap_comp_groupHyperhomologyFunctor_map (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (b : D ⟶ D') (n : ℕ) :
    f.groupHyperhomologyMap φ n ≫ (groupHyperhomologyFunctor k H n).map b =
      f.groupHyperhomologyMap (φ ≫ ((Rep.resFunctor f).mapHomologicalComplex _).map b) n := by
  rw [← groupHyperhomologyMap_id]
  exact (groupHyperhomologyMap_comp f (MonoidHom.id H) φ b n).symm

end MonoidHom

namespace Rep

open HomologicalComplex

variable {A : Rep.{u} k G} {B : Rep.{u} k H}

/-- **Change of groups for a single representation.** For representations `A` of `G` and `B` of `H`
placed in degree `0`, the map of group hyperhomology induced by `f : G →* H` and `φ : A ⟶ res f B`
is the map `groupHomology.map f φ` of group homology. -/
@[reassoc]
lemma groupHyperhomologySingleIso_hom_naturality (f : G →* H) (φ : A ⟶ res f B) (n : ℕ) :
    f.groupHyperhomologyMap ((single _ (ComplexShape.down ℕ) 0).map φ ≫
          (singleMapHomologicalComplex (resFunctor f) _ 0).inv.app B) n ≫
        (groupHyperhomologySingleIso B n).hom =
      (groupHyperhomologySingleIso A n).hom ≫ groupHomology.map f φ n := by
  have h : HomologicalComplex₂.total.map (f.groupHyperhomologyBicomplexMap
        ((single _ (ComplexShape.down ℕ) 0).map φ ≫
          (singleMapHomologicalComplex (resFunctor f) _ 0).inv.app B)) (ComplexShape.down ℕ) ≫
      groupHyperhomologySingleToInhomogeneousChains B =
      groupHyperhomologySingleToInhomogeneousChains A ≫ groupHomology.chainsMap f φ := by
    rw [groupHyperhomologySingleToInhomogeneousChains_def,
      groupHyperhomologySingleToInhomogeneousChains_def,
      HomologicalComplex₂.total_map_totalAugmentation, HomologicalComplex₂.totalAugmentation_comp]
    congr 1
    have hφ : ((single _ (ComplexShape.down ℕ) 0).map φ ≫
          (singleMapHomologicalComplex (resFunctor f) _ 0).inv.app B).f 0 ≫
        (resFunctor f).map (singleObjXSelf (ComplexShape.down ℕ) 0 B).hom =
        (singleObjXSelf (ComplexShape.down ℕ) 0 A).hom ≫ φ := by
      have hB : resMap f (𝟙 B) = 𝟙 (res f B) := (resFunctor f).map_id B
      simp [hB]
    simp only [MonoidHom.groupHyperhomologyBicomplexMap_f, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidHom.barCoinvariantsMap_inhomogeneousChainsIso_inv,
      MonoidHom.barCoinvariantsMap_comp_coinvariantsTensorFunctor_map_assoc, hφ,
      MonoidHom.coinvariantsTensorFunctor_map_comp_barCoinvariantsMap_assoc]
  rw [groupHyperhomologySingleIso_hom, groupHyperhomologySingleIso_hom,
    MonoidHom.groupHyperhomologyMap_def]
  have hn := congrArg (homologyMap · n) h
  simp only [homologyMap_comp] at hn ⊢
  exact hn

end Rep
