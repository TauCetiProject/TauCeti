/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.BarMap
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Basic

/-!
# Functoriality of group hyperhomology

Let `f : G →* H` be a group homomorphism, `C` a chain complex of representations of `G` and `D` one
of `H`, and let `φ : C ⟶ res f D` be a chain map to the restriction of `D` along `f`. The pair
`(f, φ)` induces a map `H_n(G; C) ⟶ H_n(H; D)` of group hyperhomology
(`HomologicalComplex.groupHyperhomologyMap`), from the map of bicomplexes
`(C_p ⊗ P_q(G))_G ⟶ (D_p ⊗ P_q(H))_H` which is the change-of-group map on the bar coinvariants of
each column. For a fixed group `G`, group hyperhomology is a functor of the complex of coefficients
(`HomologicalComplex.groupHyperhomologyFunctor`), and its maps are the case `f = MonoidHom.id G` of
the preceding construction (`HomologicalComplex.groupHyperhomologyMap_id`).

A quasi-isomorphism of complexes of representations of `G` induces isomorphisms on group
hyperhomology (`HomologicalComplex.isIso_groupHyperhomologyFunctor_map`), since tensor
coinvariants with the terms of the bar resolution are exact. For representations placed in degree
`0`, the induced map is Mathlib's map `groupHomology.map`
(`Rep.groupHyperhomologySingleIso_hom_naturality`).

## Main definitions

* `HomologicalComplex.groupHyperhomologyBicomplexMap`: the induced map of bicomplexes.
* `HomologicalComplex.groupHyperhomologyFunctor`: group hyperhomology of a fixed group, as a functor
  of the complex of coefficients.
* `HomologicalComplex.groupHyperhomologyMap`: the induced map of group hyperhomology.

## Main results

* `HomologicalComplex.groupHyperhomologyMap_id`, `HomologicalComplex.groupHyperhomologyMap_comp`:
  compatibility with identities and composites.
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

/-- The horizontal differential of the bicomplex computing group hyperhomology is induced by the
differential of the complex of coefficients. -/
lemma groupHyperhomologyBicomplex_d (C : ChainComplex (Rep.{u} k G) ℕ) (p p' : ℕ) :
    C.groupHyperhomologyBicomplex.d p p' =
      (C.groupHyperhomologyBicomplexXIso p).hom ≫
        (Rep.barComplex k G).coinvariantsTensorFunctor.map (C.d p p') ≫
          (C.groupHyperhomologyBicomplexXIso p').inv := by
  ext q : 1
  simp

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
      MonoidHom.coinvariantsTensorFunctor_map_comp_barCoinvariantsMap_assoc,
      MonoidHom.barCoinvariantsMap_comp_coinvariantsTensorFunctor_map_assoc, ← φ.comm,
      Functor.mapHomologicalComplex_obj_d]

/-- On the column `p`, the induced map of bicomplexes is the change-of-group map on bar
coinvariants. -/
@[simp]
lemma groupHyperhomologyBicomplexMap_f (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (p : ℕ) :
    (groupHyperhomologyBicomplexMap f φ).f p =
      (C.groupHyperhomologyBicomplexXIso p).hom ≫ f.barCoinvariantsMap (φ.f p) ≫
        (D.groupHyperhomologyBicomplexXIso p).inv :=
  (rfl)

/-- Along the identity homomorphism, the induced map of bicomplexes is the functorial one. -/
lemma groupHyperhomologyBicomplexMap_id (φ : C ⟶ C') :
    groupHyperhomologyBicomplexMap (MonoidHom.id G) φ =
      (groupHyperhomologyBicomplexFunctor k G).map φ :=
  hom_ext _ _ fun p ↦ by
    rw [groupHyperhomologyBicomplexFunctor_map_f, ← MonoidHom.barCoinvariantsMap_id_left]
    exact groupHyperhomologyBicomplexMap_f (MonoidHom.id G) φ p

/-- The map of bicomplexes induced by a composite is the composite of the induced maps. -/
lemma groupHyperhomologyBicomplexMap_comp (f : G →* H) (g : H →* K)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D)
    (ψ : D ⟶ ((Rep.resFunctor g).mapHomologicalComplex _).obj E) :
    groupHyperhomologyBicomplexMap (D := E) (g.comp f)
        (φ ≫ ((Rep.resFunctor f).mapHomologicalComplex _).map ψ) =
      groupHyperhomologyBicomplexMap f φ ≫ groupHyperhomologyBicomplexMap g ψ :=
  hom_ext _ _ fun p ↦ by
    simp only [comp_f, groupHyperhomologyBicomplexMap_f, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← reassoc_of% MonoidHom.barCoinvariantsMap_comp f g (φ.f p) (ψ.f p)]
    exact groupHyperhomologyBicomplexMap_f (D := E) (g.comp f) _ p

/-! ### The induced maps of hyperhomology -/

variable (k G) in
/-- Group hyperhomology `H_n(G; C)`, as a functor of the complex `C` of representations of `G`. -/
@[expose, implicit_reducible, simps obj]
def groupHyperhomologyFunctor (n : ℕ) : ChainComplex (Rep.{u} k G) ℕ ⥤ ModuleCat.{u} k where
  obj C := C.groupHyperhomology n
  map φ := homologyMap (HomologicalComplex₂.total.map
    ((groupHyperhomologyBicomplexFunctor k G).map φ) (ComplexShape.down ℕ)) n
  map_id C := by
    rw [CategoryTheory.Functor.map_id, HomologicalComplex₂.total.map_id]
    exact homologyMap_id _ n
  map_comp φ ψ := by
    rw [Functor.map_comp, HomologicalComplex₂.total.map_comp]
    exact homologyMap_comp _ _ n

/-- The map of group hyperhomology induced by a chain map is induced by the map of total complexes
of the bicomplexes `(C_p ⊗ P_q)_G`. -/
lemma groupHyperhomologyFunctor_map (φ : C ⟶ C') (n : ℕ) :
    (groupHyperhomologyFunctor k G n).map φ =
      homologyMap (HomologicalComplex₂.total.map
        ((groupHyperhomologyBicomplexFunctor k G).map φ) (ComplexShape.down ℕ)) n :=
  (rfl)

/-- The map `H_n(G; C) ⟶ H_n(H; D)` of group hyperhomology induced by a group homomorphism
`f : G →* H` and a chain map `φ : C ⟶ res f D`. -/
def groupHyperhomologyMap (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (n : ℕ) :
    C.groupHyperhomology n ⟶ D.groupHyperhomology n :=
  homologyMap (HomologicalComplex₂.total.map (groupHyperhomologyBicomplexMap f φ)
    (ComplexShape.down ℕ)) n

/-- The change-of-group map of group hyperhomology is induced by the map of total complexes of the
bicomplexes `(C_p ⊗ P_q)_G`. -/
lemma groupHyperhomologyMap_def (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (n : ℕ) :
    groupHyperhomologyMap f φ n =
      homologyMap (HomologicalComplex₂.total.map (groupHyperhomologyBicomplexMap f φ)
        (ComplexShape.down ℕ)) n :=
  (rfl)

/-- Along the identity homomorphism, the change-of-group map is the functorial map of group
hyperhomology. -/
lemma groupHyperhomologyMap_id (φ : C ⟶ C') (n : ℕ) :
    groupHyperhomologyMap (MonoidHom.id G) φ n = (groupHyperhomologyFunctor k G n).map φ :=
  congrArg (fun ψ ↦ homologyMap (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ)) n)
    (groupHyperhomologyBicomplexMap_id φ)

/-- The change-of-group map of a composite is the composite of the change-of-group maps. -/
lemma groupHyperhomologyMap_comp (f : G →* H) (g : H →* K)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D)
    (ψ : D ⟶ ((Rep.resFunctor g).mapHomologicalComplex _).obj E) (n : ℕ) :
    groupHyperhomologyMap (D := E) (g.comp f)
        (φ ≫ ((Rep.resFunctor f).mapHomologicalComplex _).map ψ) n =
      groupHyperhomologyMap f φ n ≫ groupHyperhomologyMap g ψ n := by
  refine (congrArg (fun χ ↦ homologyMap (HomologicalComplex₂.total.map χ (ComplexShape.down ℕ)) n)
    (groupHyperhomologyBicomplexMap_comp f g φ ψ)).trans ?_
  rw [HomologicalComplex₂.total.map_comp]
  exact homologyMap_comp _ _ n

/-- The change-of-group map is natural in the complex of representations of the source group. -/
@[reassoc]
lemma groupHyperhomologyFunctor_map_comp_groupHyperhomologyMap (f : G →* H) (a : C' ⟶ C)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (n : ℕ) :
    (groupHyperhomologyFunctor k G n).map a ≫ groupHyperhomologyMap f φ n =
      groupHyperhomologyMap f (a ≫ φ) n := by
  rw [← groupHyperhomologyMap_id]
  exact (groupHyperhomologyMap_comp (MonoidHom.id G) f a φ n).symm

/-- The change-of-group map is natural in the complex of representations of the target group. -/
@[reassoc]
lemma groupHyperhomologyMap_comp_groupHyperhomologyFunctor_map (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (b : D ⟶ D') (n : ℕ) :
    groupHyperhomologyMap f φ n ≫ (groupHyperhomologyFunctor k H n).map b =
      groupHyperhomologyMap f (φ ≫ ((Rep.resFunctor f).mapHomologicalComplex _).map b) n := by
  rw [← groupHyperhomologyMap_id]
  exact (groupHyperhomologyMap_comp f (MonoidHom.id H) φ b n).symm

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
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 (h.quasiIsoAt n)

end HomologicalComplex

namespace Rep

open HomologicalComplex

variable {A : Rep.{u} k G} {B : Rep.{u} k H}

/-- **Change of groups for a single representation.** For representations `A` of `G` and `B` of `H`
placed in degree `0`, the map of group hyperhomology induced by `f : G →* H` and `φ : A ⟶ res f B`
is the map `groupHomology.map f φ` of group homology. -/
@[reassoc]
lemma groupHyperhomologySingleIso_hom_naturality (f : G →* H) (φ : A ⟶ res f B) (n : ℕ) :
    groupHyperhomologyMap f ((single _ (ComplexShape.down ℕ) 0).map φ ≫
          (singleMapHomologicalComplex (resFunctor f) _ 0).inv.app B) n ≫
        (groupHyperhomologySingleIso B n).hom =
      (groupHyperhomologySingleIso A n).hom ≫ groupHomology.map f φ n := by
  have h : HomologicalComplex₂.total.map (groupHyperhomologyBicomplexMap f
        ((single _ (ComplexShape.down ℕ) 0).map φ ≫
          (singleMapHomologicalComplex (resFunctor f) _ 0).inv.app B)) (ComplexShape.down ℕ) ≫
      HomologicalComplex₂.totalAugmentation _ (𝟙 _)
          (by simp [groupHyperhomologyBicomplex_single_d_one_zero]) ≫
        (((single _ (ComplexShape.down ℕ) 0).obj B).groupHyperhomologyBicomplexXIso 0).hom ≫
          (barComplex k H).coinvariantsTensorFunctor.map (singleObjXSelf _ 0 B).hom ≫
            (groupHomology.inhomogeneousChainsIso B).inv =
      HomologicalComplex₂.totalAugmentation _ (𝟙 _)
          (by simp [groupHyperhomologyBicomplex_single_d_one_zero]) ≫
        (((single _ (ComplexShape.down ℕ) 0).obj A).groupHyperhomologyBicomplexXIso 0).hom ≫
          (barComplex k G).coinvariantsTensorFunctor.map (singleObjXSelf _ 0 A).hom ≫
            (groupHomology.inhomogeneousChainsIso A).inv ≫ groupHomology.chainsMap f φ := by
    rw [HomologicalComplex₂.total_map_totalAugmentation_assoc,
      HomologicalComplex₂.totalAugmentation_comp, HomologicalComplex₂.totalAugmentation_comp]
    congr 1
    have hφ : ((single _ (ComplexShape.down ℕ) 0).map φ ≫
          (singleMapHomologicalComplex (resFunctor f) _ 0).inv.app B).f 0 ≫
        (resFunctor f).map (singleObjXSelf (ComplexShape.down ℕ) 0 B).hom =
        (singleObjXSelf (ComplexShape.down ℕ) 0 A).hom ≫ φ := by
      have hB : resMap f (𝟙 B) = 𝟙 (res f B) := (resFunctor f).map_id B
      simp [hB]
    simp only [groupHyperhomologyBicomplexMap_f, Category.comp_id, Category.id_comp,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidHom.barCoinvariantsMap_inhomogeneousChainsIso_inv,
      MonoidHom.barCoinvariantsMap_comp_coinvariantsTensorFunctor_map_assoc, hφ,
      MonoidHom.coinvariantsTensorFunctor_map_comp_barCoinvariantsMap_assoc]
  rw [groupHyperhomologySingleIso_hom, groupHyperhomologySingleIso_hom, groupHyperhomologyMap_def]
  have hn := congrArg (homologyMap · n) h
  simp only [homologyMap_comp] at hn ⊢
  exact hn

end Rep
