/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.RowAugmentation
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# From group hyperhomology to the homology of the coinvariants

Let `C` be a chain complex of representations of a group `G`, concentrated in degrees `≥ 0`, and
`P` the bar resolution of the trivial representation `k`. The augmentation `P ⟶ k` sends the total
complex of `(C_p ⊗ P_q)_G`, which computes the group hyperhomology `H_n(G; C)`, onto the complex of
coinvariants `C_G`: it is `a ⊗ r[g] ↦ r • a` for `q = 0` and zero for `q > 0`. This file constructs
the induced map `H_n(G; C) ⟶ H_n(C_G)`
(`HomologicalComplex.groupHyperhomologyToCoinvariants`) and proves that it is natural for group
homomorphisms `f : G →* H` and chain maps `C ⟶ res f D`
(`HomologicalComplex.groupHyperhomologyMap_comp_groupHyperhomologyToCoinvariants`).

The normalization is that of group homology: for a representation `A` placed in degree `0`, the map
in degree `0` is the canonical isomorphism `H_0(G, A) ≅ A_G`
(`Rep.groupHyperhomologyToCoinvariants_single_zero`).

## Main definitions

* `Rep.barCoinvariantsAugmentation`: the augmentation `(A ⊗ P_0)_G ⟶ A_G`.
* `HomologicalComplex.coinvariantsMap`: the map `C_G ⟶ D_H` induced by `f : G →* H` and
  `C ⟶ res f D`.
* `HomologicalComplex.groupHyperhomologyToCoinvariants`: the map `H_n(G; C) ⟶ H_n(C_G)`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Section VII.5.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]

namespace Rep

open groupHomology in
/-- The augmentation `(A ⊗ P_0)_G ⟶ A_G` of the bar coinvariants of a representation `A`, induced
by the augmentation `P_0 = k[G] ⟶ k` of the bar resolution. -/
def barCoinvariantsAugmentation (A : Rep.{u} k G) :
    ((barComplex k G).coinvariantsTensorObj A).X 0 ⟶ (coinvariantsFunctor k G).obj A :=
  (inhomogeneousChainsIso A).inv.f 0 ≫ (chainsIso₀ A).hom ≫ (coinvariantsMk k G).app A

open groupHomology in
/-- Read on inhomogeneous chains, the augmentation of the bar coinvariants is the quotient map
`A ⟶ A_G` on the chains of degree `0`. -/
@[reassoc]
lemma inhomogeneousChainsIso_hom_f_zero_comp_barCoinvariantsAugmentation (A : Rep.{u} k G) :
    (inhomogeneousChainsIso A).hom.f 0 ≫ barCoinvariantsAugmentation A =
      (chainsIso₀ A).hom ≫ (coinvariantsMk k G).app A := by
  rw [barCoinvariantsAugmentation, ← HomologicalComplex.comp_f_assoc, Iso.hom_inv_id,
    HomologicalComplex.id_f, Category.id_comp]

/-- The augmentation of the bar coinvariants vanishes on boundaries. -/
@[reassoc]
lemma d_comp_barCoinvariantsAugmentation (A : Rep.{u} k G) :
    ((barComplex k G).coinvariantsTensorObj A).d 1 0 ≫ barCoinvariantsAugmentation A = 0 := by
  rw [barCoinvariantsAugmentation, ← HomologicalComplex.Hom.comm_assoc,
    ← reassoc_of% groupHomology.comp_d₁₀_eq, groupHomology.d₁₀_comp_coinvariantsMk, comp_zero,
    comp_zero]

/-- The augmentation of the bar coinvariants commutes with change of groups. -/
@[reassoc]
lemma barCoinvariantsMap_f_zero_comp_barCoinvariantsAugmentation {A : Rep.{u} k G}
    {B : Rep.{u} k H} (f : G →* H) (φ : A ⟶ res f B) :
    (f.barCoinvariantsMap φ).f 0 ≫ barCoinvariantsAugmentation B =
      barCoinvariantsAugmentation A ≫ (coinvariantsFunctor k G).map φ ≫
        (coinvariantsRes f).app B := by
  have h : φ.toModuleCatHom ≫ (coinvariantsMk k H).app B =
      (coinvariantsMk k G).app A ≫ (coinvariantsFunctor k G).map φ ≫ (coinvariantsRes f).app B := by
    ext a
    simpa using (coinvariantsRes_app_mk f B (φ.hom a)).symm
  rw [barCoinvariantsAugmentation, barCoinvariantsAugmentation, ← HomologicalComplex.comp_f_assoc,
    MonoidHom.barCoinvariantsMap_inhomogeneousChainsIso_inv, HomologicalComplex.comp_f]
  simp only [Category.assoc, groupHomology.chainsMap_f_0_comp_chainsIso₀_assoc, h]

/-- The augmentation of the bar coinvariants is natural in the representation. -/
@[reassoc]
lemma coinvariantsTensorFunctor_map_f_zero_comp_barCoinvariantsAugmentation {A A' : Rep.{u} k G}
    (φ : A ⟶ A') :
    ((barComplex k G).coinvariantsTensorFunctor.map φ).f 0 ≫ barCoinvariantsAugmentation A' =
      barCoinvariantsAugmentation A ≫ (coinvariantsFunctor k G).map φ := by
  rw [← MonoidHom.barCoinvariantsMap_id_eq_coinvariantsTensorFunctor_map]
  refine (barCoinvariantsMap_f_zero_comp_barCoinvariantsAugmentation (MonoidHom.id G) φ).trans ?_
  rw [coinvariantsRes_id_app]
  exact congrArg _ (Category.comp_id _)

open groupHomology in
/-- On the class of `a ⊗ r[g]`, the augmentation of the bar coinvariants is `r` times the class of
`a`. -/
lemma barCoinvariantsAugmentation_mk_tmul_single (A : Rep.{u} k G) (a : A) (x : Fin 0 → G) (g : G)
    (r : k) :
    (barCoinvariantsAugmentation A).hom
        (coinvariantsTensorMk A ((barComplex k G).X 0) a
          (Finsupp.single x (MonoidAlgebra.single g r))) =
      r • Representation.Coinvariants.mk A.ρ a := by
  have h : (inhomogeneousChainsIso A).inv.f 0 (coinvariantsTensorMk A ((barComplex k G).X 0) a
      (Finsupp.single x (MonoidAlgebra.single g r))) = Finsupp.single x (r • A.ρ g⁻¹ a) :=
    -- The components of the inverse of `inhomogeneousChainsIso` are `coinvariantsTensorFreeLEquiv`,
    -- by definition.
    coinvariantsTensorFreeToFinsupp_mk_tmul_single (A := A) a x g r
  rw [barCoinvariantsAugmentation]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [h]
  simp [chainsIso₀, Unique.eq_default x]

end Rep

namespace HomologicalComplex

variable {C C' : ChainComplex (Rep.{u} k G) ℕ} {D : ChainComplex (Rep.{u} k H) ℕ}
  {E : ChainComplex (Rep.{u} k K) ℕ}

/-- The map of complexes of coinvariants `C_G ⟶ D_H` induced by a group homomorphism `f : G →* H`
and a chain map `φ : C ⟶ res f D`. -/
def coinvariantsMap (f : G →* H) (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) :
    ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C ⟶
      ((Rep.coinvariantsFunctor k H).mapHomologicalComplex _).obj D where
  f p := (Rep.coinvariantsFunctor k G).map (φ.f p) ≫ (Rep.coinvariantsRes f).app (D.X p)
  comm' p p' _ := by
    simp only [Functor.mapHomologicalComplex_obj_d, Category.assoc,
      ← (Rep.coinvariantsRes f).naturality, Functor.comp_map, ← Functor.map_comp_assoc]
    rw [← φ.comm, Functor.mapHomologicalComplex_obj_d]

/-- In degree `p`, the map of complexes of coinvariants is the change-of-group map on the
coinvariants of the terms of degree `p`. -/
@[simp]
lemma coinvariantsMap_f (f : G →* H) (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D)
    (p : ℕ) :
    (coinvariantsMap f φ).f p =
      (Rep.coinvariantsFunctor k G).map (φ.f p) ≫ (Rep.coinvariantsRes f).app (D.X p) :=
  (rfl)

/-- Along the identity homomorphism, the map of complexes of coinvariants is the functorial one. -/
lemma coinvariantsMap_id (φ : C ⟶ C') :
    coinvariantsMap (MonoidHom.id G) φ =
      ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).map φ :=
  hom_ext _ _ fun p ↦ by
    refine (coinvariantsMap_f (MonoidHom.id G) φ p).trans ?_
    rw [Rep.coinvariantsRes_id_app]
    exact Category.comp_id _

/-- The map of complexes of coinvariants of a composite is the composite of the induced maps. -/
lemma coinvariantsMap_comp (f : G →* H) (g : H →* K)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D)
    (ψ : D ⟶ ((Rep.resFunctor g).mapHomologicalComplex _).obj E) :
    coinvariantsMap (D := E) (g.comp f)
        (φ ≫ ((Rep.resFunctor f).mapHomologicalComplex _).map ψ) =
      coinvariantsMap f φ ≫ coinvariantsMap g ψ :=
  hom_ext _ _ fun p ↦ by
    calc
      _ = (Rep.coinvariantsFunctor k G).map (φ.f p ≫ (Rep.resFunctor f).map (ψ.f p)) ≫
          (Rep.coinvariantsRes f).app (Rep.res g (E.X p)) ≫
            (Rep.coinvariantsRes g).app (E.X p) :=
        -- Restriction along `g.comp f` is by definition restriction along `g`, then along `f`.
        congrArg (_ ≫ ·) (Rep.coinvariantsRes_comp_app f g (E.X p))
      _ = _ := by
        have h := (Rep.coinvariantsRes f).naturality_assoc (ψ.f p)
          ((Rep.coinvariantsRes g).app (E.X p))
        simpa using (Rep.coinvariantsFunctor k G).map (φ.f p) ≫= h

variable (C) in
/-- The augmentation of the row `0` of the bicomplex `(C_p ⊗ P_q)_G` computing group hyperhomology
by the complex of coinvariants `C_G`. -/
def groupHyperhomologyRowAugmentation :
    C.groupHyperhomologyBicomplex.flip.X 0 ⟶
      ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C where
  f p := (C.groupHyperhomologyBicomplexXIso p).hom.f 0 ≫ Rep.barCoinvariantsAugmentation (C.X p)
  comm' p p' _ := by
    rw [HomologicalComplex₂.flip_X_d, groupHyperhomologyBicomplex_d,
      Functor.mapHomologicalComplex_obj_d, Category.assoc,
      ← Rep.coinvariantsTensorFunctor_map_f_zero_comp_barCoinvariantsAugmentation]
    simp only [comp_f, Category.assoc, inv_hom_id_f_assoc]

variable (C) in
/-- In degree `p`, the augmentation of the row `0` is the augmentation of the bar coinvariants of
`C_p`. -/
@[simp]
lemma groupHyperhomologyRowAugmentation_f (p : ℕ) :
    C.groupHyperhomologyRowAugmentation.f p =
      (C.groupHyperhomologyBicomplexXIso p).hom.f 0 ≫ Rep.barCoinvariantsAugmentation (C.X p) :=
  (rfl)

variable (C) in
/-- The augmentation of the row `0` by the complex of coinvariants vanishes on the image of the
vertical differential. -/
lemma flip_d_comp_groupHyperhomologyRowAugmentation :
    C.groupHyperhomologyBicomplex.flip.d 1 0 ≫ C.groupHyperhomologyRowAugmentation = 0 := by
  ext p : 1
  rw [comp_f, HomologicalComplex₂.flip_d_f, groupHyperhomologyRowAugmentation, ← Hom.comm_assoc,
    Rep.d_comp_barCoinvariantsAugmentation, comp_zero, zero_f]

variable (C) in
/-- **The map from group hyperhomology to the homology of the coinvariants**,
`H_n(G; C) ⟶ H_n(C_G)`, induced by the augmentation `P ⟶ k` of the bar resolution. -/
def groupHyperhomologyToCoinvariants (n : ℕ) :
    C.groupHyperhomology n ⟶
      (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).homology n :=
  homologyMap (C.groupHyperhomologyBicomplex.totalRowAugmentation
    C.groupHyperhomologyRowAugmentation C.flip_d_comp_groupHyperhomologyRowAugmentation) n

variable (C) in
/-- The map from group hyperhomology to the homology of the coinvariants is induced by the
augmentation of the row `0` of the bicomplex `(C_p ⊗ P_q)_G`. -/
lemma groupHyperhomologyToCoinvariants_def (n : ℕ) :
    C.groupHyperhomologyToCoinvariants n =
      homologyMap (C.groupHyperhomologyBicomplex.totalRowAugmentation
        C.groupHyperhomologyRowAugmentation C.flip_d_comp_groupHyperhomologyRowAugmentation) n :=
  (rfl)

/-- **Naturality of the map to coinvariants** for a group homomorphism `f : G →* H` and a chain map
`φ : C ⟶ res f D`. -/
@[reassoc]
lemma groupHyperhomologyMap_comp_groupHyperhomologyToCoinvariants (f : G →* H)
    (φ : C ⟶ ((Rep.resFunctor f).mapHomologicalComplex _).obj D) (n : ℕ) :
    groupHyperhomologyMap f φ n ≫ D.groupHyperhomologyToCoinvariants n =
      C.groupHyperhomologyToCoinvariants n ≫ homologyMap (coinvariantsMap f φ) n := by
  have h : HomologicalComplex₂.total.map (groupHyperhomologyBicomplexMap f φ)
        (ComplexShape.down ℕ) ≫ D.groupHyperhomologyBicomplex.totalRowAugmentation _
          D.flip_d_comp_groupHyperhomologyRowAugmentation =
      C.groupHyperhomologyBicomplex.totalRowAugmentation _
        C.flip_d_comp_groupHyperhomologyRowAugmentation ≫ coinvariantsMap f φ := by
    rw [HomologicalComplex₂.total_map_totalRowAugmentation,
      HomologicalComplex₂.totalRowAugmentation_comp]
    congr 1
    ext p : 1
    rw [comp_f, comp_f, HomologicalComplex₂.flipFunctor_map_f_f, groupHyperhomologyBicomplexMap_f]
    simp only [groupHyperhomologyRowAugmentation, coinvariantsMap, comp_f, Category.assoc,
      inv_hom_id_f_assoc,
      Rep.barCoinvariantsMap_f_zero_comp_barCoinvariantsAugmentation]
  have hn := congrArg (homologyMap · n) h
  simp only [homologyMap_comp] at hn
  rw [groupHyperhomologyMap_def]
  exact hn

/-- The map to coinvariants is natural in the complex of representations. -/
@[reassoc]
lemma groupHyperhomologyFunctor_map_comp_groupHyperhomologyToCoinvariants (φ : C ⟶ C') (n : ℕ) :
    (groupHyperhomologyFunctor k G n).map φ ≫ C'.groupHyperhomologyToCoinvariants n =
      C.groupHyperhomologyToCoinvariants n ≫
        homologyMap (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).map φ) n := by
  rw [← groupHyperhomologyMap_id, ← coinvariantsMap_id]
  exact groupHyperhomologyMap_comp_groupHyperhomologyToCoinvariants (MonoidHom.id G) φ n

end HomologicalComplex

namespace Rep

open HomologicalComplex

/-- **The map to coinvariants in degree `0`.** For a representation `A` placed in degree `0`, the
map `H_0(G; A[0]) ⟶ H_0(A[0]_G) = A_G` is the canonical isomorphism `H_0(G, A) ≅ A_G`. -/
@[reassoc]
lemma groupHyperhomologyToCoinvariants_single_zero (A : Rep.{u} k G) :
    ((single _ (ComplexShape.down ℕ) 0).obj A).groupHyperhomologyToCoinvariants 0 ≫
        homologyMap ((singleMapHomologicalComplex (coinvariantsFunctor k G) _ 0).hom.app A) 0 ≫
          (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom =
      (groupHyperhomologySingleIso A 0).hom ≫ (groupHomology.H0Iso A).hom := by
  rw [← TauCeti.groupHomology.homologyMap_inhomogeneousChainsToCoinvariants,
    groupHyperhomologySingleIso_hom, groupHyperhomologyToCoinvariants]
  have h : HomologicalComplex₂.totalRowAugmentation _ _
        (flip_d_comp_groupHyperhomologyRowAugmentation
          ((single _ (ComplexShape.down ℕ) 0).obj A)) ≫
        (singleMapHomologicalComplex (coinvariantsFunctor k G) _ 0).hom.app A =
      groupHyperhomologySingleToInhomogeneousChains A ≫
        TauCeti.groupHomology.inhomogeneousChainsToCoinvariants A := by
    rw [groupHyperhomologySingleToInhomogeneousChains_def]
    refine to_single_hom_ext (HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_)
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simpa using hpq
    rw [comp_f, HomologicalComplex₂.ιTotal_totalRowAugmentation_f_zero_assoc, comp_f,
      HomologicalComplex₂.ιTotal_totalAugmentation_f_zero_assoc]
    have hA : (groupHomology.inhomogeneousChainsIso A).inv.f 0 ≫
        (TauCeti.groupHomology.inhomogeneousChainsToCoinvariants A).f 0 =
          barCoinvariantsAugmentation A ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 _).inv := by
      rw [TauCeti.groupHomology.inhomogeneousChainsToCoinvariants_f_zero,
        barCoinvariantsAugmentation]
      simp
    simp only [comp_f, Category.assoc, hA,
      singleMapHomologicalComplex_hom_app_self, groupHyperhomologyRowAugmentation]
    rw [coinvariantsTensorFunctor_map_f_zero_comp_barCoinvariantsAugmentation_assoc]
  have hn := congrArg (homologyMap · 0) h
  rw [homologyMap_comp, homologyMap_comp] at hn
  exact ((reassoc_of% hn) _).trans (Category.assoc _ _ _).symm

end Rep
