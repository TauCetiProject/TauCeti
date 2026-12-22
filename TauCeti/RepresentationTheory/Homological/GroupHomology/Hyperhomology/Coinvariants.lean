/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.RowAugmentation
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Functoriality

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

* `Rep.coinvariantsRes`: the natural map `(res f B)_G ⟶ B_H` for `f : G →* H`.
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

/-- Change of groups on coinvariants: for a group homomorphism `f : G →* H` and a representation
`B` of `H`, the natural map `(res f B)_G ⟶ B_H`, the identity on representatives. -/
def coinvariantsRes (f : G →* H) :
    resFunctor.{u} (k := k) f ⋙ coinvariantsFunctor k G ⟶ coinvariantsFunctor k H where
  app B := ModuleCat.ofHom <|
    Representation.Coinvariants.lift _ (Representation.Coinvariants.mk B.ρ) fun g ↦
      LinearMap.ext fun b ↦ Representation.Coinvariants.mk_self_apply B.ρ (f g) b
  naturality B B' b := by
    refine ModuleCat.hom_ext (Representation.Coinvariants.hom_ext (LinearMap.ext fun x ↦ ?_))
    simp

/-- Change of groups on coinvariants sends the class of `b` to the class of `b`. -/
-- Not a simp lemma: the coercion on the left-hand side is that of the composite functor
-- `resFunctor f ⋙ coinvariantsFunctor k G`, which `simp` does not see through.
lemma coinvariantsRes_app_mk (f : G →* H) (B : Rep.{u} k H) (b : B) :
    ((coinvariantsRes f).app B).hom (Representation.Coinvariants.mk (B.ρ.comp f) b) =
      Representation.Coinvariants.mk B.ρ b :=
  (rfl)

/-- Change of groups on coinvariants commutes with the quotient maps from `B` to `(res f B)_G` and
`B_H`. -/
@[reassoc (attr := simp)]
lemma coinvariantsMk_app_comp_coinvariantsRes_app (f : G →* H) (B : Rep.{u} k H) :
    (coinvariantsMk k G).app (res f B) ≫ (coinvariantsRes f).app B = (coinvariantsMk k H).app B :=
  ModuleCat.hom_ext (LinearMap.ext fun b ↦ coinvariantsRes_app_mk f B b)

/-- Change of groups on coinvariants along the identity homomorphism is the identity. -/
@[simp]
lemma coinvariantsRes_id_app (A : Rep.{u} k G) :
    (coinvariantsRes (MonoidHom.id G)).app A = 𝟙 ((coinvariantsFunctor k G).obj A) :=
  ModuleCat.hom_ext (Representation.Coinvariants.hom_ext (LinearMap.ext fun a ↦
    coinvariantsRes_app_mk (MonoidHom.id G) A a))

/-- Change of groups on coinvariants along a composite is the composite of the changes of groups. -/
lemma coinvariantsRes_comp_app (f : G →* H) (g : H →* K) (B : Rep.{u} k K) :
    (coinvariantsRes (g.comp f)).app B =
      (coinvariantsRes f).app (res g B) ≫ (coinvariantsRes g).app B :=
  ModuleCat.hom_ext (Representation.Coinvariants.hom_ext (LinearMap.ext fun b ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact (coinvariantsRes_app_mk (g.comp f) B b).trans (by
      rw [← coinvariantsRes_app_mk g B b]
      exact congrArg _ (coinvariantsRes_app_mk f (res g B) b).symm)))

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
  rw [← MonoidHom.barCoinvariantsMap_id_left]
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
    refine (coinvariantsMap_f (D := E) (g.comp f) _ p).trans ?_
    refine (congrArg (· ≫ _) ((Rep.coinvariantsFunctor k G).map_comp (φ.f p)
      ((Rep.resFunctor f).map (ψ.f p)))).trans ?_
    rw [Rep.coinvariantsRes_comp_app, comp_f, coinvariantsMap_f, coinvariantsMap_f,
      Category.assoc, Category.assoc]
    exact congrArg _ ((Rep.coinvariantsRes f).naturality_assoc (ψ.f p) _)

variable (C) in
/-- The augmentation of the row `0` of the bicomplex `(C_p ⊗ P_q)_G` computing group hyperhomology
by the complex of coinvariants `C_G`. -/
def groupHyperhomologyRowAugmentation :
    C.groupHyperhomologyBicomplex.flip.X 0 ⟶
      ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C where
  f p := (C.groupHyperhomologyBicomplexXIso p).hom.f 0 ≫ Rep.barCoinvariantsAugmentation (C.X p)
  comm' p p' _ := by
    -- The differential of the row `0` is by definition the component in degree `0` of the
    -- horizontal differential of the bicomplex.
    have h : (C.groupHyperhomologyBicomplex.flip.X 0).d p p' =
        (C.groupHyperhomologyBicomplex.d p p').f 0 := rfl
    rw [h, groupHyperhomologyBicomplex_d, Functor.mapHomologicalComplex_obj_d, Category.assoc,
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
  have h : (C.groupHyperhomologyBicomplex.flip.d 1 0).f p =
      (C.groupHyperhomologyBicomplex.X p).d 1 0 := rfl
  rw [comp_f, h, groupHyperhomologyRowAugmentation, ← Hom.comm_assoc,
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
    have h : (((HomologicalComplex₂.flipFunctor _ _ _).map
        (groupHyperhomologyBicomplexMap f φ)).f 0).f p =
          ((groupHyperhomologyBicomplexMap f φ).f p).f 0 := rfl
    rw [comp_f, comp_f, h, groupHyperhomologyBicomplexMap_f]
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

/-- The quotient map `A ⟶ A_G`, as a chain map from the inhomogeneous chains of `A` to `A_G` placed
in degree `0`. -/
private def inhomogeneousChainsToCoinvariants (A : Rep.{u} k G) :
    groupHomology.inhomogeneousChains A ⟶
      (single _ (ComplexShape.down ℕ) 0).obj ((coinvariantsFunctor k G).obj A) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨(groupHomology.chainsIso₀ A).hom ≫
    (coinvariantsMk k G).app A, by
      rw [← reassoc_of% groupHomology.comp_d₁₀_eq, groupHomology.d₁₀_comp_coinvariantsMk,
        comp_zero]⟩

private lemma homologyMap_inhomogeneousChainsToCoinvariants (A : Rep.{u} k G) :
    homologyMap (inhomogeneousChainsToCoinvariants A) 0 ≫
        (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom =
      (groupHomology.H0Iso A).hom := by
  rw [← cancel_epi (groupHomology.π A 0), groupHomology.π_comp_H0Iso_hom,
    homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom,
    cyclesMap_i_assoc, ← cancel_epi (groupHomology.cyclesIso₀ A).inv,
    groupHomology.cyclesIso₀_inv_comp_iCycles_assoc, Iso.inv_hom_id_assoc,
    inhomogeneousChainsToCoinvariants, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  simp

/-- **The map to coinvariants in degree `0`.** For a representation `A` placed in degree `0`, the
map `H_0(G; A[0]) ⟶ H_0(A[0]_G) = A_G` is the canonical isomorphism `H_0(G, A) ≅ A_G`. -/
@[reassoc]
lemma groupHyperhomologyToCoinvariants_single_zero (A : Rep.{u} k G) :
    ((single _ (ComplexShape.down ℕ) 0).obj A).groupHyperhomologyToCoinvariants 0 ≫
        homologyMap ((singleMapHomologicalComplex (coinvariantsFunctor k G) _ 0).hom.app A) 0 ≫
          (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom =
      (groupHyperhomologySingleIso A 0).hom ≫ (groupHomology.H0Iso A).hom := by
  rw [← homologyMap_inhomogeneousChainsToCoinvariants, groupHyperhomologySingleIso_hom,
    groupHyperhomologyToCoinvariants]
  have h : HomologicalComplex₂.totalRowAugmentation _ _
        (flip_d_comp_groupHyperhomologyRowAugmentation
          ((single _ (ComplexShape.down ℕ) 0).obj A)) ≫
        (singleMapHomologicalComplex (coinvariantsFunctor k G) _ 0).hom.app A =
      HomologicalComplex₂.totalAugmentation
          ((single _ (ComplexShape.down ℕ) 0).obj A).groupHyperhomologyBicomplex (𝟙 _)
          (by simp [groupHyperhomologyBicomplex_single_d_one_zero]) ≫
        ((((single _ (ComplexShape.down ℕ) 0).obj A).groupHyperhomologyBicomplexXIso 0).hom ≫
          (barComplex k G).coinvariantsTensorFunctor.map (singleObjXSelf _ 0 A).hom ≫
            (groupHomology.inhomogeneousChainsIso A).inv) ≫
              inhomogeneousChainsToCoinvariants A := by
    refine to_single_hom_ext (HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_)
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simpa using hpq
    rw [comp_f, HomologicalComplex₂.ιTotal_totalRowAugmentation_f_zero_assoc, comp_f,
      HomologicalComplex₂.ιTotal_totalAugmentation_f_zero_assoc]
    have hA : (groupHomology.inhomogeneousChainsIso A).inv.f 0 ≫
        (inhomogeneousChainsToCoinvariants A).f 0 =
          barCoinvariantsAugmentation A ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 _).inv := by
      rw [inhomogeneousChainsToCoinvariants, ChainComplex.toSingle₀Equiv_symm_apply_f_zero,
        barCoinvariantsAugmentation]
      simp
    simp only [id_f, Category.id_comp, comp_f, Category.assoc, hA,
      singleMapHomologicalComplex_hom_app_self, groupHyperhomologyRowAugmentation]
    rw [coinvariantsTensorFunctor_map_f_zero_comp_barCoinvariantsAugmentation_assoc]
  have hn := congrArg (homologyMap · 0) h
  rw [homologyMap_comp, homologyMap_comp, homologyMap_comp] at hn
  exact ((reassoc_of% hn) _).trans (Category.assoc _ _ _).symm

end Rep
