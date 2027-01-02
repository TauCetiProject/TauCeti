/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.Stages
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Conjugation
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Coinvariants
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.SecondSpectralSequence
import TauCeti.Algebra.Homology.HomologicalComplex.MapHomologyFunctorIso
import TauCeti.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Basic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Naturality
import TauCeti.RepresentationTheory.Rep.HomologicalComplex

/-!
# The homological Hochschild–Serre spectral sequence

Let `N` be a normal subgroup of a group `G` and `A` a representation of `G` over a commutative ring
`k`. Conjugation makes the homology groups `H_q(N, A)` representations of `G ⧸ N`
(`TauCeti.groupHomology.quotientConjNormalRepresentation`). This file constructs the
Hochschild–Serre (or Lyndon–Hochschild–Serre) spectral sequence

`E²_(p,q) = H_p(G ⧸ N, H_q(N, A)) ⇒ H_(p+q)(G, A)`,

naturally in `A`.

Let `P` be a projective resolution of the trivial representation `k` of `G`. The coinvariants
`(A ⊗ P)_N` form a complex of representations of `G ⧸ N`
(`TauCeti.groupHomology.hochschildSerreComplex`), and the spectral sequence is the second spectral
sequence of its hyperhomology
(`HomologicalComplex.groupHyperhomologySecondSpectralSequence`), for `P` the bar resolution. It has
the stated form for two reasons.

* *The abutment.* Each `(A ⊗ P_p)_N` is acyclic for the homology of `G ⧸ N`, being a retract of a
  representation induced from the trivial subgroup. So the hyperhomology of `(A ⊗ P)_N` is the
  homology of its coinvariants `((A ⊗ P)_N)_(G ⧸ N) = (A ⊗ P)_G`, which is the homology of `G`
  (`TauCeti.groupHomology.groupHyperhomologyHochschildSerreComplexIso`).
* *The second page.* The restriction of `P` to `N` is a projective resolution of the trivial
  representation of `N`, so the homology of `(A ⊗ P)_N` in degree `q` is `H_q(N, A)`. The class of
  `g` acts on `(A ⊗ P)_N` by `[a ⊗ x] ↦ [g a ⊗ g x]`. Since `x ↦ g x` is a chain map from `P` to its
  restriction along conjugation by `g`, compatible with the augmentation, this induces the
  conjugation action on `H_q(N, A)`
  (`TauCeti.groupHomology.homologyHochschildSerreComplexIso`).

In Mathlib's numbering of the pages `E²` is the page `3`, and the term at `(p, q)` sits at the
position `(-q - 2p, p)`. The abutment in degree `-n` is `H_n(G, A)`.

## Main definitions

* `TauCeti.groupHomology.hochschildSerreComplex`: the complex `(A ⊗ P)_N` of representations of
  `G ⧸ N`, as a functor of `A`.
* `TauCeti.groupHomology.groupHyperhomologyHochschildSerreComplexIso`: its hyperhomology is the
  homology of `G`.
* `TauCeti.groupHomology.homologyHochschildSerreComplexIso`: its homology is the homology of `N`
  with the conjugation action.
* `TauCeti.groupHomology.hochschildSerreSpectralSequence`: the Hochschild–Serre spectral sequence,
  with second page `TauCeti.groupHomology.hochschildSerreSpectralSequenceSecondPageXIso` and
  abutment `TauCeti.groupHomology.hochschildSerreSpectralSequenceAbutmentIso`.
* `TauCeti.groupHomology.hochschildSerreSpectralSequenceMap`: the morphism of spectral sequences
  induced by a morphism of representations.

## Main results

* `TauCeti.groupHomology.hochschildSerreSpectralSequenceSecondPageXIso_hom_naturality`,
  `TauCeti.groupHomology.hochschildSerreSpectralSequenceAbutmentIso_hom_naturality`: the
  identifications of the second page and of the abutment are natural in `A`.
* `TauCeti.groupHomology.isZero_groupHomology_of_isZero_groupHomology_quotientConjNormalFunctor`:
  `H_n(G, A) = 0` if `H_p(G ⧸ N, H_q(N, A)) = 0` whenever `p + q = n`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Section VII.6, Theorem (6.3).
* G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74
  (1953), 110–134, Chapter I.
* C. Löh, *Group Cohomology*, lecture notes, Universität Regensburg, 2019, Theorem 3.2.12.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Limits MonoidalCategory Rep TensorProduct

universe u

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] (N : Subgroup G) [N.Normal]

section Complex

variable (P : ChainComplex (Rep.{u} k G) ℕ)

-- The body is exposed because the descriptions below of the differentials and of the induced maps,
-- as morphisms between the terms `(A ⊗ P_p)_N`, typecheck by unfolding the definition.
/-- The **Hochschild–Serre complex** `(A ⊗ P)_N`, for a normal subgroup `N` of `G` and a complex `P`
of representations of `G`: a complex of representations of `G ⧸ N`, as a functor of the
representation `A` of `G`. -/
@[expose]
def hochschildSerreComplex : Rep.{u} k G ⥤ ChainComplex (Rep.{u} k (G ⧸ N)) ℕ where
  obj A := ((tensorLeft A ⋙ quotientToCoinvariantsFunctor k N).mapHomologicalComplex _).obj P
  map f := (NatTrans.mapHomologicalComplex (Functor.whiskerRight ((curriedTensor _).map f)
    (quotientToCoinvariantsFunctor k N)) _).app P

/-- The term of degree `p` of the Hochschild–Serre complex is `(A ⊗ P_p)_N`. -/
@[simp]
lemma hochschildSerreComplex_obj_X (A : Rep.{u} k G) (p : ℕ) :
    ((hochschildSerreComplex N P).obj A).X p = (A ⊗ P.X p).quotientToCoinvariants N :=
  (rfl)

/-- The differential of the Hochschild–Serre complex `(A ⊗ P)_N` is induced by that of `P`. -/
@[simp]
lemma hochschildSerreComplex_obj_d (A : Rep.{u} k G) (p p' : ℕ) :
    ((hochschildSerreComplex N P).obj A).d p p' =
      (quotientToCoinvariantsFunctor k N).map (A ◁ P.d p p') :=
  (rfl)

/-- The class of `g` acts on the Hochschild–Serre complex by `[a ⊗ x] ↦ [g a ⊗ g x]`. -/
lemma hochschildSerreComplex_obj_X_ρ_mk (A : Rep.{u} k G) (p : ℕ) (g : G) (a : A) (x : P.X p) :
    (((hochschildSerreComplex N P).obj A).X p).ρ (g : G ⧸ N)
        (Representation.Coinvariants.mk _ (a ⊗ₜ[k] x)) =
      Representation.Coinvariants.mk ((A ⊗ P.X p).ρ.comp N.subtype)
        (A.ρ g a ⊗ₜ[k] (P.X p).ρ g x) :=
  -- By definition of `quotientToCoinvariantsFunctor`, the representation in degree `p` is
  -- `ofQuotient` of the representation `toCoinvariants` of `G`, which the two lemmas compute.
  (Representation.ofQuotient_coe_apply ((A ⊗ P.X p).ρ.toCoinvariants N) N g
    (Representation.Coinvariants.mk _ (a ⊗ₜ[k] x))).trans
    (Representation.toCoinvariants_mk (A ⊗ P.X p).ρ N g (a ⊗ₜ[k] x))

/-- On the Hochschild–Serre complex, a morphism `f` of representations acts by
`[a ⊗ x] ↦ [f a ⊗ x]`. -/
@[simp]
lemma hochschildSerreComplex_map_f {A B : Rep.{u} k G} (f : A ⟶ B) (p : ℕ) :
    ((hochschildSerreComplex N P).map f).f p =
      (quotientToCoinvariantsFunctor k N).map (f ▷ P.X p) :=
  (rfl)

/-- If the term `P_p` is projective, then the term `(A ⊗ P_p)_N` of the Hochschild–Serre complex is
acyclic for the homology of `G ⧸ N`. -/
theorem isZero_groupHomology_succ_hochschildSerreComplex_obj_X (A : Rep.{u} k G) (p : ℕ)
    [Projective (P.X p)] (q : ℕ) :
    IsZero (groupHomology (((hochschildSerreComplex N P).obj A).X p) (q + 1)) := by
  rw [hochschildSerreComplex_obj_X]
  exact isZero_quotientToCoinvariants_tensor_succ N A (P.X p) q

/-- The coinvariants of `G ⧸ N` on the Hochschild–Serre complex `(A ⊗ P)_N` are the coinvariants
`(A ⊗ P)_G`. -/
def coinvariantsHochschildSerreComplexIso (A : Rep.{u} k G) :
    ((coinvariantsFunctor k (G ⧸ N)).mapHomologicalComplex _).obj
        ((hochschildSerreComplex N P).obj A) ≅ P.coinvariantsTensorObj A :=
  -- The source, `mapHomologicalComplex` applied to two functors in turn, is by definition
  -- `mapHomologicalComplex` of their composite: the terms and differentials agree.
  (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft (tensorLeft A)
    (quotientToCoinvariantsCompCoinvariantsIso k N)) _).app P

/-- In each degree, the identification of the coinvariants of the Hochschild–Serre complex is
coinvariants in stages, `[[a ⊗ x]] ↦ [a ⊗ x]`. -/
@[simp]
lemma coinvariantsHochschildSerreComplexIso_hom_f (A : Rep.{u} k G) (p : ℕ) :
    (coinvariantsHochschildSerreComplexIso N P A).hom.f p =
      (quotientToCoinvariantsCompCoinvariantsIso k N).hom.app (A ⊗ P.X p) :=
  (rfl)

/-- In each degree, the inverse of the identification of the coinvariants of the Hochschild–Serre
complex is the inverse of coinvariants in stages, `[a ⊗ x] ↦ [[a ⊗ x]]`. -/
@[simp]
lemma coinvariantsHochschildSerreComplexIso_inv_f (A : Rep.{u} k G) (p : ℕ) :
    (coinvariantsHochschildSerreComplexIso N P A).inv.f p =
      (quotientToCoinvariantsCompCoinvariantsIso k N).inv.app (A ⊗ P.X p) :=
  (rfl)

/-- The identification of the coinvariants of the Hochschild–Serre complex is natural in the
representation. -/
@[reassoc]
lemma coinvariantsHochschildSerreComplexIso_hom_naturality {A B : Rep.{u} k G} (f : A ⟶ B) :
    ((coinvariantsFunctor k (G ⧸ N)).mapHomologicalComplex _).map
        ((hochschildSerreComplex N P).map f) ≫ (coinvariantsHochschildSerreComplexIso N P B).hom =
      (coinvariantsHochschildSerreComplexIso N P A).hom ≫
        (NatTrans.mapHomologicalComplex ((coinvariantsTensor k G).map f) _).app P := by
  ext p : 1
  have h := (quotientToCoinvariantsCompCoinvariantsIso k N).hom.naturality (f ▷ P.X p)
  rw [comp_f, comp_f, Functor.mapHomologicalComplex_map_f, hochschildSerreComplex_map_f,
    coinvariantsHochschildSerreComplexIso_hom_f, coinvariantsHochschildSerreComplexIso_hom_f,
    NatTrans.mapHomologicalComplex_app_f]
  -- The component at `P_p` of the natural transformation `(f ⊗ -)_G` is by definition the map that
  -- `f ▷ P_p` induces on coinvariants.
  exact h

end Complex

section Resolution

variable (P : ProjectiveResolution (Rep.trivial k G k)) (A : Rep.{u} k G)

/-- **The hyperhomology of the Hochschild–Serre complex is the homology of `G`**: for a projective
resolution `P` of the trivial representation, `H_n(G ⧸ N; (A ⊗ P)_N) ≅ H_n(G, A)`. -/
def groupHyperhomologyHochschildSerreComplexIso (n : ℕ) :
    ((hochschildSerreComplex N P.complex).obj A).groupHyperhomology n ≅ groupHomology A n :=
  have := P.projective
  have := isIso_groupHyperhomologyToCoinvariants_of_isZero _
    (fun p q ↦ isZero_groupHomology_succ_hochschildSerreComplex_obj_X N P.complex A p q) n
  asIso (((hochschildSerreComplex N P.complex).obj A).groupHyperhomologyToCoinvariants n) ≪≫
    homologyMapIso (coinvariantsHochschildSerreComplexIso N P.complex A) n ≪≫
      (groupHomologyIso A n P).symm

/-- The identification of the hyperhomology of the Hochschild–Serre complex with the homology of `G`
is the map from hyperhomology to the homology of the coinvariants, followed by coinvariants in
stages and by the computation of the homology of `G` from the resolution `P`. -/
lemma groupHyperhomologyHochschildSerreComplexIso_hom (n : ℕ) :
    (groupHyperhomologyHochschildSerreComplexIso N P A n).hom =
      ((hochschildSerreComplex N P.complex).obj A).groupHyperhomologyToCoinvariants n ≫
        homologyMap (coinvariantsHochschildSerreComplexIso N P.complex A).hom n ≫
          (groupHomologyIso A n P).inv :=
  (rfl)

variable {A} in
/-- The identification of the hyperhomology of the Hochschild–Serre complex with the homology of `G`
is natural in the representation. -/
@[reassoc]
theorem groupHyperhomologyHochschildSerreComplexIso_hom_naturality {B : Rep.{u} k G} (f : A ⟶ B)
    (n : ℕ) :
    (groupHyperhomologyFunctor k (G ⧸ N) n).map ((hochschildSerreComplex N P.complex).map f) ≫
        (groupHyperhomologyHochschildSerreComplexIso N P B n).hom =
      (groupHyperhomologyHochschildSerreComplexIso N P A n).hom ≫
        groupHomology.map (MonoidHom.id G) f n := by
  simp only [groupHyperhomologyHochschildSerreComplexIso_hom, Category.assoc,
    groupHyperhomologyFunctor_map_comp_groupHyperhomologyToCoinvariants_assoc]
  rw [← groupHomologyIso_inv_naturality, ← homologyMap_comp_assoc,
    coinvariantsHochschildSerreComplexIso_hom_naturality, homologyMap_comp_assoc]

end Resolution

section Restriction

variable (P : ChainComplex (Rep.{u} k G) ℕ) (A : Rep.{u} k G)

-- The terms and differentials of the restricted complex are by definition the restrictions of
-- `P.X p` and `P.d p p'`, to which `conjNormalCoeff` and its naturality apply. The evaluation lemma
-- below uses this too.
/-- Translation by `g` on a complex `P` of representations of `G`, as a chain map from the
restriction of `P` to `N` to its restriction along conjugation by `g`. -/
private def conjNormalCoeffChainMap (g : G) :
    ((resFunctor N.subtype).mapHomologicalComplex _).obj P ⟶
      ((resFunctor (MulAut.conjNormal g).toMonoidHom).mapHomologicalComplex _).obj
        (((resFunctor N.subtype).mapHomologicalComplex _).obj P) where
  f p := conjNormalCoeff N (P.X p) g
  comm' p p' _ := conjNormalCoeff_naturality (P.d p p') g

private lemma conjNormalCoeffChainMap_f_hom_apply (g : G) (p : ℕ)
    (x : (((resFunctor N.subtype).mapHomologicalComplex _).obj P).X p) :
    ((conjNormalCoeffChainMap N P g).f p).hom x = (P.X p).ρ g x :=
  conjNormalCoeff_hom_apply N (P.X p) g x

/-- The complex of modules underlying `(A ⊗ P)_N` is the complex of coinvariants of `N` on `A ⊗ P`,
formed from the restrictions of `A` and `P` to `N`. -/
def forgetHochschildSerreComplexIso :
    ((forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat.{u} k)).mapHomologicalComplex _).obj
        ((hochschildSerreComplex N P).obj A) ≅
      (((resFunctor N.subtype).mapHomologicalComplex _).obj P).coinvariantsTensorObj
        (res N.subtype A) :=
  -- The terms and the differentials of the two complexes agree by definition.
  Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun _ _ _ ↦
    (Category.id_comp _).trans (Category.comp_id _).symm

/-- The identification of the complex of modules underlying `(A ⊗ P)_N` with the complex of
coinvariants of `N` is the identity in each degree. -/
@[simp]
lemma forgetHochschildSerreComplexIso_hom_f (p : ℕ) :
    (forgetHochschildSerreComplexIso N P A).hom.f p = 𝟙 _ :=
  (rfl)

/-- The inverse of the identification of the complex of modules underlying `(A ⊗ P)_N` with the
complex of coinvariants of `N` is the identity in each degree. -/
@[simp]
lemma forgetHochschildSerreComplexIso_inv_f (p : ℕ) :
    (forgetHochschildSerreComplexIso N P A).inv.f p = 𝟙 _ :=
  (rfl)

/-- The action of the class of `g` on `(A ⊗ P)_N` is `[a ⊗ x] ↦ [g a ⊗ g x]`. -/
private lemma repTranslation_comp_forgetHochschildSerreComplexIso_hom (g : G) :
    ((hochschildSerreComplex N P).obj A).repTranslation (g : G ⧸ N) ≫
        (forgetHochschildSerreComplexIso N P A).hom =
      (forgetHochschildSerreComplexIso N P A).hom ≫
        (MulAut.conjNormal g).toMonoidHom.coinvariantsTensorChainMap (conjNormalCoeff N A g)
          (conjNormalCoeffChainMap N P g) := by
  ext p : 1
  rw [comp_f, comp_f, forgetHochschildSerreComplexIso_hom_f, repTranslation_f]
  refine ModuleCat.hom_ext (Representation.Coinvariants.hom_ext (TensorProduct.ext' fun a x ↦ ?_))
  have h := (MulAut.conjNormal g).toMonoidHom.coinvariantsTensorChainMap_f_mk
    (conjNormalCoeff N A g) (conjNormalCoeffChainMap N P g) p a x
  have ha : (conjNormalCoeff N A g).hom a = A.ρ g a := conjNormalCoeff_hom_apply N A g a
  have hx : ((conjNormalCoeffChainMap N P g).f p).hom x = (P.X p).ρ g x :=
    conjNormalCoeffChainMap_f_hom_apply N P g p x
  rw [ha, hx] at h
  -- Both composites send `[a ⊗ x]` to `[g a ⊗ g x]`. The identities in degree `p` are discharged by
  -- unfolding, since their source and target are two presentations of the module `(A ⊗ P_p)_N`.
  exact (hochschildSerreComplex_obj_X_ρ_mk N P A p g a x).trans h.symm

variable {A} in
/-- The identification of the complex of modules underlying `(A ⊗ P)_N` with the complex of
coinvariants of `N` is natural in the representation. -/
@[reassoc]
lemma forgetHochschildSerreComplexIso_hom_naturality {B : Rep.{u} k G} (f : A ⟶ B) :
    ((forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat.{u} k)).mapHomologicalComplex _).map
        ((hochschildSerreComplex N P).map f) ≫
        (forgetHochschildSerreComplexIso N P B).hom =
      (forgetHochschildSerreComplexIso N P A).hom ≫
        (NatTrans.mapHomologicalComplex ((coinvariantsTensor k N).map
          ((resFunctor N.subtype).map f)) _).app
            (((resFunctor N.subtype).mapHomologicalComplex _).obj P) :=
  -- In each degree both composites are the map `[a ⊗ x] ↦ [f a ⊗ x]` by definition.
  hom_ext _ _ fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

end Restriction

section Homology

variable (P : ProjectiveResolution (Rep.trivial k G k)) (A : Rep.{u} k G)

/-- Translation by `g` commutes with the augmentation, as `G` acts trivially on `k`. -/
private lemma conjNormalCoeffChainMap_f_zero_comp_π (g : G) :
    (conjNormalCoeffChainMap N P.complex g).f 0 ≫ (resFunctor (MulAut.conjNormal g).toMonoidHom).map
        (((resFunctor N.subtype).mapProjectiveResolution P).π.f 0) =
      ((resFunctor N.subtype).mapProjectiveResolution P).π.f 0 := by
  rw [Functor.mapProjectiveResolution_π_f_zero]
  ext x
  -- The target of `P.π.f 0` is the degree `0` of a single complex, which is the trivial
  -- representation `k` by definition; so `g` acts on it as the identity.
  exact (congrArg (P.π.f 0).hom (conjNormalCoeffChainMap_f_hom_apply N P.complex g 0 x)).trans
    (hom_comm_apply (P.π.f 0) g x)

/-- The module underlying the homology of `(A ⊗ P)_N` is the homology of `N`. -/
private def forgetHomologyHochschildSerreComplexIso (q : ℕ) :
    (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat.{u} k)).obj
        (((hochschildSerreComplex N P.complex).obj A).homology q) ≅
      groupHomology (res N.subtype A) q :=
  (((forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat.{u} k)).mapHomologicalComplexCompHomologyFunctorIso
      (ComplexShape.down ℕ) q).app ((hochschildSerreComplex N P.complex).obj A)).symm ≪≫
    homologyMapIso (forgetHochschildSerreComplexIso N P.complex A) q ≪≫
      (groupHomologyIso (res N.subtype A) q
        ((resFunctor N.subtype).mapProjectiveResolution P)).symm

private lemma ρ_comp_forgetHomologyHochschildSerreComplexIso_hom (q : ℕ) (g : G) :
    ModuleCat.ofHom ((((hochschildSerreComplex N P.complex).obj A).homology q).ρ (g : G ⧸ N)) ≫
        (forgetHomologyHochschildSerreComplexIso N P A q).hom =
      (forgetHomologyHochschildSerreComplexIso N P A q).hom ≫ conjNormalMap N A g q := by
  have h₁ := homologyMap_repTranslation_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
    ((hochschildSerreComplex N P.complex).obj A) (g : G ⧸ N) q
  rw [← Iso.app_hom, ← Iso.inv_comp_eq] at h₁
  have h₂ := congrArg (homologyMap · q)
    (repTranslation_comp_forgetHochschildSerreComplexIso_hom N P.complex A g)
  simp only [homologyMap_comp] at h₂
  have h₃ := (MulAut.conjNormal g).toMonoidHom.groupHomologyIso_inv_naturality
    (conjNormalCoeff N A g) ((resFunctor N.subtype).mapProjectiveResolution P)
    ((resFunctor N.subtype).mapProjectiveResolution P) (conjNormalCoeffChainMap N P.complex g)
    (conjNormalCoeffChainMap_f_zero_comp_π N P g) q
  simp only [forgetHomologyHochschildSerreComplexIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, conjNormalMap_def]
  rw [← h₁, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  -- `h₂` is about the restriction of `P.complex` to `N`, and `h₃` is about the complex of the
  -- restricted resolution. These agree by definition (`Functor.mapProjectiveResolution_complex`),
  -- but not syntactically, so that the last two isomorphisms in the goal are composed only by
  -- unfolding.
  exact congrArg (_ ≫ ·) (((reassoc_of% h₂) _).trans (congrArg (_ ≫ ·) h₃))

/-- **The homology of the Hochschild–Serre complex is the homology of `N`**: for a projective
resolution `P` of the trivial representation of `G`, the homology in degree `q` of `(A ⊗ P)_N` is
`H_q(N, A)` with the conjugation action of `G ⧸ N`. -/
def homologyHochschildSerreComplexIso (q : ℕ) :
    ((hochschildSerreComplex N P.complex).obj A).homology q ≅
      (quotientConjNormalFunctor k N q).obj A :=
  mkIso <| .mk (forgetHomologyHochschildSerreComplexIso N P A q).toLinearEquiv fun g ↦ by
    induction g using QuotientGroup.induction_on with | H g => ?_
    rw [quotientConjNormalRepresentation_mk, conjNormalRepresentation_apply]
    -- The linear map underlying `Iso.toLinearEquiv` is the one underlying `Iso.hom`, by definition.
    exact congrArg ModuleCat.Hom.hom (ρ_comp_forgetHomologyHochschildSerreComplexIso_hom N P A q g)

/-- The linear map underlying the identification of the homology of `(A ⊗ P)_N` with `H_q(N, A)`:
the homology of `(A ⊗ P)_N` is that of the underlying complex of modules, which is the complex
computing the homology of `N` from the restriction of `P` to `N`. -/
lemma forget₂_map_homologyHochschildSerreComplexIso_hom (q : ℕ) :
    (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat.{u} k)).map
        (homologyHochschildSerreComplexIso N P A q).hom ≫
          (quotientConjNormalFunctorCompForget₂Iso k N q).hom.app A =
      ((forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat.{u} k)).mapHomologicalComplexCompHomologyFunctorIso
          (ComplexShape.down ℕ) q).inv.app ((hochschildSerreComplex N P.complex).obj A) ≫
        homologyMap (forgetHochschildSerreComplexIso N P.complex A).hom q ≫
          (groupHomologyIso (res N.subtype A) q
            ((resFunctor N.subtype).mapProjectiveResolution P)).inv :=
  -- The second map on the left is the identity, and the first is the right-hand side by definition.
  (congrArg (_ ≫ ·) (quotientConjNormalFunctorCompForget₂Iso_hom_app N A q)).trans
    (Category.comp_id _)

variable {A} in
/-- The identification of the homology of the Hochschild–Serre complex with the homology of `N` is
natural in the representation. -/
@[reassoc]
theorem homologyHochschildSerreComplexIso_hom_naturality {B : Rep.{u} k G} (f : A ⟶ B) (q : ℕ) :
    homologyMap ((hochschildSerreComplex N P.complex).map f) q ≫
        (homologyHochschildSerreComplexIso N P B q).hom =
      (homologyHochschildSerreComplexIso N P A q).hom ≫
        (quotientConjNormalFunctor k N q).map f := by
  have h₁ := (forget₂ (Rep.{u} k (G ⧸ N))
    (ModuleCat.{u} k)).map_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_inv
      _ _ (forgetHochschildSerreComplexIso N P.complex A)
      (forgetHochschildSerreComplexIso N P.complex B)
      (forgetHochschildSerreComplexIso_hom_naturality N P.complex f) q
  have h₂ := groupHomologyIso_inv_naturality ((resFunctor N.subtype).map f) q
    ((resFunctor N.subtype).mapProjectiveResolution P)
  have h₃ := (quotientConjNormalFunctorCompForget₂Iso k N q).hom.naturality f
  rw [Functor.comp_map, Functor.comp_map, functor_map] at h₃
  apply (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat.{u} k)).map_injective
  rw [← cancel_mono ((quotientConjNormalFunctorCompForget₂Iso k N q).hom.app B), Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, h₃,
    forget₂_map_homologyHochschildSerreComplexIso_hom,
    reassoc_of% forget₂_map_homologyHochschildSerreComplexIso_hom N P A q]
  -- `h₁` is about the restriction of `P.complex` to `N`, and `h₂` is about the complex of the
  -- restricted resolution. These agree by definition (`Functor.mapProjectiveResolution_complex`).
  exact ((reassoc_of% h₁) _).trans
    (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm))

end Homology

section SpectralSequence

variable (A : Rep.{u} k G)

/-- The **homological Hochschild–Serre spectral sequence** of a normal subgroup `N` of `G` with
coefficients in a representation `A` of `G`. Its object at `(-q - 2p, p)` on the page numbered `3`
is `H_p(G ⧸ N, H_q(N, A))`
(`TauCeti.groupHomology.hochschildSerreSpectralSequenceSecondPageXIso`), and it converges to
`H_(p+q)(G, A)` (`TauCeti.groupHomology.hochschildSerreSpectralSequenceAbutmentIso`). -/
abbrev hochschildSerreSpectralSequence :=
  ((hochschildSerreComplex N (barResolution k G).complex).obj
    A).groupHyperhomologySecondSpectralSequence

/-- **The second page of the Hochschild–Serre spectral sequence**:
`E²_(p,q) = H_p(G ⧸ N, H_q(N, A))`, where `G ⧸ N` acts on `H_q(N, A)` by conjugation, at the
position `(-q - 2p, p)` of Mathlib's cohomological indexing. -/
def hochschildSerreSpectralSequenceSecondPageXIso (p q : ℕ) :
    ((hochschildSerreSpectralSequence N A).page 3).X (-(q : ℤ) - 2 * p, p) ≅
      groupHomology ((quotientConjNormalFunctor k N q).obj A) p :=
  groupHyperhomologySecondSpectralSequenceSecondPageXIso _ p q ≪≫
    (functor k (G ⧸ N) p).mapIso (homologyHochschildSerreComplexIso N (barResolution k G) A q)

/-- The identification of the second page of the Hochschild–Serre spectral sequence is that of the
second spectral sequence of hyperhomology, followed by the identification of the homology of the
Hochschild–Serre complex with the homology of `N`. -/
lemma hochschildSerreSpectralSequenceSecondPageXIso_eq (p q : ℕ) :
    hochschildSerreSpectralSequenceSecondPageXIso N A p q =
      groupHyperhomologySecondSpectralSequenceSecondPageXIso _ p q ≪≫
        (functor k (G ⧸ N) p).mapIso
          (homologyHochschildSerreComplexIso N (barResolution k G) A q) :=
  (rfl)

/-- **The abutment of the Hochschild–Serre spectral sequence** in degree `-n` is `H_n(G, A)`. -/
def hochschildSerreSpectralSequenceAbutmentIso (n : ℕ) :
    ((hochschildSerreComplex N (barResolution k G).complex).obj
      A).groupHyperhomologyBicomplex.flip.flip.rowFiltrationSpectralObject.abutment (-n) ≅
      groupHomology A n :=
  groupHyperhomologySecondSpectralSequenceAbutmentIso _ n ≪≫
    groupHyperhomologyHochschildSerreComplexIso N (barResolution k G) A n

/-- The identification of the abutment of the Hochschild–Serre spectral sequence is that of the
second spectral sequence of hyperhomology, followed by the identification of the hyperhomology of
the Hochschild–Serre complex with the homology of `G`. -/
lemma hochschildSerreSpectralSequenceAbutmentIso_eq (n : ℕ) :
    hochschildSerreSpectralSequenceAbutmentIso N A n =
      groupHyperhomologySecondSpectralSequenceAbutmentIso _ n ≪≫
        groupHyperhomologyHochschildSerreComplexIso N (barResolution k G) A n :=
  (rfl)

/-- **Vanishing from the Hochschild–Serre spectral sequence.** If `H_p(G ⧸ N, H_q(N, A)) = 0`
whenever `p + q = n`, then `H_n(G, A) = 0`. -/
theorem isZero_groupHomology_of_isZero_groupHomology_quotientConjNormalFunctor (n : ℕ)
    (h : ∀ p q, p + q = n → IsZero (groupHomology ((quotientConjNormalFunctor k N q).obj A) p)) :
    IsZero (groupHomology A n) :=
  (isZero_groupHyperhomology_of_isZero_groupHomology _ n fun p q hpq ↦ (h p q hpq).of_iso
    ((functor k (G ⧸ N) p).mapIso
      (homologyHochschildSerreComplexIso N (barResolution k G) A q))).of_iso
    (groupHyperhomologyHochschildSerreComplexIso N (barResolution k G) A n).symm

variable {A} {B : Rep.{u} k G} (f : A ⟶ B)

/-- The morphism of Hochschild–Serre spectral sequences induced by a morphism of representations
of `G`. -/
abbrev hochschildSerreSpectralSequenceMap :
    hochschildSerreSpectralSequence N A ⟶ hochschildSerreSpectralSequence N B :=
  groupHyperhomologySecondSpectralSequenceMap
    ((hochschildSerreComplex N (barResolution k G).complex).map f)

@[simp]
lemma hochschildSerreSpectralSequenceMap_id :
    hochschildSerreSpectralSequenceMap N (𝟙 A) = 𝟙 (hochschildSerreSpectralSequence N A) := by
  rw [hochschildSerreSpectralSequenceMap, CategoryTheory.Functor.map_id,
    groupHyperhomologySecondSpectralSequenceMap_id]

@[simp, reassoc]
lemma hochschildSerreSpectralSequenceMap_comp {D : Rep.{u} k G} (g : B ⟶ D) :
    hochschildSerreSpectralSequenceMap N (f ≫ g) =
      hochschildSerreSpectralSequenceMap N f ≫ hochschildSerreSpectralSequenceMap N g := by
  rw [hochschildSerreSpectralSequenceMap, CategoryTheory.Functor.map_comp,
    groupHyperhomologySecondSpectralSequenceMap_comp]

/-- **Naturality of the second page.** The morphism of Hochschild–Serre spectral sequences induced
by `f : A ⟶ B` is, on `E²_(p,q)`, the map `H_p(G ⧸ N, H_q(N, A)) ⟶ H_p(G ⧸ N, H_q(N, B))` induced
by the map `H_q(N, A) ⟶ H_q(N, B)` of representations of `G ⧸ N`. -/
@[reassoc]
theorem hochschildSerreSpectralSequenceSecondPageXIso_hom_naturality (p q : ℕ) :
    ((hochschildSerreSpectralSequenceMap N f).hom 3).f (-(q : ℤ) - 2 * p, p) ≫
        (hochschildSerreSpectralSequenceSecondPageXIso N B p q).hom =
      (hochschildSerreSpectralSequenceSecondPageXIso N A p q).hom ≫
        (functor k (G ⧸ N) p).map ((quotientConjNormalFunctor k N q).map f) := by
  simp only [hochschildSerreSpectralSequenceSecondPageXIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, groupHyperhomologySecondSpectralSequenceSecondPageXIso_hom_naturality_assoc]
  rw [← Functor.map_comp, homologyHochschildSerreComplexIso_hom_naturality, Functor.map_comp]

/-- **Naturality of the abutment.** The morphism of spectral objects induced by `f : A ⟶ B` is, on
the abutment in degree `-n`, the map `H_n(G, A) ⟶ H_n(G, B)` induced by `f`. -/
@[reassoc]
theorem hochschildSerreSpectralSequenceAbutmentIso_hom_naturality (n : ℕ) :
    ((HomologicalComplex₂.columnFiltrationSpectralObjectMap (groupHyperhomologyBicomplexFlipMap
        ((hochschildSerreComplex N (barResolution k G).complex).map f))).hom (-n)).app
          (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (hochschildSerreSpectralSequenceAbutmentIso N B n).hom =
      (hochschildSerreSpectralSequenceAbutmentIso N A n).hom ≫
        groupHomology.map (MonoidHom.id G) f n := by
  simp only [hochschildSerreSpectralSequenceAbutmentIso, Iso.trans_hom, Category.assoc]
  rw [groupHyperhomologySecondSpectralSequenceAbutmentIso_hom_naturality_assoc,
    groupHyperhomologyHochschildSerreComplexIso_hom_naturality]

end SpectralSequence

end TauCeti.groupHomology
