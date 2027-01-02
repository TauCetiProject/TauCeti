/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.SecondPage
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Naturality

/-!
# The second spectral sequence of group hyperhomology

Let `C` be a chain complex of representations of a group `G`, concentrated in degrees `≥ 0`, and
`P` the bar resolution of the trivial representation. The group hyperhomology `H_n(G; C)` is the
homology of the total complex of the bicomplex `(C_p ⊗ P_q)_G`. Filtering by the degree of `C`
gives the spectral sequence `E¹_(p,q) = H_q(G, C_p) ⇒ H_(p+q)(G; C)`
(`HomologicalComplex.groupHyperhomologySpectralSequence`). This file constructs the spectral
sequence of the other filtration, by the degree of `P`,

`E²_(p,q) = H_p(G, H_q(C)) ⇒ H_(p+q)(G; C)`.

Since `P_p` is projective, the functor `(- ⊗ P_p)_G` is exact, so the homology in degree `q` of the
row `(C_• ⊗ P_p)_G` is `(H_q(C) ⊗ P_p)_G`
(`HomologicalComplex.groupHyperhomologyBicomplexRowHomologyIso`). As `p` varies these form the
complex computing the homology of `G` with coefficients in `H_q(C)`, whence the second page.

In Mathlib's numbering of the pages `E²` is the page `3`, and the term at `(p, q)` sits at the
position `(-q - 2p, p)`. The abutment in degree `-n` is `H_n(G; C)`. The filtration is finite in
each degree, by the general results on the column filtration of a bicomplex
(`HomologicalComplex₂.columnFiltrationSpectralSequence`), of which this is an instance.

## Main definitions

* `HomologicalComplex.groupHyperhomologySecondSpectralSequence`: the spectral sequence.
* `HomologicalComplex.groupHyperhomologySecondSpectralSequenceSecondPageXIso`: its second page is
  `H_p(G, H_q(C))`.
* `HomologicalComplex.groupHyperhomologySecondSpectralSequenceAbutmentIso`: its abutment is
  `H_(p+q)(G; C)`.
* `HomologicalComplex.groupHyperhomologySecondSpectralSequenceMap`: the morphism of spectral
  sequences induced by a chain map `C ⟶ C'`.

## Main results

* `HomologicalComplex.groupHyperhomologySecondSpectralSequenceSecondPageXIso_hom_naturality`,
  `HomologicalComplex.groupHyperhomologySecondSpectralSequenceAbutmentIso_hom_naturality`: the
  identifications of the second page and of the abutment are natural in `C`.
* `HomologicalComplex.isZero_groupHyperhomology_of_isZero_groupHomology`: `H_n(G; C) = 0` if
  `H_p(G, H_q(C)) = 0` whenever `p + q = n`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Section VII.5.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 6.1.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

variable {k G : Type u} [CommRing k] [Group G]

namespace HomologicalComplex

section Rows

variable (C : ChainComplex (Rep.{u} k G) ℕ) {C' : ChainComplex (Rep.{u} k G) ℕ} (φ : C ⟶ C')

/-- The row `p` of the bicomplex computing group hyperhomology is the image of `C` under the functor
`(- ⊗ P_p)_G`. -/
def groupHyperhomologyBicomplexFlipXIso (p : ℕ) :
    C.groupHyperhomologyBicomplex.flip.X p ≅
      (((Rep.coinvariantsTensor k G).flip.obj ((Rep.barComplex k G).X p)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj C :=
  Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by intros; simp)

/-- The identification of a row of the bicomplex computing group hyperhomology is the identity in
each degree. -/
@[simp]
lemma groupHyperhomologyBicomplexFlipXIso_hom_f (p q : ℕ) :
    (C.groupHyperhomologyBicomplexFlipXIso p).hom.f q = 𝟙 _ :=
  (rfl)

/-- The inverse of the identification of a row of the bicomplex computing group hyperhomology is the
identity in each degree. -/
@[simp]
lemma groupHyperhomologyBicomplexFlipXIso_inv_f (p q : ℕ) :
    (C.groupHyperhomologyBicomplexFlipXIso p).inv.f q = 𝟙 _ :=
  (rfl)

/-- Under the identification of the rows, the differential between the rows of the bicomplex
computing group hyperhomology is induced by the differential of the bar resolution. -/
@[reassoc]
lemma flip_d_comp_groupHyperhomologyBicomplexFlipXIso_hom (p p' : ℕ) :
    C.groupHyperhomologyBicomplex.flip.d p p' ≫
        (C.groupHyperhomologyBicomplexFlipXIso p').hom =
      (C.groupHyperhomologyBicomplexFlipXIso p).hom ≫
        (NatTrans.mapHomologicalComplex ((Rep.coinvariantsTensor k G).flip.map
          ((Rep.barComplex k G).d p p')) (ComplexShape.down ℕ)).app C := by
  ext q : 1
  simp

/-- The homology in degree `q` of the row `p` of the bicomplex `(C_q ⊗ P_p)_G` computing group
hyperhomology is `(H_q(C) ⊗ P_p)_G`, the term of degree `p` of the complex computing
`H_•(G, H_q(C))`: the representation `P_p` is projective, so `(- ⊗ P_p)_G` is exact. -/
def groupHyperhomologyBicomplexRowHomologyIso (p q : ℕ) :
    (C.groupHyperhomologyBicomplex.flip.X p).homology q ≅
      ((Rep.barComplex k G).coinvariantsTensorObj (C.homology q)).X p :=
  homologyMapIso (C.groupHyperhomologyBicomplexFlipXIso p) q ≪≫
    (((Rep.coinvariantsTensor k G).flip.obj
      ((Rep.barComplex k G).X p)).mapHomologicalComplexCompHomologyFunctorIso _ q).app C

/-- The identification of the homology of a row is the comparison of homology with the exact functor
`(- ⊗ P_p)_G`, after the identification of the row with the image of `C`. -/
lemma groupHyperhomologyBicomplexRowHomologyIso_eq (p q : ℕ) :
    C.groupHyperhomologyBicomplexRowHomologyIso p q =
      homologyMapIso (C.groupHyperhomologyBicomplexFlipXIso p) q ≪≫
        (((Rep.coinvariantsTensor k G).flip.obj
          ((Rep.barComplex k G).X p)).mapHomologicalComplexCompHomologyFunctorIso _ q).app C :=
  (rfl)

/-- On the homology of the rows, the differential of the bar resolution induces the differential of
the complex `(H_q(C) ⊗ P_•)_G`. -/
@[reassoc]
lemma homologyMap_flip_d_comp_groupHyperhomologyBicomplexRowHomologyIso_hom (p p' q : ℕ) :
    homologyMap (C.groupHyperhomologyBicomplex.flip.d p p') q ≫
        (C.groupHyperhomologyBicomplexRowHomologyIso p' q).hom =
      (C.groupHyperhomologyBicomplexRowHomologyIso p q).hom ≫
        ((Rep.barComplex k G).coinvariantsTensorObj (C.homology q)).d p p' := by
  have h := NatTrans.app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app
    (ComplexShape.down ℕ) q ((Rep.coinvariantsTensor k G).flip.map ((Rep.barComplex k G).d p p')) C
  rw [← Iso.app_inv, ← Iso.app_inv, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at h
  simp only [groupHyperhomologyBicomplexRowHomologyIso, Iso.trans_hom, homologyMapIso_hom,
    ← homologyMap_comp_assoc, flip_d_comp_groupHyperhomologyBicomplexFlipXIso_hom, Category.assoc]
  rw [homologyMap_comp, Category.assoc, ← h]
  -- The component at `H_q(C)` of `(- ⊗ d)_G` is by definition the differential of
  -- `(H_q(C) ⊗ P_•)_G`.
  rfl

variable {C}

/-- The morphism of the flipped bicomplexes computing group hyperhomology induced by a chain map
`φ : C ⟶ C'`. -/
abbrev groupHyperhomologyBicomplexFlipMap :
    C.groupHyperhomologyBicomplex.flip ⟶ C'.groupHyperhomologyBicomplex.flip :=
  (HomologicalComplex₂.flipFunctor _ _ _).map ((groupHyperhomologyBicomplexFunctor k G).map φ)

@[simp]
lemma groupHyperhomologyBicomplexFlipMap_id :
    groupHyperhomologyBicomplexFlipMap (𝟙 C) = 𝟙 C.groupHyperhomologyBicomplex.flip := by
  rw [groupHyperhomologyBicomplexFlipMap, CategoryTheory.Functor.map_id]
  exact CategoryTheory.Functor.map_id _ _

@[simp, reassoc]
lemma groupHyperhomologyBicomplexFlipMap_comp {C'' : ChainComplex (Rep.{u} k G) ℕ} (ψ : C' ⟶ C'') :
    groupHyperhomologyBicomplexFlipMap (φ ≫ ψ) =
      groupHyperhomologyBicomplexFlipMap φ ≫ groupHyperhomologyBicomplexFlipMap ψ := by
  rw [groupHyperhomologyBicomplexFlipMap, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]

/-- The identification of the rows of the bicomplex computing group hyperhomology is natural in the
complex of coefficients. -/
@[reassoc]
lemma groupHyperhomologyBicomplexFlipXIso_hom_naturality (p : ℕ) :
    (groupHyperhomologyBicomplexFlipMap φ).f p ≫
        (C'.groupHyperhomologyBicomplexFlipXIso p).hom =
      (C.groupHyperhomologyBicomplexFlipXIso p).hom ≫
        (((Rep.coinvariantsTensor k G).flip.obj ((Rep.barComplex k G).X p)).mapHomologicalComplex
          (ComplexShape.down ℕ)).map φ := by
  ext q : 1
  simp

/-- The identification of the homology of the rows is natural in the complex of coefficients. -/
@[reassoc]
lemma groupHyperhomologyBicomplexRowHomologyIso_hom_naturality (p q : ℕ) :
    homologyMap ((groupHyperhomologyBicomplexFlipMap φ).f p) q ≫
        (C'.groupHyperhomologyBicomplexRowHomologyIso p q).hom =
      (C.groupHyperhomologyBicomplexRowHomologyIso p q).hom ≫
        ((Rep.barComplex k G).coinvariantsTensorFunctor.map (homologyMap φ q)).f p := by
  simp only [groupHyperhomologyBicomplexRowHomologyIso, Iso.trans_hom, homologyMapIso_hom,
    ← homologyMap_comp_assoc, groupHyperhomologyBicomplexFlipXIso_hom_naturality,
    Category.assoc]
  have h := (((Rep.coinvariantsTensor k G).flip.obj
    ((Rep.barComplex k G).X p)).mapHomologicalComplexCompHomologyFunctorIso
      (ComplexShape.down ℕ) q).hom.naturality φ
  simp only [Functor.comp_map, homologyFunctor_map] at h
  rw [homologyMap_comp, Category.assoc, Iso.app_hom, h]
  -- The component at `H_q(φ)` of `(- ⊗ P_p)_G` is by definition the degree `p` of the map induced
  -- by `H_q(φ)` on the complexes `(- ⊗ P_•)_G`.
  rfl

end Rows

section SpectralSequence

variable (C : ChainComplex (Rep.{u} k G) ℕ)

/-- The **second spectral sequence of group hyperhomology**, obtained by filtering `(C_q ⊗ P_p)_G`
by the degree `p` of the bar resolution `P`. Its object at `(-q - 2p, p)` on the page numbered `3`
is `H_p(G, H_q(C))`
(`HomologicalComplex.groupHyperhomologySecondSpectralSequenceSecondPageXIso`), and it converges to
`H_(p+q)(G; C)` (`HomologicalComplex.groupHyperhomologySecondSpectralSequenceAbutmentIso`). -/
abbrev groupHyperhomologySecondSpectralSequence :=
  C.groupHyperhomologyBicomplex.flip.columnFiltrationSpectralSequence

/-- The complex of the homologies in degree `q` of the rows of the bicomplex computing group
hyperhomology is the complex `(H_q(C) ⊗ P_•)_G`. -/
def groupHyperhomologyBicomplexRowsHomologyIso (q : ℕ) :
    ((homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) q).mapHomologicalComplex _).obj
        C.groupHyperhomologyBicomplex.flip ≅
      (Rep.barResolution k G).complex.coinvariantsTensorObj (C.homology q) :=
  Hom.isoOfComponents (fun p ↦ C.groupHyperhomologyBicomplexRowHomologyIso p q) fun p p' _ ↦
    (C.homologyMap_flip_d_comp_groupHyperhomologyBicomplexRowHomologyIso_hom p p' q).symm

/-- In degree `p`, the identification of the complex of the homologies of the rows is that of the
homology of the row `p`. -/
@[simp]
lemma groupHyperhomologyBicomplexRowsHomologyIso_hom_f (p q : ℕ) :
    (C.groupHyperhomologyBicomplexRowsHomologyIso q).hom.f p =
      (C.groupHyperhomologyBicomplexRowHomologyIso p q).hom :=
  (rfl)

/-- In degree `p`, the inverse of the identification of the complex of the homologies of the rows is
that of the homology of the row `p`. -/
@[simp]
lemma groupHyperhomologyBicomplexRowsHomologyIso_inv_f (p q : ℕ) :
    (C.groupHyperhomologyBicomplexRowsHomologyIso q).inv.f p =
      (C.groupHyperhomologyBicomplexRowHomologyIso p q).inv :=
  (rfl)

/-- **The second page of the second spectral sequence of group hyperhomology**:
`E²_(p,q) = H_p(G, H_q(C))`, at the position `(-q - 2p, p)` of Mathlib's cohomological indexing. -/
def groupHyperhomologySecondSpectralSequenceSecondPageXIso (p q : ℕ) :
    (C.groupHyperhomologySecondSpectralSequence.page 3).X (-(q : ℤ) - 2 * p, p) ≅
      groupHomology (C.homology q) p :=
  C.groupHyperhomologyBicomplex.flip.columnFiltrationSpectralSequenceSecondPageXIso p q ≪≫
    homologyMapIso (C.groupHyperhomologyBicomplexRowsHomologyIso q) p ≪≫
      (groupHomologyIso (C.homology q) p (Rep.barResolution k G)).symm

/-- The identification of the second page of the second spectral sequence of group hyperhomology is
that of the column filtration of the flipped bicomplex, followed by the identification of the
complex of the homologies of the rows with the complex computing `H_•(G, H_q(C))`. -/
lemma groupHyperhomologySecondSpectralSequenceSecondPageXIso_eq (p q : ℕ) :
    C.groupHyperhomologySecondSpectralSequenceSecondPageXIso p q =
      C.groupHyperhomologyBicomplex.flip.columnFiltrationSpectralSequenceSecondPageXIso p q ≪≫
        homologyMapIso (C.groupHyperhomologyBicomplexRowsHomologyIso q) p ≪≫
          (groupHomologyIso (C.homology q) p (Rep.barResolution k G)).symm :=
  (rfl)

/-- The abutment of the second spectral sequence of group hyperhomology in degree `-n` is
`H_n(G; C)`. -/
def groupHyperhomologySecondSpectralSequenceAbutmentIso (n : ℕ) :
    C.groupHyperhomologyBicomplex.flip.flip.rowFiltrationSpectralObject.abutment (-n) ≅
      C.groupHyperhomology n :=
  C.groupHyperhomologyBicomplex.flip.columnFiltrationAbutmentIso n ≪≫
    homologyMapIso (C.groupHyperhomologyBicomplex.totalFlipIso (ComplexShape.down ℕ)) n

/-- The identification of the abutment of the second spectral sequence of group hyperhomology is
that of the column filtration of the flipped bicomplex, followed by the identification of the total
complexes of the bicomplex and of its flip. -/
lemma groupHyperhomologySecondSpectralSequenceAbutmentIso_eq (n : ℕ) :
    C.groupHyperhomologySecondSpectralSequenceAbutmentIso n =
      C.groupHyperhomologyBicomplex.flip.columnFiltrationAbutmentIso n ≪≫
        homologyMapIso (C.groupHyperhomologyBicomplex.totalFlipIso (ComplexShape.down ℕ)) n :=
  (rfl)

/-- **Vanishing of group hyperhomology from the second page.** If `H_p(G, H_q(C)) = 0` whenever
`p + q = n`, then `H_n(G; C) = 0`. -/
theorem isZero_groupHyperhomology_of_isZero_groupHomology (n : ℕ)
    (h : ∀ p q, p + q = n → IsZero (groupHomology (C.homology q) p)) :
    IsZero (C.groupHyperhomology n) :=
  (C.groupHyperhomologyBicomplex.flip.isZero_total_homology_of_isZero_columnFiltration_page 3
    (by norm_num) n fun p q hpq ↦ (h p q hpq).of_iso
      (C.groupHyperhomologySecondSpectralSequenceSecondPageXIso p q)).of_iso
    (homologyMapIso (C.groupHyperhomologyBicomplex.totalFlipIso (ComplexShape.down ℕ)) n).symm

end SpectralSequence

section Naturality

variable {C C' : ChainComplex (Rep.{u} k G) ℕ} (φ : C ⟶ C')

/-- The morphism of the second spectral sequences of group hyperhomology induced by a chain map
`φ : C ⟶ C'`. -/
abbrev groupHyperhomologySecondSpectralSequenceMap :
    C.groupHyperhomologySecondSpectralSequence ⟶ C'.groupHyperhomologySecondSpectralSequence :=
  HomologicalComplex₂.columnFiltrationSpectralSequenceMap (groupHyperhomologyBicomplexFlipMap φ)

@[simp]
lemma groupHyperhomologySecondSpectralSequenceMap_id :
    groupHyperhomologySecondSpectralSequenceMap (𝟙 C) =
      𝟙 C.groupHyperhomologySecondSpectralSequence := by
  rw [groupHyperhomologySecondSpectralSequenceMap, groupHyperhomologyBicomplexFlipMap_id,
    HomologicalComplex₂.columnFiltrationSpectralSequenceMap_id]

@[simp, reassoc]
lemma groupHyperhomologySecondSpectralSequenceMap_comp {C'' : ChainComplex (Rep.{u} k G) ℕ}
    (ψ : C' ⟶ C'') :
    groupHyperhomologySecondSpectralSequenceMap (φ ≫ ψ) =
      groupHyperhomologySecondSpectralSequenceMap φ ≫
        groupHyperhomologySecondSpectralSequenceMap ψ := by
  rw [groupHyperhomologySecondSpectralSequenceMap, groupHyperhomologyBicomplexFlipMap_comp,
    HomologicalComplex₂.columnFiltrationSpectralSequenceMap_comp]

/-- The identification of the complex of the homologies of the rows with the complex
`(H_q(C) ⊗ P_•)_G` is natural in the complex of coefficients. -/
@[reassoc]
lemma groupHyperhomologyBicomplexRowsHomologyIso_hom_naturality (q : ℕ) :
    ((homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) q).mapHomologicalComplex _).map
        (groupHyperhomologyBicomplexFlipMap φ) ≫
        (C'.groupHyperhomologyBicomplexRowsHomologyIso q).hom =
      (C.groupHyperhomologyBicomplexRowsHomologyIso q).hom ≫
        (Rep.barResolution k G).complex.coinvariantsTensorFunctor.map (homologyMap φ q) :=
  hom_ext _ _ fun p ↦ groupHyperhomologyBicomplexRowHomologyIso_hom_naturality φ p q

/-- **Naturality of the second page.** The morphism of second spectral sequences induced by a chain
map `φ : C ⟶ C'` is, on `E²_(p,q)`, the map `H_p(G, H_q(C)) ⟶ H_p(G, H_q(C'))` induced by the map
`H_q(φ)` of coefficients. -/
@[reassoc]
theorem groupHyperhomologySecondSpectralSequenceSecondPageXIso_hom_naturality (p q : ℕ) :
    ((groupHyperhomologySecondSpectralSequenceMap φ).hom 3).f (-(q : ℤ) - 2 * p, p) ≫
        (C'.groupHyperhomologySecondSpectralSequenceSecondPageXIso p q).hom =
      (C.groupHyperhomologySecondSpectralSequenceSecondPageXIso p q).hom ≫
        (groupHomology.functor k G p).map (homologyMap φ q) := by
  have h := TauCeti.groupHomology.groupHomologyIso_inv_naturality (homologyMap φ q) p
    (Rep.barResolution k G)
  simp only [groupHyperhomologySecondSpectralSequenceSecondPageXIso, Iso.trans_hom, Iso.symm_hom,
    homologyMapIso_hom, Category.assoc,
    HomologicalComplex₂.columnFiltrationSpectralSequenceSecondPageXIso_hom_naturality_assoc]
  rw [← homologyMap_comp_assoc, groupHyperhomologyBicomplexRowsHomologyIso_hom_naturality,
    homologyMap_comp_assoc]
  rw [h, groupHomology.functor_map]

/-- **Naturality of the abutment.** The morphism of spectral objects induced by a chain map
`φ : C ⟶ C'` is, on the abutment in degree `-n`, the map `H_n(G; C) ⟶ H_n(G; C')` induced by
`φ`. -/
@[reassoc]
theorem groupHyperhomologySecondSpectralSequenceAbutmentIso_hom_naturality (n : ℕ) :
    ((HomologicalComplex₂.columnFiltrationSpectralObjectMap
        (groupHyperhomologyBicomplexFlipMap φ)).hom (-n)).app
          (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (C'.groupHyperhomologySecondSpectralSequenceAbutmentIso n).hom =
      (C.groupHyperhomologySecondSpectralSequenceAbutmentIso n).hom ≫
        (groupHyperhomologyFunctor k G n).map φ := by
  rw [groupHyperhomologyFunctor_map, ← total_map_groupHyperhomologyBicomplexFunctor_map]
  simp only [groupHyperhomologySecondSpectralSequenceAbutmentIso, Iso.trans_hom,
    homologyMapIso_hom, Category.assoc,
    HomologicalComplex₂.columnFiltrationSpectralObjectMap_abutment_naturality_assoc]
  rw [← homologyMap_comp, ← homologyMap_comp, HomologicalComplex₂.total_map_flip_totalFlipIso_hom]

end Naturality

end HomologicalComplex
