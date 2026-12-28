/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.SecondPage
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Naturality

/-!
# The first two pages of the spectral sequence of group hyperhomology

Let `C` be a chain complex of representations of a group `G`, concentrated in degrees `≥ 0`. The
spectral sequence of group hyperhomology
(`HomologicalComplex.groupHyperhomologySpectralSequence`) has first page `E¹_(p,q) = H_q(G, C_p)`
and converges to `H_(p+q)(G; C)`. This file identifies its first differential and its second page.

* The differential `d¹ : H_q(G, C_(p+1)) ⟶ H_q(G, C_p)` is `(-1)^q` times the map induced by the
  differential of `C` (`HomologicalComplex.groupHyperhomologySpectralSequence_page_two_d`). The sign
  comes from the total complex of the flipped bicomplex, through which the filtration by the degree
  of `C` is defined: on its summand `(q, p)` the differential of `C` enters with the sign `(-1)^q`.
  `HomologicalComplex.groupHyperhomologySpectralSequence_page_two_d_of_iso` is the same statement
  when the terms of `C` are identified with other representations.
* The second page is `E²_(p,q) = H_p(H_q(G, C_•))`, the homology of the complex obtained from `C` by
  applying `H_q(G, -)` in each degree
  (`HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXIso`). Its row `q = 0` is the
  homology of the complex of coinvariants, `E²_(p,0) = H_p(C_G)`
  (`HomologicalComplex.groupHyperhomologySpectralSequenceSecondPageXRowZeroIso`).

In Mathlib's numbering of the pages, `E¹` is the page `2` and `E²` the page `3`; the term at
`(p, q)` sits at the position `(-q - 2p, p)`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Section VII.5 (the homology of a group with coefficients in a chain complex).
-/

public section

noncomputable section

open CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G]

namespace HomologicalComplex

/-- The identification of the homology of the column `p` of the bicomplex computing group
hyperhomology with the group homology of `C_p` is natural for the differentials of `C`. -/
@[reassoc]
private lemma homologyMap_groupHyperhomologyBicomplex_d (C : ChainComplex (Rep.{u} k G) ℕ)
    (p p' q : ℕ) :
    homologyMap (C.groupHyperhomologyBicomplex.d p p') q ≫
        (homologyMapIso (C.groupHyperhomologyBicomplexXIso p') q ≪≫
          (homologyMapIso (groupHomology.inhomogeneousChainsIso (C.X p')) q).symm).hom =
      (homologyMapIso (C.groupHyperhomologyBicomplexXIso p) q ≪≫
          (homologyMapIso (groupHomology.inhomogeneousChainsIso (C.X p)) q).symm).hom ≫
        groupHomology.map (MonoidHom.id G) (C.d p p') q := by
  have h : (groupHomology.inhomogeneousChainsIso (C.X p)).inv ≫
      groupHomology.chainsMap (MonoidHom.id G) (C.d p p') =
        (Rep.barComplex k G).coinvariantsTensorFunctor.map (C.d p p') ≫
          (groupHomology.inhomogeneousChainsIso (C.X p')).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact TauCeti.groupHomology.inhomogeneousChainsIso_hom_naturality (C.d p p')
  rw [groupHomology.map]
  simp only [Iso.trans_hom, Iso.symm_hom, homologyMapIso_hom, homologyMapIso_inv,
    groupHyperhomologyBicomplex_d, ← homologyMap_comp, Category.assoc, Iso.inv_hom_id_assoc, h]

/-- **The first differential of the spectral sequence of group hyperhomology.** Under the
identifications `HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso` of the first
page with the groups `H_q(G, C_p)`, the differential from `(-q - 2(p + 1), p + 1)` to `(-q - 2p, p)`
is `(-1)^q` times the map induced by the differential `C_(p+1) ⟶ C_p`. -/
theorem groupHyperhomologySpectralSequence_page_two_d (C : ChainComplex (Rep.{u} k G) ℕ)
    (p q : ℕ) :
    (C.groupHyperhomologySpectralSequenceFirstPageXIso (p + 1) q).inv ≫
      (C.groupHyperhomologySpectralSequence.page 2).d
        (-(q : ℤ) - 2 * ((p + 1 : ℕ) : ℤ), (p + 1 : ℕ)) (-(q : ℤ) - 2 * p, p) ≫
      (C.groupHyperhomologySpectralSequenceFirstPageXIso p q).hom =
    ((-1 : ℤ) ^ q) • groupHomology.map (MonoidHom.id G) (C.d (p + 1) p) q := by
  have h := C.groupHyperhomologyBicomplex.columnFiltrationSpectralSequence_page_two_d p q
  rw [groupHyperhomologySpectralSequenceFirstPageXIso_eq,
    groupHyperhomologySpectralSequenceFirstPageXIso_eq, Iso.trans_inv, Iso.trans_hom,
    Category.assoc, reassoc_of% h, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    homologyMap_groupHyperhomologyBicomplex_d, Iso.inv_hom_id_assoc]

/-- The first differential of the spectral sequence of group hyperhomology, for a complex whose
terms in degrees `p + 1` and `p` are identified with representations `M` and `N`. If the
differential of `C` becomes `δ : M ⟶ N`, then the first differential becomes `(-1)^q` times the map
`H_q(G, M) ⟶ H_q(G, N)` induced by `δ`. -/
theorem groupHyperhomologySpectralSequence_page_two_d_of_iso (C : ChainComplex (Rep.{u} k G) ℕ)
    {p : ℕ} {M N : Rep.{u} k G} (e : C.X (p + 1) ≅ M) (e' : C.X p ≅ N) (δ : M ⟶ N)
    (hδ : C.d (p + 1) p = e.hom ≫ δ ≫ e'.inv) (q : ℕ) :
    (C.groupHyperhomologySpectralSequenceFirstPageXIso (p + 1) q ≪≫
        (groupHomology.functor k G q).mapIso e).inv ≫
      (C.groupHyperhomologySpectralSequence.page 2).d
        (-(q : ℤ) - 2 * ((p + 1 : ℕ) : ℤ), (p + 1 : ℕ)) (-(q : ℤ) - 2 * p, p) ≫
      (C.groupHyperhomologySpectralSequenceFirstPageXIso p q ≪≫
        (groupHomology.functor k G q).mapIso e').hom =
    ((-1 : ℤ) ^ q) • groupHomology.map (MonoidHom.id G) δ q := by
  have hd := C.groupHyperhomologySpectralSequence_page_two_d p q
  have hC : (groupHomology.functor k G q).map e.inv ≫
      groupHomology.map (MonoidHom.id G) (C.d (p + 1) p) q ≫
        (groupHomology.functor k G q).map e'.hom = groupHomology.map (MonoidHom.id G) δ q := by
    rw [← groupHomology.functor_map, ← groupHomology.functor_map, ← Functor.map_comp,
      ← Functor.map_comp, hδ]
    simp
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% hd, Preadditive.zsmul_comp, Preadditive.comp_zsmul, hC]

/-- The complex of the homologies in degree `q` of the columns of the bicomplex computing group
hyperhomology is the complex `p ↦ H_q(G, C_p)`. -/
private def groupHyperhomologyBicomplexHomologyIso (C : ChainComplex (Rep.{u} k G) ℕ) (q : ℕ) :
    ((homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) q).mapHomologicalComplex _).obj
        C.groupHyperhomologyBicomplex ≅
      ((groupHomology.functor k G q).mapHomologicalComplex _).obj C :=
  Hom.isoOfComponents (fun p ↦ homologyMapIso (C.groupHyperhomologyBicomplexXIso p) q ≪≫
    (homologyMapIso (groupHomology.inhomogeneousChainsIso (C.X p)) q).symm)
    fun p p' _ ↦ (homologyMap_groupHyperhomologyBicomplex_d C p p' q).symm

/-- **The second page of the spectral sequence of group hyperhomology**: `E²_(p,q)` is the homology
in degree `p` of the complex `p ↦ H_q(G, C_p)`. -/
def groupHyperhomologySpectralSequenceSecondPageXIso (C : ChainComplex (Rep.{u} k G) ℕ)
    (p q : ℕ) :
    (C.groupHyperhomologySpectralSequence.page 3).X (-(q : ℤ) - 2 * p, p) ≅
      (((groupHomology.functor k G q).mapHomologicalComplex _).obj C).homology p :=
  C.groupHyperhomologyBicomplex.columnFiltrationSpectralSequenceSecondPageXIso p q ≪≫
    homologyMapIso (C.groupHyperhomologyBicomplexHomologyIso q) p

/-- The identification of the second page on classes of cycles: the class of a cycle `z` of the
first page at `(p, q)` goes to the class of the element of `H_q(G, C_p)` that `z` corresponds to
under `HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso`. The two classes are
compared in the quotient of `H_q(G, C_p)` by the boundaries, into which the homology embeds. -/
@[reassoc]
lemma homologyπ_groupHyperhomologySpectralSequenceSecondPageXIso_hom_homologyι
    (C : ChainComplex (Rep.{u} k G) ℕ) (p q : ℕ) :
    (C.groupHyperhomologySpectralSequence.page 2).homologyπ (-(q : ℤ) - 2 * p, p) ≫
        (C.groupHyperhomologySpectralSequence.iso 2 3 (-(q : ℤ) - 2 * p, p)).hom ≫
          (C.groupHyperhomologySpectralSequenceSecondPageXIso p q).hom ≫
            (((groupHomology.functor k G q).mapHomologicalComplex _).obj C).homologyι p =
      (C.groupHyperhomologySpectralSequence.page 2).iCycles (-(q : ℤ) - 2 * p, p) ≫
        (C.groupHyperhomologySpectralSequenceFirstPageXIso p q).hom ≫
          (((groupHomology.functor k G q).mapHomologicalComplex _).obj C).pOpcycles p := by
  rw [groupHyperhomologySpectralSequenceSecondPageXIso, Iso.trans_hom, homologyMapIso_hom,
    Category.assoc, homologyι_naturality,
    HomologicalComplex₂.homologyπ_columnFiltrationSpectralSequenceSecondPageXIso_hom_assoc,
    homology_π_ι_assoc, liftCycles_i_assoc, p_opcyclesMap,
    groupHyperhomologySpectralSequenceFirstPageXIso_eq]
  simp [groupHyperhomologyBicomplexHomologyIso]

/-- **The row `q = 0` of the second page of the spectral sequence of group hyperhomology**:
`E²_(p,0)` is the homology in degree `p` of the complex of coinvariants `C_G`. -/
def groupHyperhomologySpectralSequenceSecondPageXRowZeroIso (C : ChainComplex (Rep.{u} k G) ℕ)
    (p : ℕ) :
    (C.groupHyperhomologySpectralSequence.page 3).X (-((0 : ℕ) : ℤ) - 2 * p, p) ≅
      (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).homology p :=
  C.groupHyperhomologySpectralSequenceSecondPageXIso p 0 ≪≫
    homologyMapIso ((NatIso.mapHomologicalComplex
      (TauCeti.groupHomology.functorZeroIso k G) _).app C) p

/-- The identification of the row `q = 0` of the second page on classes of cycles: the class of a
cycle `z` of the first page at `(p, 0)` goes to the class of the element of the coinvariants of
`C_p` that `z` corresponds to under
`HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso` and `groupHomology.H0Iso`. The
two classes are compared in the quotient of the coinvariants of `C_p` by the boundaries, into which
the homology embeds. -/
@[reassoc]
lemma homologyπ_groupHyperhomologySpectralSequenceSecondPageXRowZeroIso_hom_homologyι
    (C : ChainComplex (Rep.{u} k G) ℕ) (p : ℕ) :
    (C.groupHyperhomologySpectralSequence.page 2).homologyπ (-((0 : ℕ) : ℤ) - 2 * p, p) ≫
        (C.groupHyperhomologySpectralSequence.iso 2 3 (-((0 : ℕ) : ℤ) - 2 * p, p)).hom ≫
          (C.groupHyperhomologySpectralSequenceSecondPageXRowZeroIso p).hom ≫
            (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).homologyι p =
      (C.groupHyperhomologySpectralSequence.page 2).iCycles (-((0 : ℕ) : ℤ) - 2 * p, p) ≫
        (C.groupHyperhomologySpectralSequenceFirstPageXIso p 0).hom ≫
          (groupHomology.H0Iso (C.X p)).hom ≫
            (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).pOpcycles p := by
  rw [groupHyperhomologySpectralSequenceSecondPageXRowZeroIso, Iso.trans_hom, homologyMapIso_hom,
    Category.assoc, homologyι_naturality,
    homologyπ_groupHyperhomologySpectralSequenceSecondPageXIso_hom_homologyι_assoc,
    p_opcyclesMap]
  simp

end HomologicalComplex
