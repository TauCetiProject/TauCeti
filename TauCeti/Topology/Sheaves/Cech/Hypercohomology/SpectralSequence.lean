/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Concentrated
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Convergence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.FirstPage
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.QuasiIso
public import TauCeti.Topology.Sheaves.Cech.Colimit
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology
import TauCeti.Algebra.Category.ModuleCat.AB

/-!
# The internal-degree spectral sequence of Čech hypercohomology

Let `P` be a presheaf of integer-graded complexes on a topological space `X`. On each
point-neighborhood cover `W`, the total Čech complex of `P` is filtered by internal degree: the
total Čech complexes of the brutal truncations `σ^{≥ s} P`
(`TauCeti.CategoryTheory.presheafStupidFiltration`). Both the Čech and the internal differential
respect this filtration, and so do the refinement maps. The refinement prism preserves the
internal degree, so the morphisms of spectral objects, and hence of spectral sequences on every
page, induced by refinements do not depend on the raw refinement functions
(`TauCeti.CategoryTheory.cechTotalSpectralObjectMap_eq`).

The internal-degree spectral sequence of Čech hypercohomology
(`TauCeti.Topology.cechHypercohomologySpectralSequence`) is the colimit over point-neighborhood
covers of these fixed-cover spectral sequences, taken page by page: every page functor preserves
these colimits (`CategoryTheory.SpectralSequence.preservesColimitsOfShape_pageFunctor`). This
needs exact colimits of the shape of the directed preorder of covers, as in categories of modules,
where filtered colimits are exact. On a fixed cover, the first page (numbered `2` in Mathlib's
indexing) is the cohomology of the mapping cone of the transition map of the filtered total
complexes (`CochainComplex.spectralSequenceFirstPageXIso`); when that map is a monomorphism, this
is the cohomology of the graded piece (`CochainComplex.spectralSequenceFirstPageXIsoCokernel`).
The abutment is the total Čech cohomology of the piece at `⊤` of the filtration, which is `P`
(`TauCeti.CategoryTheory.cechTotalSpectralObjectAbutmentIso`, with
`TauCeti.CategoryTheory.isZero_presheafStupidFiltration_obj_bot`), compatibly with refinements.

When products of the Čech shapes and countable coproducts are exact as well, as for modules, the
first page of the colimit is the Čech cohomology of the terms of `P`
(`TauCeti.Topology.cechHypercohomologySpectralSequenceFirstPageXIso`): at `(p, q)` it is the Čech
cohomology `H^t(X; P^s)` for the internal degree `s = -q-1` and the Čech degree `t` with
`s + t = p + q`, that is `E₁^{s,t} = H^t(X; P^s)` in the classical indexing. The first page of
the colimit is the Čech hypercohomology of the graded piece of the filtration at `q`
(`TauCeti.CategoryTheory.cechTotalSpectralSequenceFirstPageXIso`), which is `P^s` placed in degree
`s`, and whose Čech hypercohomology is therefore the Čech cohomology of `P^s` shifted by `s`
(`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`). Below the internal degree, the
first page vanishes (`TauCeti.Topology.isZero_cechHypercohomologySpectralSequence_page_two_X`).
Under the same exactness assumptions, the first differential from `(p, q + 1)` to `(p + 2, q)`
is the connecting map of the long exact Čech hypercohomology sequence of the graded pieces
`σ^{≥ -q-1} P / σ^{≥ -q} P ⟶ σ^{≥ -q-2} P / σ^{≥ -q} P ⟶ σ^{≥ -q-2} P / σ^{≥ -q-1} P`
(`TauCeti.CategoryTheory.cechTotalSpectralSequence_first_page_d_eq`, which applies to
`TauCeti.Topology.cechHypercohomologySpectralSequence` directly). The outer graded pieces are
concentrated in the adjacent internal degrees `-q-2` and `-q-1`, so through the identifications of
the first page with Čech cohomology this connecting map is the map
`H^t(X; P^{-q-2}) ⟶ H^t(X; P^{-q-1})` induced by the differential of `P`, without sign
(`TauCeti.Topology.cechHypercohomologySpectralSequence_page_two_d_eq`, from
`TauCeti.CategoryTheory.cechHypercohomologyδ_comp_cechHypercohomologyIsoOfIsZero_hom`). In the
classical indexing, `d₁ : E₁^{s,t} ⟶ E₁^{s+1,t}` is induced by `d : P^s ⟶ P^{s+1}`.

The spectral sequence is that of the colimit over covers of the spectral objects of the
internal-degree filtrations (`TauCeti.Topology.cechHypercohomologySpectralObject`), whose abutment
in degree `n` is the Čech hypercohomology of `P`
(`TauCeti.Topology.cechHypercohomologySpectralObjectAbutmentIso`). When `P` vanishes below a fixed
degree `b` at every open, it converges strongly, in every total degree, to this filtered abutment
(`TauCeti.Topology.cechHypercohomologySpectralSequenceStrongConvergence`). The bounds are uniform
in the cover: in total degree `n`, the total Čech complex of `σ^{≥ s} P` vanishes for `s > n`,
and `σ^{≥ s} P = P` for `s ≤ b`, so the filtration of the abutment in degree `n` is finite, with
graded pieces at the internal degrees from `b` to `n`. A lower bound common to all opens is
needed: without it a diagonal can be infinite.

## Main definitions

* `TauCeti.Topology.cechHypercohomologySpectralSequence X A P`: the colimit over point-neighborhood
  covers of the spectral sequences of the internal-degree filtrations of total Čech complexes.
* `TauCeti.Topology.cechHypercohomologySpectralSequenceFirstPageXIso P p q t ht`: its first page
  at `(p, q)` is the degree `t` Čech cohomology of the terms of `P` in the internal degree `-q-1`.
* `TauCeti.Topology.cechHypercohomologySpectralObject P`: the colimit over covers of the spectral
  objects of the internal-degree filtrations, whose spectral sequence it is.
* `TauCeti.Topology.cechHypercohomologySpectralObjectAbutmentIso P n`: the abutment of this
  spectral object is Čech hypercohomology.
* `TauCeti.Topology.cechHypercohomologySpectralSequenceStrongConvergence P hP`: for a presheaf of
  complexes vanishing below a fixed degree, strong convergence to Čech hypercohomology.

## Main results

* `TauCeti.Topology.cechHypercohomologySpectralSequence_page_two_d_eq`: the first differential is
  induced on Čech cohomology by the differential of `P`.
* `TauCeti.Topology.cechHypercohomologySpectralSequenceStrongConvergence_comparison`: the
  comparison of the limit page with the graded pieces of the abutment, computed from any
  convergence bounds.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25, equation (20.25.0.2) and the computation
  following it, for the refinement prism, which preserves the internal degree.
* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, arXiv:1309.2370v6, Lemma A.4.13, for the spectral sequence of the
  filtration by internal degree in the compact-cover setting.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti.CategoryTheory

universe v' u u'

namespace TauCeti.Topology

variable (X : Type u) [TopologicalSpace X] (A : Type u') [Category.{v'} A] [Abelian A]
  [HasProducts.{u} A] [HasCoproducts.{0} A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasExactColimitsOfShape (PointOpenCover X) A]

/-- The **internal-degree spectral sequence of Čech hypercohomology** of a presheaf of
integer-graded complexes on a topological space: the colimit over point-neighborhood covers, taken
page by page, of the spectral sequences of the filtrations by internal degree of the total Čech
complexes. Its transition maps are induced by any raw refinement and do not depend on it. -/
abbrev cechHypercohomologySpectralSequence (P : (Opens X)ᵒᵖ ⥤ CochainComplex A ℤ) :
    E₂CohomologicalSpectralSequence A :=
  cechTotalSpectralSequence (presheafStupidFiltration P) PointOpenCover.toFormalCoproduct
    (fun _ _ h ↦ h)

/-- Over a ring, the internal-degree spectral sequence of Čech hypercohomology is defined for every
presheaf of complexes of modules: filtered colimits of modules are exact. -/
example (R : Type u) [Ring R] (P : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) :
    E₂CohomologicalSpectralSequence (ModuleCat.{u} R) :=
  cechHypercohomologySpectralSequence X (ModuleCat.{u} R) P

/-! ### The first page -/

section FirstPage

variable {X A} [AB4OfSize.{0} A] [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → X)) A]
  (P : (Opens X)ᵒᵖ ⥤ CochainComplex A ℤ) (p q : ℤ)

/-- **The first page of the internal-degree spectral sequence.** The object at `(p, q)` of the
first page (page `2` in Mathlib's numbering) of the internal-degree spectral sequence of Čech
hypercohomology of `P` is the Čech cohomology in degree `t` of the presheaf of terms of `P` in the
internal degree `-q-1`, where `-q-1 + t = p + q`. In the classical indexing by the internal degree
`s = -q-1` and the Čech degree `t`, this is `E₁^{s,t} = H^t(X; P^s)`, of total degree `s + t`. -/
def cechHypercohomologySpectralSequenceFirstPageXIso (t : ℕ) (ht : -(q + 1) + t = p + q) :
    ((cechHypercohomologySpectralSequence X A P).page 2).X (p, q) ≅
      (cechCohomology (TopCat.of X) A t).obj (P ⋙ HomologicalComplex.eval A _ (-(q + 1))) :=
  cechTotalSpectralSequenceFirstPageXIso (presheafStupidFiltration P)
      PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) p q (p + q) rfl ≪≫
    cechHypercohomologyIsoOfIsZero PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) _ (-(q + 1))
      (fun _ _ ↦ isZero_cokernel_presheafStupidFiltration_map_obj_X P q _) (p + q) t ht ≪≫
    (cechCohomology (TopCat.of X) A t).mapIso (cokernelPresheafStupidFiltrationEvalIso P q)

/-- The identification `cechHypercohomologySpectralSequenceFirstPageXIso` of the first page is the
identification of the first page with the Čech hypercohomology of the graded piece, followed by the
Čech hypercohomology of a complex concentrated in the degree `-q-1` and the identification of the
degree `-q-1` terms of the graded piece with those of `P`. -/
lemma cechHypercohomologySpectralSequenceFirstPageXIso_hom (t : ℕ) (ht : -(q + 1) + t = p + q) :
    (cechHypercohomologySpectralSequenceFirstPageXIso P p q t ht).hom =
      (cechTotalSpectralSequenceFirstPageXIso (presheafStupidFiltration P)
          PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) p q (p + q) rfl).hom ≫
        (cechHypercohomologyIsoOfIsZero PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) _
          (-(q + 1)) (fun _ _ ↦ isZero_cokernel_presheafStupidFiltration_map_obj_X P q _) (p + q) t
          ht).hom ≫
        (cechCohomology (TopCat.of X) A t).map (cokernelPresheafStupidFiltrationEvalIso P q).hom :=
  (rfl)

/-- The first page of the internal-degree spectral sequence of Čech hypercohomology vanishes at
`(p, q)` when the total degree `p + q` is below the internal degree `-q-1`: there is no Čech
cohomology in negative degrees. -/
lemma isZero_cechHypercohomologySpectralSequence_page_two_X (h : p + q < -(q + 1)) :
    IsZero (((cechHypercohomologySpectralSequence X A P).page 2).X (p, q)) :=
  (isZero_cechHypercohomology_obj_of_lt PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) _
    (-(q + 1)) (fun _ _ hi ↦ isZero_cokernel_presheafStupidFiltration_map_obj_X P q _ hi.ne)
    (p + q) h).of_iso (cechTotalSpectralSequenceFirstPageXIso (presheafStupidFiltration P)
      PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) p q (p + q) rfl)

/-- Over a ring, the first page of the internal-degree spectral sequence is identified for every
presheaf of complexes of modules: products and coproducts of modules are exact. -/
example (R : Type u) [Ring R] (P : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (t : ℕ)
    (ht : -(q + 1) + t = p + q) :
    ((cechHypercohomologySpectralSequence X (ModuleCat.{u} R) P).page 2).X (p, q) ≅
      (cechCohomology (TopCat.of X) (ModuleCat.{u} R) t).obj
        (P ⋙ HomologicalComplex.eval _ _ (-(q + 1))) :=
  cechHypercohomologySpectralSequenceFirstPageXIso P p q t ht

end FirstPage

/-! ### The first differential -/

section FirstDifferential

variable {X A} [AB4OfSize.{0} A] [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → X)) A]
  (P : (Opens X)ᵒᵖ ⥤ CochainComplex A ℤ) (p q : ℤ)

/-- **The first differential of the internal-degree spectral sequence.** Read through the
identifications `cechHypercohomologySpectralSequenceFirstPageXIso` of the first page with Čech
cohomology, the differential of the first page (page `2` in Mathlib's numbering) from `(p, q + 1)`
to `(p + 2, q)` is the map `H^t(X; P^s) ⟶ H^t(X; P^{s+1})` induced on Čech cohomology by the
differential of `P` from the internal degree `s = -q-2` to `s + 1 = -q-1`, without sign. In the
classical indexing this is `d₁ : E₁^{s,t} ⟶ E₁^{s+1,t}`. -/
theorem cechHypercohomologySpectralSequence_page_two_d_eq (t : ℕ)
    (ht : -(q + 1 + 1) + t = p + (q + 1)) :
    ((cechHypercohomologySpectralSequence X A P).page 2).d (p, q + 1) (p + 2, q) =
      (cechHypercohomologySpectralSequenceFirstPageXIso P p (q + 1) t ht).hom ≫
        (cechCohomology (TopCat.of X) A t).map
          (Functor.whiskerLeft P (HomologicalComplex.dNatTrans A _ (-(q + 1 + 1)) (-(q + 1)))) ≫
        (cechHypercohomologySpectralSequenceFirstPageXIso P (p + 2) q t (by lia)).inv := by
  have key := cechHypercohomologyδ_comp_cechHypercohomologyIsoOfIsZero_hom
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun j ↦ shortExact_cokernelCompSequence_map_cechTotalComplexFunctor (j.toFormalCoproduct).obj
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one q).le))
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le)))
    (-(q + 1 + 1)) (-(q + 1)) (by lia)
    (fun Y _ hi ↦ isZero_cokernel_presheafStupidFiltration_map_obj_X P q Y hi)
    (fun Y _ hi ↦ isZero_cokernel_presheafStupidFiltration_map_obj_X P (q + 1) Y hi)
    (p + (q + 1)) (p + 2 + q) (by lia) t ht
  rw [presheafStupidFiltrationGradedPieceSequence_connecting_eq, ← Iso.eq_comp_inv] at key
  rw [cechTotalSpectralSequence_first_page_d_eq, key]
  simp only [cechHypercohomologySpectralSequenceFirstPageXIso, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]

end FirstDifferential

/-! ### Strong convergence -/

section Convergence

variable {X A} (P : (Opens X)ᵒᵖ ⥤ CochainComplex A ℤ)

/-- The **spectral object of Čech hypercohomology** of a presheaf of integer-graded complexes on a
topological space: the colimit over point-neighborhood covers of the spectral objects of the
filtrations by internal degree of the total Čech complexes. The internal-degree spectral sequence
`cechHypercohomologySpectralSequence X A P` is its spectral sequence
(`TauCeti.CategoryTheory.cechTotalSpectralSequenceIso`). -/
abbrev cechHypercohomologySpectralObject : Abelian.SpectralObject A EInt :=
  TauCeti.CategoryTheory.cechHypercohomologySpectralObject (presheafStupidFiltration P)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)

/-- The abutment in degree `n` of the spectral object of Čech hypercohomology of `P` is the Čech
hypercohomology of `P` in degree `n`. -/
def cechHypercohomologySpectralObjectAbutmentIso (n : ℤ) :
    (cechHypercohomologySpectralObject P).abutment n ≅
      (TauCeti.Topology.cechHypercohomology X A n).obj P :=
  TauCeti.CategoryTheory.cechHypercohomologySpectralObjectAbutmentIso
      (isZero_presheafStupidFiltration_obj_bot P) n ≪≫
    (TauCeti.Topology.cechHypercohomology X A n).mapIso (asIso (presheafStupidFiltrationι P ⊤))

/-- The identification `cechHypercohomologySpectralObjectAbutmentIso` of the abutment with Čech
hypercohomology is the identification of the abutment with the Čech hypercohomology of the piece
at `⊤` of the filtration by internal degree, followed by the inclusion of that piece into `P`. -/
lemma cechHypercohomologySpectralObjectAbutmentIso_hom (n : ℤ) :
    (cechHypercohomologySpectralObjectAbutmentIso P n).hom =
      (TauCeti.CategoryTheory.cechHypercohomologySpectralObjectAbutmentIso
          (isZero_presheafStupidFiltration_obj_bot P) n).hom ≫
        (TauCeti.Topology.cechHypercohomology X A n).map (presheafStupidFiltrationι P ⊤) :=
  (rfl)

/-- **Strong convergence of the internal-degree spectral sequence of Čech hypercohomology.** For a
presheaf `P` of integer-graded complexes on a topological space that vanishes below a fixed degree
`b` at every open, the internal-degree spectral sequence converges strongly in every total degree to
the filtered abutment of the spectral object of Čech hypercohomology, whose underlying object in
degree `n` is the Čech hypercohomology `H^n(X; P)` (`cechHypercohomologySpectralObjectAbutmentIso`).

If moreover coproducts indexed by types in `Type` and products indexed by the powers `X^{n+1}` are
exact in `A`, as for modules, then the first page is `E₁^{s,t} = H^t(X; P^s)`
(`cechHypercohomologySpectralSequenceFirstPageXIso`). -/
def cechHypercohomologySpectralSequenceStrongConvergence {b : ℤ}
    (hP : ∀ U q, q < b → IsZero ((P.obj U).X q)) :
    (cechHypercohomologySpectralSequence X A P).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (cechHypercohomologySpectralObject P).filteredAbutment :=
  cechTotalSpectralSequenceStrongConvergence P PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) hP

/-- The comparison `E_∞ ≅ gr` of `cechHypercohomologySpectralSequenceStrongConvergence` at `pq` is
the isomorphism of limit pages induced by the identification `cechTotalSpectralSequenceIso` with
the spectral sequence of `cechHypercohomologySpectralObject P`, followed by the limit-page
identification of any convergence bounds of this spectral object in the total degree of `pq`, for
instance those of `hasConvergenceBounds_cechHypercohomologySpectralObject`. -/
theorem cechHypercohomologySpectralSequenceStrongConvergence_comparison {b : ℤ}
    (hP : ∀ U q, q < b → IsZero ((P.obj U).X q)) (pq : ℤ × ℤ) {a' b' : ℤ}
    (hab : (cechHypercohomologySpectralObject P).HasConvergenceBounds (pq.1 + pq.2) a' b') :
    let := (cechHypercohomologySpectralSequenceStrongConvergence P hP).hasLimitPageAt pq
      (Set.mem_univ _)
    let := hab.hasLimitPageAt pq rfl
    (cechHypercohomologySpectralSequenceStrongConvergence P hP).comparison pq (Set.mem_univ _) =
      SpectralSequence.limitPageIsoOfIso (cechTotalSpectralSequenceIso (presheafStupidFiltration P)
          PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)) pq ≪≫
        hab.limitPageIsoGr pq rfl :=
  cechTotalSpectralSequenceStrongConvergence_comparison P PointOpenCover.toFormalCoproduct
    (fun _ _ h ↦ h) hP pq hab

/-- Over a ring, the internal-degree spectral sequence of Čech hypercohomology of every presheaf of
complexes of modules vanishing below a fixed degree converges strongly: filtered colimits of
modules are exact. -/
example (R : Type u) [Ring R] (P : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) {b : ℤ}
    (hP : ∀ U q, q < b → IsZero ((P.obj U).X q)) :
    (cechHypercohomologySpectralSequence X (ModuleCat.{u} R) P).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (cechHypercohomologySpectralObject P).filteredAbutment :=
  cechHypercohomologySpectralSequenceStrongConvergence P hP

end Convergence

end TauCeti.Topology
