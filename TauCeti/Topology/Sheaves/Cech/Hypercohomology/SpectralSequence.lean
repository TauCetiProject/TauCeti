/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.SpectralObject
public import TauCeti.Topology.Sheaves.CoverSystems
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
covers of these fixed-cover spectral sequences, taken page by page
(`TauCeti.Topology.isColimitCechHypercohomologySpectralSequencePage`). This needs exact colimits
of the shape of the directed preorder of covers, as in categories of modules, where filtered
colimits are exact. On a fixed cover, the first page (numbered `2` in Mathlib's indexing) is the
cohomology of the graded pieces of the filtration
(`CochainComplex.spectralSequenceFirstPageXIso`), and the abutment is the total Čech cohomology
of the piece at `⊤` of the filtration, which is `P`
(`TauCeti.CategoryTheory.cechTotalSpectralObjectAbutmentIso`, with
`TauCeti.CategoryTheory.isZero_presheafStupidFiltration_obj_bot`), compatibly with refinements.

## Main definitions

* `TauCeti.Topology.cechHypercohomologySpectralSequence X A P`: the colimit over point-neighborhood
  covers of the spectral sequences of the internal-degree filtrations of total Čech complexes.

## Main results

* `TauCeti.Topology.isColimitCechHypercohomologySpectralSequencePage`: each page is the colimit over
  covers of the pages of the fixed-cover spectral sequences.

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

/-- Each page of the internal-degree spectral sequence of Čech hypercohomology is the colimit over
point-neighborhood covers of the pages of the fixed-cover spectral sequences. -/
def isColimitCechHypercohomologySpectralSequencePage (P : (Opens X)ᵒᵖ ⥤ CochainComplex A ℤ)
    (r : ℤ) (hr : 2 ≤ r) :
    IsColimit ((SpectralSequence.pageFunctor A _ 2 r hr).mapCocone
      (colimit.cocone (cechTotalSpectralSequenceDiagram (presheafStupidFiltration P)
        PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)))) :=
  isColimitCechTotalSpectralSequencePage _ _ _ r hr

/-- Over a ring, the internal-degree spectral sequence of Čech hypercohomology is defined for every
presheaf of complexes of modules: filtered colimits of modules are exact. -/
example (R : Type u) [Ring R] (P : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) :
    E₂CohomologicalSpectralSequence (ModuleCat.{u} R) :=
  cechHypercohomologySpectralSequence X (ModuleCat.{u} R) P

end TauCeti.Topology
