/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.CohomologyPresheaves
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology
public import TauCeti.Topology.Sheaves.Cech.LocallyZero

/-!
# Locally acyclic complexes have no Čech hypercohomology

On a paracompact normal space, in particular on a compact or a paracompact Hausdorff space, let `M`
be a presheaf of complexes of modules whose values all vanish below a common degree. Suppose each
cohomology presheaf `M ⋙ homologyFunctor q` vanishes on the empty open and has zero sheafification;
that is, every cocycle of `M` is locally a coboundary, and `M` has no cohomology over the empty
open. Then `M` has zero cover-colimit Čech hypercohomology in every degree
(`TauCeti.Topology.isZero_cechHypercohomology_obj_of_isZero_sheafify`).

Each cohomology presheaf has zero Čech cohomology by
`TauCeti.Topology.isZero_cechCohomology_obj_of_isZero_sheafify`, and an induction over canonical
truncations, `TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_isZero_cechCohomology`,
gives the vanishing of hypercohomology. The hypothesis on the empty open cannot be dropped, as
for a single presheaf: the Čech complexes see the values of `M` on empty intersections.

## References

* The Stacks Project, Cohomology of Sheaves, Lemma 20.16.2 (tag 09V2), whose shrinking argument
  gives the vanishing for a single presheaf, and §20.25 for complexes of presheaves.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} [ParacompactSpace X] [NormalSpace X] {R : Type u} [Ring R]
  [HasWeakSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} R)]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective (ModuleCat.{u} R)]

/-- **Locally acyclic complexes have no Čech hypercohomology.** On a paracompact normal space, a
presheaf of complexes of modules whose values vanish below a common degree `b`, whose cohomology
presheaves all vanish on the empty open and have zero sheafification, has zero cover-colimit
Čech hypercohomology in every degree. -/
theorem isZero_cechHypercohomology_obj_of_isZero_sheafify
    (M : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    (hM : ∀ U q, q < b → IsZero ((M.obj U).X q))
    (h₀ : ∀ q, IsZero ((M.obj (op ⊥)).homology q))
    (hH : ∀ q, IsZero (sheafify (Opens.grothendieckTopology X)
      (M ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) q))) (n : ℤ) :
    IsZero ((cechHypercohomology X (ModuleCat.{u} R) n).obj M) :=
  TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_isZero_cechCohomology
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) M b hM
    (fun q m ↦ isZero_cechCohomology_obj_of_isZero_sheafify _ (h₀ q) (hH q) m) n

end TauCeti.Topology
