/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.CategoryTheory.Sites.Homology
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.LongExactSequence
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.LocallyZero

import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Monomorphic quasi-isomorphisms of sheaf complexes and Čech hypercohomology

On a compact normal space `X`, in particular on a compact Hausdorff space, let `f : K ⟶ L` be a
monomorphism and quasi-isomorphism of complexes of sheaves of modules, where `L` vanishes below
some degree. Then `f` induces isomorphisms on the cover-colimit Čech hypercohomology of the
presheaves of section complexes, in every degree
(`TauCeti.Topology.isIso_cechHypercohomology_complexToPresheaf_map_of_mono_of_quasiIso`).

A quasi-isomorphism of complexes of sheaves need not be a quasi-isomorphism on sections over any
open, so this does not follow from objectwise quasi-isomorphism invariance. Instead, the presheaf
cokernel `M` of `f` gives a sequence `0 ⟶ K ⟶ L ⟶ M ⟶ 0` of presheaves of complexes, short exact
over every open. Sheafification is exact and the sheafified homology of a complex of sheaves is
its homology, so the cohomology presheaves of `M` have zero sheafification; `M` vanishes on the
empty open and below the bound of `L`. Hence `M` has no Čech hypercohomology, by
`TauCeti.Topology.isZero_cechHypercohomology_obj_of_isZero_sheafify`, and the long exact sequence
of Čech hypercohomology concludes.

The main application is the augmentation of a bounded-below complex into its totalized Godement
resolution, which identifies Čech hypercohomology with derived global sections.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25 (total Čech complexes of complexes of
  presheaves) and Lemma 20.16.2 (tag 09V2), whose shrinking argument gives the vanishing of
  Čech cohomology for presheaves with zero sheafification.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u} [Ring R]

/-- For a monomorphism and quasi-isomorphism `f` of complexes of sheaves, the cokernel of the
underlying map of complexes of presheaves has cohomology presheaves with zero sheafification. -/
private lemma isZero_presheafToSheaf_obj_homology_cokernel
    {K L : CochainComplex (X.Sheaf (ModuleCat.{u} R)) ℤ} (f : K ⟶ L) [Mono f] [QuasiIso f]
    (q : ℤ) :
    IsZero ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj
      ((ShortComplex.cokernelSequence (((sheafToPresheaf (Opens.grothendieckTopology X)
        (ModuleCat.{u} R)).mapHomologicalComplex (ComplexShape.up ℤ)).map f)).X₃.homology q)) := by
  let J := Opens.grothendieckTopology X
  let A := ModuleCat.{u} R
  let a := presheafToSheaf J A
  let f' := ((sheafToPresheaf J A).mapHomologicalComplex (ComplexShape.up ℤ)).map f
  let S := ShortComplex.cokernelSequence f'
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact f'
  -- after sheafification, `f'` induces the homology maps of `f`, which are isomorphisms
  have hiso (p : ℤ) : IsIso (a.map (HomologicalComplex.homologyMap f' p)) :=
    (NatIso.isIso_map_iff (J.homologyFunctorIsoSheafify A (ComplexShape.up ℤ) p) f).1
      ((quasiIsoAt_iff_isIso_homologyMap f p).1 ((quasiIso_iff f).1 inferInstance p))
  have hg : a.map (HomologicalComplex.homologyMap S.g q) = 0 := by
    have : IsIso (a.map (HomologicalComplex.homologyMap S.f q)) := hiso q
    rw [← cancel_epi (a.map (HomologicalComplex.homologyMap S.f q)), comp_zero, ← a.map_comp,
      ← HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero,
      a.map_zero]
  have hδ : a.map (hS.δ q (q + 1) rfl) = 0 := by
    have : IsIso (a.map (HomologicalComplex.homologyMap S.f (q + 1))) := hiso (q + 1)
    rw [← cancel_mono (a.map (HomologicalComplex.homologyMap S.f (q + 1))), zero_comp,
      ← a.map_comp, hS.δ_comp, a.map_zero]
  exact ((hS.homology_exact₃ q (q + 1) rfl).map a).isZero_X₂ hg hδ

/-- **Monomorphic quasi-isomorphisms preserve Čech hypercohomology.** On a compact normal space,
for instance a compact Hausdorff space, a monomorphism and quasi-isomorphism `f : K ⟶ L` of
complexes of sheaves of modules, where `L` vanishes below a degree `b`, induces isomorphisms on
the cover-colimit Čech hypercohomology of the presheaves of section complexes in every degree.
The map `f` need not be a quasi-isomorphism on the sections over any open. -/
theorem isIso_cechHypercohomology_complexToPresheaf_map_of_mono_of_quasiIso
    [CompactSpace X] [NormalSpace X]
    {K L : CochainComplex (X.Sheaf (ModuleCat.{u} R)) ℤ} (f : K ⟶ L) [Mono f] [QuasiIso f]
    (b : ℤ) [L.IsStrictlyGE b] (n : ℤ) :
    IsIso ((cechHypercohomology X (ModuleCat.{u} R) n).map
      (((Opens.grothendieckTopology X).complexToPresheaf (ModuleCat.{u} R)
        (ComplexShape.up ℤ)).map f)) := by
  let J := Opens.grothendieckTopology X
  let A := ModuleCat.{u} R
  let f' := ((sheafToPresheaf J A).mapHomologicalComplex (ComplexShape.up ℤ)).map f
  let S' := ShortComplex.cokernelSequence f'
  have hS' : S'.ShortExact := TauCeti.cokernelSequence_shortExact f'
  -- the presheaf cokernel sequence, as a sequence of presheaves of complexes
  let S := S'.map HomologicalComplex.complexOfFunctorsToFunctorToComplex
  have hSU (U : (Opens X)ᵒᵖ) : (S.map ((evaluation _ _).obj U)).ShortExact :=
    hS'.map_of_exact (((evaluation _ A).obj U).mapHomologicalComplex (ComplexShape.up ℤ))
  -- every term of the cokernel receives an epimorphism from the corresponding term of `L`
  have hzero (U : (Opens X)ᵒᵖ) (q : ℤ) (hq : IsZero ((L.X q).obj.obj U)) :
      IsZero ((S.X₃.obj U).X q) :=
    have : Epi ((S.g.app U).f q) :=
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 (hSU U) q).epi_g
    hq.of_epi ((S.g.app U).f q)
  refine TauCeti.CategoryTheory.isIso_cechHypercohomology_map_f_of_isZero
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ TauCeti.CategoryTheory.shortExact_map_cechTotalComplexFunctor _ S fun _ _ ↦ hSU _)
    (fun m ↦ isZero_cechHypercohomology_obj_of_isZero_sheafify S.X₃ b
      (fun U q hq ↦ hzero U q
        (L.isZero_sheafPresheaf_obj_X q (L.isZero_of_isStrictlyGE b q hq) U))
      (fun q ↦ ShortComplex.isZero_homology_of_isZero_X₂ _ (hzero _ q
        ((IsZero.iff_id_eq_zero _).2 ((L.X q).isTerminalOfEmpty.hom_ext _ _))))
      (fun q ↦ (sheafToPresheaf J A).map_isZero
        ((isZero_presheafToSheaf_obj_homology_cokernel f q).of_iso
          ((presheafToSheaf J A).mapIso (S'.X₃.asFunctorCompHomologyFunctorIso q))))
      m) n

end TauCeti.Topology
