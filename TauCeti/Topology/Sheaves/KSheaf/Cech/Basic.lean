/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Sheaves.KSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Colimit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Colimit
public import TauCeti.Topology.Sheaves.CoverSystems
import TauCeti.Topology.Sheaves.KSheaf.Gluing

/-!
# Čech cohomology of K-presheaves for finite compact covers

Let `X` be a compact Hausdorff space. A *finite compact cover* of `X` is a finite indexed family of
compact subsets whose union is `X` (`TauCeti.Topology.FiniteCompactCover`). Ordered towards finer
covers, these form a small directed preorder: the pairwise intersections of two covers are a common
refinement, because compact subsets of a Hausdorff space are closed under finite intersections.

The compact subsets of `X` have finite products (intersections, with `X` as the empty product), so
every K-presheaf `F` on `X` has a Čech complex for each finite compact cover. Following Pardon
(Definition A.4.10), the compact-cover Čech cohomology of `F` is the colimit of the cohomology of
these Čech complexes over the finite compact covers, and the compact-cover Čech hypercohomology of a
complex of K-presheaves is the colimit of the cohomology of the total Čech complexes
(`TauCeti.Topology.compactCoverCechCohomology`,
`TauCeti.Topology.compactCoverCechHypercohomology`). The transition maps are induced by refinement
maps and do not depend on their choice; for complexes this is the total Čech prism of
`TauCeti.CategoryTheory.cechHypercohomology`. On the empty space both vanish, whatever the value of
the K-presheaf on the empty compact set.

The first two K-sheaf axioms, that `F(∅)` is terminal and that `F` takes the square of
`K₁ ∩ K₂ ⊆ K₁, K₂ ⊆ K₁ ∪ K₂` to a pullback square, already imply the sheaf condition for every
finite compact cover of a compact set (`TopCat.KPresheaf.isSheafFor_ofArrows`). Hence the
augmentation of the Čech complex of every finite compact cover is a quasi-isomorphism in degree
`0`, and the degree `0` compact-cover Čech cohomology of `F` is `F(X)` (Pardon, Lemma A.4.15;
`TopCat.KPresheaf.compactCoverCechCohomologyZeroIso`). No local compactness and no third K-sheaf
axiom is used.

## Main definitions

* `TauCeti.Topology.compactCoverCechCohomology X A n`: degree `n` Čech cohomology of K-presheaves on
  a compact Hausdorff space for finite compact covers.
* `TauCeti.Topology.compactCoverCechHypercohomology X A n`: degree `n` Čech hypercohomology of
  complexes of K-presheaves for finite compact covers (Pardon, Definition A.4.10).
* `TopCat.KPresheaf.compactCoverCechCohomologyZeroIso`: `F(X) ≅ H⁰(X; F)` for a K-presheaf
  satisfying the first two K-sheaf axioms (Pardon, Lemma A.4.15).

## Main results

* `TopCat.KPresheaf.quasiIsoAt_cechAugmentation_zero`: for a K-presheaf satisfying the first two
  K-sheaf axioms, the augmentation of the Čech complex of a finite compact cover is a
  quasi-isomorphism in degree `0`.
* `TauCeti.Topology.isZero_compactCoverCechCohomology_obj_of_isEmpty`,
  `TauCeti.Topology.isZero_compactCoverCechHypercohomology_obj_of_isEmpty`: vanishing on the empty
  space.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A,
  Definitions A.1.4 and A.4.10 and Lemma A.4.15.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe v v' u u'

namespace TauCeti.Topology

/-! ### Compact-cover Čech cohomology and hypercohomology -/

section Cohomology

variable (X : TopCat.{u}) [CompactSpace X] [T2Space X] (A : Type u') [Category.{v'} A]
  [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A]
  [HasColimitsOfShape (FiniteCompactCover X) A]

/-- The degree `n` Čech cohomology of K-presheaves on a compact Hausdorff space `X` with values in
`A`: the colimit over the finite compact covers `U`, ordered by refinement, of the degree `n`
cohomology of the Čech complexes `Č(U, F)`. The transition maps are induced by refinement maps
(`TauCeti.CategoryTheory.cechCohomologyDiagram_map`). -/
abbrev compactCoverCechCohomology (n : ℕ) : ((Compacts X)ᵒᵖ ⥤ A) ⥤ A :=
  TauCeti.CategoryTheory.cechCohomology A FiniteCompactCover.toFormalCoproduct
    (fun _ _ h ↦ h) n

/-- **Compact-cover Čech cohomology vanishes on the empty space.** The only finite compact cover of
the empty space up to refinement is the empty family, whose Čech complex is zero, so the Čech
cohomology of every K-presheaf vanishes in every degree, even if its value on `∅` is nonzero. -/
theorem isZero_compactCoverCechCohomology_obj_of_isEmpty [IsEmpty X] (n : ℕ)
    (F : (Compacts X)ᵒᵖ ⥤ A) : IsZero ((compactCoverCechCohomology X A n).obj F) :=
  TauCeti.CategoryTheory.isZero_cechCohomology_obj _ _ n
    (fun U ↦ ⟨FiniteCompactCover.empty, FiniteCompactCover.le_empty U,
      by simp only [FiniteCompactCover.empty_n]; infer_instance⟩) F

variable [HasZeroObject A] [HasCoproducts.{0} A]

/-- The degree `n` Čech hypercohomology of complexes of K-presheaves on a compact Hausdorff space
`X` with values in `A` (Pardon, Definition A.4.10): the colimit over the finite compact covers,
ordered by refinement, of the degree `n` cohomology of the total Čech complexes, with the
direct-sum total and differential `δ + (-1)^p d`. The transition maps are independent of the
refinement maps by the total Čech prism. -/
abbrev compactCoverCechHypercohomology (n : ℤ) : ((Compacts X)ᵒᵖ ⥤ CochainComplex A ℤ) ⥤ A :=
  TauCeti.CategoryTheory.cechHypercohomology A FiniteCompactCover.toFormalCoproduct
    (fun _ _ h ↦ h) n

/-- **Compact-cover Čech hypercohomology vanishes on the empty space**, for every complex of
K-presheaves, even one whose value on `∅` is nonzero. -/
theorem isZero_compactCoverCechHypercohomology_obj_of_isEmpty [IsEmpty X] (n : ℤ)
    (F : (Compacts X)ᵒᵖ ⥤ CochainComplex A ℤ) :
    IsZero ((compactCoverCechHypercohomology X A n).obj F) :=
  TauCeti.CategoryTheory.isZero_cechHypercohomology_obj _ _ n
    (fun U ↦ ⟨FiniteCompactCover.empty, FiniteCompactCover.le_empty U,
      by simp only [FiniteCompactCover.empty_n]; infer_instance⟩) F

end Cohomology

end TauCeti.Topology

namespace TopCat.KPresheaf

open TauCeti.Topology

variable {X : TopCat.{u}} [T2Space X]

section Cohomology

variable [CompactSpace X] {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{u} A]
  [HasZeroObject A] [CategoryWithHomology A] (F : KPresheaf A X)
  (hF₀ : Nonempty (IsTerminal (F.obj (op ⊥))))
  (hF : ∀ {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
    IsPullback (F.map (opHomOfLE h.le₂₄)) (F.map (opHomOfLE h.le₃₄)) (F.map (opHomOfLE h.le₁₂))
      (F.map (opHomOfLE h.le₁₃)))

include hF₀ hF

/-- For a K-presheaf satisfying the first two K-sheaf axioms, the augmentation
`F(X) ⟶ Č(U, F)` of the Čech complex of a finite compact cover `U` is a quasi-isomorphism in
degree `0`: `0 ⟶ F(X) ⟶ Č⁰(U, F) ⟶ Č¹(U, F)` is exact. -/
theorem quasiIsoAt_cechAugmentation_zero (U : FiniteCompactCover X) :
    QuasiIsoAt (TauCeti.CategoryTheory.cechAugmentation U.compacts isTerminalTop F) 0 := by
  refine (TauCeti.CategoryTheory.quasiIsoAt_cechAugmentation_zero_iff _ _ F).2 fun E ↦ ?_
  -- `Hom(E, F(-))` is a K-presheaf of types satisfying the same two axioms
  exact isSheafFor_ofArrows ⟨hF₀.some.isTerminalObj (coyoneda.obj E)⟩
    (fun h ↦ (hF h).map (coyoneda.obj E)) U.compacts _
    (by simp [U.iUnion_eq_univ])

variable [HasColimitsOfShape (FiniteCompactCover X) A]

/-- **Pardon, Lemma A.4.15.** For a K-presheaf `F` on a compact Hausdorff space satisfying the
first two K-sheaf axioms, the augmentations identify `F(X)` with the degree `0` compact-cover Čech
cohomology `H⁰(X; F)`. -/
def compactCoverCechCohomologyZeroIso :
    F.obj (op ⊤) ≅ (compactCoverCechCohomology X A 0).obj F :=
  TauCeti.CategoryTheory.cechCohomologyZeroIso _ _ isTerminalTop F fun U ↦
    quasiIsoAt_cechAugmentation_zero F hF₀ hF U

/-- The identification of `F(X)` with the degree `0` compact-cover Čech cohomology is the
augmentation of the Čech complex of any finite compact cover `U`, followed by the structure map of
the colimit at `U`. -/
theorem compactCoverCechCohomologyZeroIso_hom (U : FiniteCompactCover X) :
    (compactCoverCechCohomologyZeroIso F hF₀ hF).hom =
      (HomologicalComplex.singleObjHomologySelfIso _ 0 _).inv ≫
        HomologicalComplex.homologyMap
          (TauCeti.CategoryTheory.cechAugmentation U.compacts isTerminalTop F) 0 ≫
            (TauCeti.CategoryTheory.cechCohomologyι FiniteCompactCover.toFormalCoproduct
              (fun _ _ h ↦ h) 0 U).app F :=
  TauCeti.CategoryTheory.cechCohomologyZeroIso_hom _ _ isTerminalTop F _ U

omit hF₀ hF in
/-- The identification of `F(X)` with the degree `0` compact-cover Čech cohomology is natural in
the K-presheaf. -/
@[reassoc]
theorem compactCoverCechCohomologyZeroIso_hom_naturality {G : KPresheaf A X} (α : F ⟶ G)
    (hF₀ : Nonempty (IsTerminal (F.obj (op ⊥))))
    (hF : ∀ {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      IsPullback (F.map (opHomOfLE h.le₂₄)) (F.map (opHomOfLE h.le₃₄))
        (F.map (opHomOfLE h.le₁₂)) (F.map (opHomOfLE h.le₁₃)))
    (hG₀ : Nonempty (IsTerminal (G.obj (op ⊥))))
    (hG : ∀ {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      IsPullback (G.map (opHomOfLE h.le₂₄)) (G.map (opHomOfLE h.le₃₄))
        (G.map (opHomOfLE h.le₁₂)) (G.map (opHomOfLE h.le₁₃))) :
    α.app (op ⊤) ≫ (compactCoverCechCohomologyZeroIso G hG₀ hG).hom =
      (compactCoverCechCohomologyZeroIso F hF₀ hF).hom ≫
        (compactCoverCechCohomology X A 0).map α :=
  TauCeti.CategoryTheory.cechCohomologyZeroIso_hom_naturality _ _ isTerminalTop F α _ _

end Cohomology

end TopCat.KPresheaf
