/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DirectedUnion
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.VectorBundle.ModelFiber

/-!
# Thom-pair vanishing and gluing over arbitrary bases

For a finite-dimensional real vector bundle `E → B` of rank `r`, the relative singular
homology of its total space modulo the nonzero vectors vanishes in degrees below `r`,
with coefficients in an abelian category with exact filtered colimits.
No compactness, separation or paracompactness of the base and no orientation of the bundle
is needed.

Finite unions of trivializing open sets already have this vanishing by
`TauCeti.isZero_singularHomology_thomPairOver_biUnion`. Their Thom pairs form a filtered
diagram. Every compact subset of the total space, or of its nonzero subspace, projects
into finitely many trivializing sets. Thus `TopPair.isColimitMapCoconeSingularHomology`
identifies the homology of the whole Thom pair with a filtered colimit of zero objects.
The diagram, cocone and homology colimit presentation are available in every degree, for a model
fibre in the universe of the base. Universal coefficients then gives the same vanishing for
relative cohomology with projective chain coefficients. The vanishing and the characteristic-two
Thom class below hold for a model fibre in any universe, by reading the bundle with the model fibre
`ULift (Fin r → ℝ)` (`VectorBundle.exists_modelFiber_of_continuousLinearEquiv`) along the
isomorphism of Thom pairs `TauCeti.thomPairModelFiberIso`.

This is the below-rank vanishing used in constructing Thom classes from local fibre
generators. In the degree of the rank the same colimit presentation shows that the fibre pairs
`(E_b, E_b ∖ {0})` generate the homology of the Thom pair: a morphism out of it is determined by
its composites with the fibre inclusions (`TauCeti.singularHomology_thomPair_hom_ext`).

For an arbitrary trivializing open cover, compatible top-degree classes glue uniquely over the
union (`TauCeti.existsUnique_singularCohomology_thomPairOver_iUnion`). Compact subsets of both
spaces of the Thom pair are absorbed by finite subfamilies. Relative homology colimits and the
universal coefficient theorem then extend the compatible finite-union classes, without assuming
that cohomology commutes with unions. The base need not be compact, Hausdorff or paracompact.
For a cover of the whole base this gives a unique class of the Thom pair `(E, E₀)` with prescribed
fibre restrictions (`TauCeti.existsUnique_singularCohomology_thomPair_of_iUnion_eq_univ`); in
particular a top-degree class of `(E, E₀)` is determined by its restrictions to the fibres
(`TauCeti.singularCohomology_thomPair_ext`), and local classes realizing prescribed fibre classes
near every point glue to a class of `(E, E₀)` (`TauCeti.exists_singularCohomology_thomPair_fiber`).

Two linear trivializations read a class of `(F, F ∖ {0})` as classes of a fibre pair differing by
a sign, so with coefficients in a commutative ring `K` in which `2 = 0` they read it as the same
class (`Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_of_two_eq_zero`). The
local classes over trivializing sets pulled back from a class `g` of `Hʳ(F, F ∖ {0})` then have the
same restriction to every fibre, and glue to a unique class of the Thom pair
(`TauCeti.existsUnique_singularCohomology_thomPair_fiber_of_two_eq_zero`). For a generator `g` this
is a Thom class: in characteristic two every real vector bundle has a Thom class, with no
orientation (`TauCeti.exists_isThomClass_of_two_eq_zero`). When `1` is the only unit of `K`, as
for `ZMod 2`, a module isomorphic to `K` has a single generator
(`LinearEquiv.eq_of_span_singleton_eq_top`), so the Thom class is unique
(`TauCeti.existsUnique_isThomClass_of_subsingleton_units`). With integral coefficients the fibre
generators have to be chosen compatibly, which is what an orientation of the bundle provides
(`TauCeti.VectorBundleOrientation.exists_isThomClass`).

## Main results

* `TauCeti.isZero_singularHomology_thomPair`, `TauCeti.isZero_singularCohomology_thomPair`: the
  relative (co)homology of the Thom pair vanishes below the rank.
* `TauCeti.injective_singularCohomologyMap_zeroSectionComplProjHom`: below the rank, pullback from
  the base to the nonzero vectors is injective on cohomology.
* `TauCeti.baseFiniteTrivializingUnionDiagram`, `TauCeti.baseFiniteTrivializingUnionCocone`,
  `TauCeti.isColimitMapCoconeSingularHomologyBaseFiniteTrivializingUnion`: filtered colimit
  presentation of the singular homology of the base by finite unions of trivializing open sets.
* `TauCeti.singularHomology_thomPair_hom_ext`: morphisms out of the top-degree homology of the Thom
  pair are determined on the fibres.
* `TauCeti.existsUnique_singularCohomology_thomPairOver_iUnion`: compatible top-degree classes
  over an arbitrary trivializing open cover glue uniquely over its union.
* `TauCeti.existsUnique_singularCohomology_thomPair_of_iUnion_eq_univ`,
  `TauCeti.singularCohomology_thomPair_ext`: the same for a cover of the base, stated on the Thom
  pair `(E, E₀)` and on fibres.
* `TauCeti.exists_singularCohomology_thomPair_fiber`: local classes realizing prescribed fibre
  classes near every point glue to a class of the Thom pair `(E, E₀)`.
* `TauCeti.existsUnique_singularCohomology_thomPair_fiber_of_two_eq_zero`: when `2 = 0` in the
  coefficients, every class of `(F, F ∖ {0})` spreads uniquely to a class of `(E, E₀)` restricting
  on each fibre to its pull-back along every linear trivialization.
* `TauCeti.exists_isThomClass_of_two_eq_zero`: every real vector bundle has a Thom class with
  coefficients in a ring in which `2 = 0`, such as a field of characteristic two.
* `TauCeti.existsUnique_isThomClass_of_subsingleton_units`: every real vector bundle has a unique
  Thom class with coefficients in a ring whose only unit is `1`, such as `ZMod 2`.
* `TauCeti.IsThomClass.ne_zero`: over a nonempty base, a Thom class with coefficients in a
  nontrivial ring is nonzero.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, §10, Lemma 10.3 and
  the proof of Theorem 10.4 (finite trivializing unions and directed unions of chains).
* A. Hatcher, *Algebraic Topology*, §4.D, Theorem 4D.10 and its proof, which also covers
  `ℤ/2` coefficients for bundles without an orientation.
-/

public noncomputable section

open Bundle CategoryTheory Limits Set Module

universe w v u

namespace TauCeti

section DirectedUnion

variable {B : Type w} [TopologicalSpace B] {F : Type w} [TopologicalSpace F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The filtered diagram of Thom pairs over finite unions of the chosen trivializing sets,
indexed by finite sets of base points. -/
def thomPairFiniteTrivializingUnionDiagram : Finset B ⥤ TopPair.{w} where
  obj s := thomPairOver F E (⋃ b ∈ s, (trivializationAt F E b).baseSet)
  map f := thomPairOverMap F E (biUnion_subset_biUnion_left f.le)
  map_id _ := thomPairOverMap_self F E
  map_comp _ _ := (thomPairOverMap_comp_thomPairOverMap F E _ _).symm

@[simp]
theorem thomPairFiniteTrivializingUnionDiagram_obj (s : Finset B) :
    (thomPairFiniteTrivializingUnionDiagram (F := F) (E := E)).obj s =
      thomPairOver F E (⋃ b ∈ s, (trivializationAt F E b).baseSet) := (rfl)

@[simp]
theorem thomPairFiniteTrivializingUnionDiagram_map {s t : Finset B} (f : s ⟶ t) :
    (thomPairFiniteTrivializingUnionDiagram (F := F) (E := E)).map f =
      eqToHom (thomPairFiniteTrivializingUnionDiagram_obj s) ≫
        thomPairOverMap F E (biUnion_subset_biUnion_left f.le) ≫
        eqToHom (thomPairFiniteTrivializingUnionDiagram_obj t).symm :=
  (conj_eqToHom_iff_heq _ _ (thomPairFiniteTrivializingUnionDiagram_obj s)
    (thomPairFiniteTrivializingUnionDiagram_obj t)).2 HEq.rfl

omit [∀ b, Zero (E b)] in
variable (F E) in
/-- The finite unions of the trivializing open sets of the bundle atlas increase with the finite
set of points. -/
theorem monotone_biUnion_baseSet_trivializationAt :
    Monotone fun s : Finset B ↦ ⋃ b ∈ s, (trivializationAt F E b).baseSet :=
  fun _ _ h ↦ biUnion_subset_biUnion_left h

/-- The inclusions from finite trivializing unions into the whole Thom pair. -/
def thomPairFiniteTrivializingUnionCocone :
    Cocone (thomPairFiniteTrivializingUnionDiagram (F := F) (E := E)) where
  pt := thomPair F E
  ι :=
    { app _ := thomPairOverMap F E (subset_univ _) ≫ (thomPairOverUnivIso F E).hom
      naturality _ _ _ := thomPairOverMap_comp_thomPairOverMap_assoc F E _ _ _ }

@[simp]
theorem thomPairFiniteTrivializingUnionCocone_pt :
    (thomPairFiniteTrivializingUnionCocone (F := F) (E := E)).pt = thomPair F E := (rfl)

@[simp]
theorem thomPairFiniteTrivializingUnionCocone_ι_app (s : Finset B) :
    (thomPairFiniteTrivializingUnionCocone (F := F) (E := E)).ι.app s =
      eqToHom (thomPairFiniteTrivializingUnionDiagram_obj s) ≫
        thomPairOverMap F E (subset_univ _) ≫ (thomPairOverUnivIso F E).hom ≫
        eqToHom thomPairFiniteTrivializingUnionCocone_pt.symm :=
  (conj_eqToHom_iff_heq _
    (thomPairOverMap F E (subset_univ _) ≫ (thomPairOverUnivIso F E).hom)
    (thomPairFiniteTrivializingUnionDiagram_obj s)
    (thomPairFiniteTrivializingUnionCocone_pt (F := F) (E := E))).2 HEq.rfl

/-- On ambient spaces, each finite-union cocone leg forgets the restriction to the union.
Heterogeneous equality keeps the diagram and cocone bodies unexposed. -/
theorem thomPairFiniteTrivializingUnionCocone_ι_app_fst (s : Finset B) :
    HEq (⇑(TopPair.Hom.fst
      ((thomPairFiniteTrivializingUnionCocone (F := F) (E := E)).ι.app s)))
      (Subtype.val : (π F E ⁻¹' ⋃ b ∈ s, (trivializationAt F E b).baseSet) →
        TotalSpace F E) := by
  unfold thomPairFiniteTrivializingUnionCocone thomPairFiniteTrivializingUnionDiagram
  apply heq_of_eq
  funext p
  -- Hom.fst preserves composition definitionally; erw also passes through the
  -- ConcreteCategory coercion from a TopCat morphism to its underlying function.
  erw [CategoryTheory.comp_apply, thomPairOverUnivIso_hom_fst_apply,
    thomPairOverMap_fst_apply]

/-- In every degree, the homology of the Thom pair is the filtered colimit of its homology
over finite trivializing unions, for coefficients with exact filtered colimits. -/
def isColimitMapCoconeSingularHomologyThomPairFiniteTrivializingUnion
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] (R : C) (n : ℕ) :
    IsColimit ((TopPair.singularHomologyFunctor R n).mapCocone
      (thomPairFiniteTrivializingUnionCocone (F := F) (E := E))) := by
  classical
  -- The characteristic HEq lemma identifies the abstract source and target of each leg
  -- with the restriction subtype and total space, without exposing the diagram's body.
  have hfst (s : Finset B) :
      (⇑(TopPair.Hom.fst
        ((thomPairFiniteTrivializingUnionCocone (F := F) (E := E)).ι.app s)) :
          (π F E ⁻¹' ⋃ b ∈ s, (trivializationAt F E b).baseSet) → TotalSpace F E) =
        Subtype.val := eq_of_heq (thomPairFiniteTrivializingUnionCocone_ι_app_fst s)
  -- Check compact absorption for both spaces of the pair, not just the total space.
  refine TopPair.isColimitMapCoconeSingularHomology R n
    (thomPairFiniteTrivializingUnionCocone (F := F) (E := E))
    (fun s ↦ by
      rw [hfst s]
      exact Topology.IsEmbedding.subtypeVal)
    (fun (K : Set (TotalSpace F E)) hcomp ↦ by
      -- Identify the abstract apex's topology with the total-space topology.
      have hcomp : IsCompact K := hcomp
      obtain ⟨s, hs⟩ := IsCompact.exists_finset_subset_preimage_biUnion_baseSet
        (F := F) (E := E) (K := K) hcomp
      exact ⟨s, fun p hp ↦ ⟨⟨p, hs hp⟩,
        congrFun (hfst s) _⟩⟩)
    (fun K hcomp ↦ by
      obtain ⟨s, hs⟩ := IsCompact.exists_finset_subset_preimage_biUnion_baseSet
        (F := F) (E := E) (hcomp.image continuous_subtypeVal)
      exact ⟨s, fun p hp ↦ ⟨⟨p.val, hs (mem_image_of_mem _ hp), p.property⟩, by
        apply Subtype.ext
        have h := TopPair.Hom.w_apply
          ((thomPairFiniteTrivializingUnionCocone (F := F) (E := E)).ι.app s)
          ⟨p.val, hs (mem_image_of_mem _ hp), p.property⟩
        rw [hfst s] at h
        exact h⟩⟩)

/-- Each leg of the homology cocone of finite trivializing unions is, up to the identifications
`TopPair.singularHomologyFunctor_obj`, the map induced by the restriction from the union to the
whole Thom pair. -/
@[reassoc]
theorem singularHomologyFunctor_mapCocone_thomPairFiniteTrivializingUnionCocone_ι_app
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) (s : Finset B) :
    ((TopPair.singularHomologyFunctor R n).mapCocone
        (thomPairFiniteTrivializingUnionCocone (F := F) (E := E))).ι.app s ≫
        eqToHom (by simp : ((TopPair.singularHomologyFunctor R n).mapCocone
          (thomPairFiniteTrivializingUnionCocone (F := F) (E := E))).pt =
            (thomPair F E).singularHomology R n) =
      eqToHom (by simp) ≫
        TopPair.singularHomologyMap (thomPairOverMap F E
          (subset_univ (⋃ b ∈ s, (trivializationAt F E b).baseSet)) ≫
            (thomPairOverUnivIso F E).hom) R n := by
  simp [TopPair.singularHomologyMap_comp]

/-- Applying `TopPair.singularHomologyFunctor` to `thomPairFiniteTrivializingUnionDiagram` at `s`
gives the singular homology of `thomPairOver` over that finite trivializing union. -/
theorem singularHomologyFunctor_obj_thomPairFiniteTrivializingUnionDiagram_obj
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) (s : Finset B) :
    (TopPair.singularHomologyFunctor R n).obj
        ((thomPairFiniteTrivializingUnionDiagram (F := F) (E := E)).obj s) =
      (thomPairOver F E (⋃ b ∈ s, (trivializationAt F E b).baseSet)).singularHomology R n := by
  rw [thomPairFiniteTrivializingUnionDiagram_obj, TopPair.singularHomologyFunctor_obj]

/-- Applying `TopPair.singularHomologyFunctor` to the cocone point of
`thomPairFiniteTrivializingUnionCocone` gives the singular homology of `thomPair F E`. -/
theorem singularHomologyFunctor_obj_thomPairFiniteTrivializingUnionCocone_pt
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    (TopPair.singularHomologyFunctor R n).obj
        (thomPairFiniteTrivializingUnionCocone (F := F) (E := E)).pt =
      (thomPair F E).singularHomology R n := by
  rw [thomPairFiniteTrivializingUnionCocone_pt, TopPair.singularHomologyFunctor_obj]

section BaseDirectedUnion

omit [∀ b, Zero (E b)]
variable (F E)

/-- Filtered diagram of finite unions of the chosen trivializing open sets in `B`. -/
def baseFiniteTrivializingUnionDiagram : Finset B ⥤ TopCat.{w} where
  obj s := TopCat.of ↥(⋃ b ∈ s, (trivializationAt F E b).baseSet)
  map f := TopCat.ofHom
    (ContinuousMap.inclusion (biUnion_subset_biUnion_left (Finset.coe_subset.2 f.le)))

/-- The object of `TauCeti.baseFiniteTrivializingUnionDiagram` at `s`. -/
@[simp]
theorem baseFiniteTrivializingUnionDiagram_obj (s : Finset B) :
    (baseFiniteTrivializingUnionDiagram (B := B) F E).obj s =
      TopCat.of ↥(⋃ b ∈ s, (trivializationAt F E b).baseSet) := (rfl)

/-- Morphisms in `TauCeti.baseFiniteTrivializingUnionDiagram` are subspace inclusions. -/
@[simp]
theorem baseFiniteTrivializingUnionDiagram_map {s t : Finset B} (f : s ⟶ t) :
    (baseFiniteTrivializingUnionDiagram (B := B) F E).map f =
      eqToHom (baseFiniteTrivializingUnionDiagram_obj F E s) ≫
        TopCat.ofHom
          (ContinuousMap.inclusion (biUnion_subset_biUnion_left (Finset.coe_subset.2 f.le))) ≫
        eqToHom (baseFiniteTrivializingUnionDiagram_obj F E t).symm :=
  (conj_eqToHom_iff_heq _ _ (baseFiniteTrivializingUnionDiagram_obj F E s)
    (baseFiniteTrivializingUnionDiagram_obj F E t)).2 HEq.rfl

/-- Cocone of inclusions from finite unions of the chosen trivializing open sets into `B`. -/
def baseFiniteTrivializingUnionCocone :
    Cocone (baseFiniteTrivializingUnionDiagram (B := B) F E) where
  pt := TopCat.of B
  ι := { app _ := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ }

/-- The cocone point of `TauCeti.baseFiniteTrivializingUnionCocone` is `TopCat.of B`. -/
@[simp]
theorem baseFiniteTrivializingUnionCocone_pt :
    (baseFiniteTrivializingUnionCocone (B := B) F E).pt = TopCat.of B := (rfl)

/-- The `s`-coprojection of `TauCeti.baseFiniteTrivializingUnionCocone` is `Subtype.val`. -/
@[simp]
theorem baseFiniteTrivializingUnionCocone_ι_app (s : Finset B) :
    (baseFiniteTrivializingUnionCocone (B := B) F E).ι.app s =
      eqToHom (baseFiniteTrivializingUnionDiagram_obj F E s) ≫
        TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ ≫
        eqToHom (baseFiniteTrivializingUnionCocone_pt F E).symm :=
  (conj_eqToHom_iff_heq _ (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    (baseFiniteTrivializingUnionDiagram_obj F E s)
    (baseFiniteTrivializingUnionCocone_pt (B := B) F E)).2 HEq.rfl

/-- Singular homology of `B` is the filtered colimit over finite unions of the chosen trivializing
open sets, for coefficients with exact filtered colimits. -/
def isColimitMapCoconeSingularHomologyBaseFiniteTrivializingUnion
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] (R : C) (p : ℕ) :
    IsColimit (((AlgebraicTopology.singularHomologyFunctor C p).obj R).mapCocone
      (baseFiniteTrivializingUnionCocone (B := B) F E)) := by
  have hhom (s : Finset B) : (⇑((baseFiniteTrivializingUnionCocone (B := B) F E).ι.app s) :
      (⋃ b ∈ s, (trivializationAt F E b).baseSet) → B) = Subtype.val :=
    eq_of_heq (by unfold baseFiniteTrivializingUnionCocone baseFiniteTrivializingUnionDiagram; rfl)
  refine isColimitMapCoconeSingularHomology R p (baseFiniteTrivializingUnionCocone F E)
    (fun s ↦ hhom s ▸ Topology.IsEmbedding.subtypeVal) fun L hL ↦ ?_
  obtain ⟨s, hs⟩ := (hL : IsCompact (L : Set B)).elim_finite_subcover _
    (fun b ↦ (trivializationAt F E b).open_baseSet) fun b _ ↦
      mem_iUnion.2 ⟨b, mem_baseSet_trivializationAt F E b⟩
  exact ⟨s, fun b hb ↦ ⟨⟨b, hs hb⟩, congrFun (hhom s) _⟩⟩

end BaseDirectedUnion

end DirectedUnion

section ArbitraryCover

open Topology

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {ι : Type w} (W : ι → Set B)

/-- The Thom pairs over finite unions of members of a cover. -/
private def thomCoverDiagram : Finset ι ⥤ TopPair.{w} where
  obj s := thomPairOver F E (⋃ i ∈ s, W i)
  map f := thomPairOverMap F E (biUnion_subset_biUnion_left f.le)
  map_id _ := by simp
  map_comp _ _ := (thomPairOverMap_comp_thomPairOverMap F E _ _).symm

/-- The finite restrictions map into the Thom pair over the entire union. -/
private def thomCoverCocone : Cocone (thomCoverDiagram (F := F) (E := E) W) where
  pt := thomPairOver F E (⋃ i, W i)
  ι :=
    { app _ := thomPairOverMap F E (iUnion₂_subset fun i _ ↦ subset_iUnion W i)
      naturality _ _ _ :=
        (thomPairOverMap_comp_thomPairOverMap F E _ _).trans (Category.comp_id _).symm }

/-- Compatible classes on the finite restrictions extend over their union. -/
private theorem existsUnique_thomCover
    {k : Type*} [CommRing k] [Linear k (ModuleCat.{w} k)] (R M : ModuleCat.{w} k)
    [Module.Projective k R]
    (hWo : ∀ i, IsOpen (W i))
    (hWe : ∀ i, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), W i ⊆ e.baseSet)
    (v : ∀ s : Finset ι,
      (thomPairOver F E (⋃ i ∈ s, W i)).singularCohomology R k M (finrank ℝ F))
    (hv : ∀ {s t : Finset ι} (hst : s ⊆ t), TopPair.singularCohomologyMap
      (thomPairOverMap F E (biUnion_subset_biUnion_left hst)) _ (v t) = v s) :
    ∃! x : (thomPairOver F E (⋃ i, W i)).singularCohomology R k M (finrank ℝ F),
      ∀ s : Finset ι, TopPair.singularCohomologyMap
        (thomPairOverMap F E (iUnion₂_subset fun i _ ↦ subset_iUnion W i)) _ x = v s := by
  let c := thomCoverCocone (F := F) (E := E) W
  have hfstK : ∀ K : Set c.pt.fst, IsCompact K →
      ∃ s, K ⊆ range (TopPair.Hom.fst (c.ι.app s)) := by
    -- Compact subsets of the total space project into finitely many members of the cover.
    intro K hK
    have hproj := hK.image ((FiberBundle.continuous_proj F E).comp continuous_subtypeVal)
    obtain ⟨s, hs⟩ := hproj.elim_finite_subcover W hWo (by rintro _ ⟨v, _, rfl⟩; exact v.property)
    refine ⟨s, fun v hv ↦ ⟨⟨v.val, hs ⟨v, hv, rfl⟩⟩, ?_⟩⟩
    exact thomPairOverMap_fst_apply F E _ _
  have hsndK : ∀ K : Set c.pt.snd, IsCompact K →
      ∃ s, K ⊆ range (TopPair.Hom.snd (c.ι.app s)) := by
    -- The same argument applies to the complement of the zero section.
    intro K hK
    have hproj := hK.image ((FiberBundle.continuous_proj F E).comp continuous_subtypeVal)
    obtain ⟨s, hs⟩ := hproj.elim_finite_subcover W hWo (by rintro _ ⟨v, _, rfl⟩; exact v.property.1)
    refine ⟨s, fun v hv ↦ ⟨⟨v.val, hs ⟨v, hv, rfl⟩, v.property.2⟩, ?_⟩⟩
    exact thomPairOverMap_snd_apply F E _ _
  exact TopPair.existsUnique_singularCohomology_of_directedUnion R M c
    (fun s ↦ by
      have h : ⇑(TopPair.Hom.fst (c.ι.app s)) =
          inclusion (preimage_mono (iUnion₂_subset fun i _ ↦ subset_iUnion W i)) :=
        funext (thomPairOverMap_fst_apply F E _)
      exact h.symm ▸ IsEmbedding.inclusion _) hfstK hsndK (finrank ℝ F)
    (fun s m hm ↦ isZero_singularHomology_thomPairOver_biUnion R s
      (fun i _ ↦ hWo i) (fun i _ ↦ hWe i) hm) v (fun f ↦ hv f.le)

/-- Compatible top-degree classes over an arbitrary trivializing open cover glue uniquely.
Compatibility need only be checked after restricting to the fibre over each point of an
overlap. Coefficients are `Hom(C(-; R), M)` over any commutative ring, with `R` projective. -/
theorem existsUnique_singularCohomology_thomPairOver_iUnion
    {k : Type*} [CommRing k] [Linear k (ModuleCat.{w} k)] (R M : ModuleCat.{w} k)
    [Module.Projective k R]
    (hWo : ∀ i, IsOpen (W i))
    (hWe : ∀ i, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), W i ⊆ e.baseSet)
    (u : ∀ i, (thomPairOver F E (W i)).singularCohomology R k M (finrank ℝ F))
    (hu : ∀ i j b (hi : b ∈ W i) (hj : b ∈ W j),
      TopPair.singularCohomologyMap (fiberThomPairOverMap F E hi) _ (u i) =
        TopPair.singularCohomologyMap (fiberThomPairOverMap F E hj) _ (u j)) :
    ∃! x : (thomPairOver F E (⋃ i, W i)).singularCohomology R k M (finrank ℝ F),
      ∀ i, TopPair.singularCohomologyMap (thomPairOverMap F E (subset_iUnion W i)) _ x = u i := by
  classical
  -- Finite gluing determines compatible classes on the filtered system of finite unions.
  choose v hv using fun s : Finset ι ↦ exists_singularCohomology_thomPairOver_biUnion s
    (fun i _ ↦ hWo i) (fun i _ ↦ hWe i) u (fun i _ j _ ↦ hu i j)
  have hfib (s : Finset ι) (i : ι) (hi : i ∈ s) (b : B) (hb : b ∈ W i) :
      TopPair.singularCohomologyMap
          (fiberThomPairOverMap F E (mem_iUnion₂_of_mem hi hb)) _ (v s) =
        TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ (u i) := by
    rw [← hv s i hi, ← TopPair.singularCohomologyMap_comp_apply,
      fiberThomPairOverMap_comp_thomPairOverMap]
  have hdet (s : Finset ι)
      (z : (thomPairOver F E (⋃ i ∈ s, W i)).singularCohomology R k M (finrank ℝ F))
      (hz : ∀ i (hi : i ∈ s) b (hb : b ∈ W i), TopPair.singularCohomologyMap
        (fiberThomPairOverMap F E (mem_iUnion₂_of_mem hi hb)) _ z =
          TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ (u i)) : z = v s := by
    refine singularCohomology_thomPairOver_biUnion_ext s (fun i _ ↦ hWo i)
      (fun i _ ↦ hWe i) fun b hb ↦ ?_
    obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.1 hb
    exact (hz i hi b hbi).trans (hfib s i hi b hbi).symm
  have hcompat {s t : Finset ι} (hst : s ⊆ t) : TopPair.singularCohomologyMap
      (thomPairOverMap F E (biUnion_subset_biUnion_left hst)) _ (v t) = v s := by
    apply hdet
    intro i hi b hb
    rw [← TopPair.singularCohomologyMap_comp_apply,
      fiberThomPairOverMap_comp_thomPairOverMap]
    exact hfib t i (hst hi) b hb
  obtain ⟨x, hx, huniq⟩ := existsUnique_thomCover W R M hWo hWe v hcompat
  have hxi (i : ι) :
      TopPair.singularCohomologyMap (thomPairOverMap F E (subset_iUnion W i)) _ x = u i := by
    rw [← hv {i} i (Finset.mem_singleton_self i), ← hx {i},
      ← TopPair.singularCohomologyMap_comp_apply, thomPairOverMap_comp_thomPairOverMap]
  refine ⟨x, hxi, fun y hy ↦ huniq y fun s ↦ hdet s _ ?_⟩
  intro i hi b hb
  rw [← TopPair.singularCohomologyMap_comp_apply,
    fiberThomPairOverMap_comp_thomPairOverMap]
  rw [← hy i, ← TopPair.singularCohomologyMap_comp_apply,
    fiberThomPairOverMap_comp_thomPairOverMap]

/-- Over a trivializing open cover of the base, a top-degree class of the Thom pair is determined
by its restrictions to the fibres. -/
private theorem singularCohomology_thomPair_ext_of_iUnion_eq_univ
    {k : Type*} [CommRing k] [Linear k (ModuleCat.{w} k)] {R M : ModuleCat.{w} k}
    [Module.Projective k R]
    (hW : ⋃ i, W i = univ) (hWo : ∀ i, IsOpen (W i))
    (hWe : ∀ i, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), W i ⊆ e.baseSet)
    {x y : (thomPair F E).singularCohomology R k M (finrank ℝ F)}
    (h : ∀ b, TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ x =
      TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ y) : x = y := by
  -- `ψ` restricts the Thom pair to the union of the cover; it has a left inverse.
  let ψ : thomPairOver F E (⋃ i, W i) ⟶ thomPair F E :=
    thomPairOverMap F E (subset_univ _) ≫ (thomPairOverUnivIso F E).hom
  have hψ (z : (thomPair F E).singularCohomology R k M (finrank ℝ F)) :
      TopPair.singularCohomologyMap ((thomPairOverUnivIso F E).inv ≫ thomPairOverMap F E hW.ge) _
        (TopPair.singularCohomologyMap ψ _ z) = z := by
    rw [← TopPair.singularCohomologyMap_comp_apply]
    simp [ψ]
  have hfib (i : ι) (b : B) (hb : b ∈ W i)
      (z : (thomPair F E).singularCohomology R k M (finrank ℝ F)) :
      TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _
        (TopPair.singularCohomologyMap (thomPairOverMap F E (subset_iUnion W i)) _
          (TopPair.singularCohomologyMap ψ _ z)) =
        TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ z := by
    rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply]
    simp [ψ]
  -- Both restrictions to the union restrict over each `W i` like `x` does, so they agree.
  obtain ⟨_, _, huniq⟩ := existsUnique_singularCohomology_thomPairOver_iUnion W R M hWo hWe
    (fun i ↦ TopPair.singularCohomologyMap (thomPairOverMap F E (subset_iUnion W i)) _
      (TopPair.singularCohomologyMap ψ _ x))
    fun i j b hi hj ↦ by simp only [hfib]
  have hxy : TopPair.singularCohomologyMap ψ _ x = TopPair.singularCohomologyMap ψ _ y := by
    refine (huniq _ fun i ↦ rfl).trans (huniq _ fun i ↦ ?_).symm
    obtain ⟨e, _, he⟩ := hWe i
    refine e.singularCohomology_thomPairOver_ext he fun b hb ↦ ?_
    simp only [hfib]
    exact (h b).symm
  rw [← hψ x, hxy, hψ]

/-- **Compatible local classes over a trivializing open cover glue uniquely to the Thom pair.**
Let the open sets `W i` cover the base, each lying in the base set of a linear trivialization, and
let `u i ∈ Hʳ(E|_{W i}, E₀|_{W i}; R, M)`, `r = dim F` and `R` projective, have the same restriction
to the fibre pair `(E_b, E_b ∖ {0})` over every point `b` lying in two of the sets. Then there is a
unique class of `Hʳ(E, E₀; R, M)` whose restriction to the fibre over each `b ∈ W i` is that of
`u i`. The base need not be compact, Hausdorff or paracompact. -/
theorem existsUnique_singularCohomology_thomPair_of_iUnion_eq_univ
    {k : Type*} [CommRing k] [Linear k (ModuleCat.{w} k)] (R M : ModuleCat.{w} k)
    [Module.Projective k R]
    (hW : ⋃ i, W i = univ) (hWo : ∀ i, IsOpen (W i))
    (hWe : ∀ i, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), W i ⊆ e.baseSet)
    (u : ∀ i, (thomPairOver F E (W i)).singularCohomology R k M (finrank ℝ F))
    (hu : ∀ i j b (hi : b ∈ W i) (hj : b ∈ W j),
      TopPair.singularCohomologyMap (fiberThomPairOverMap F E hi) _ (u i) =
        TopPair.singularCohomologyMap (fiberThomPairOverMap F E hj) _ (u j)) :
    ∃! x : (thomPair F E).singularCohomology R k M (finrank ℝ F),
      ∀ i b (hb : b ∈ W i), TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ x =
        TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ (u i) := by
  obtain ⟨y, hy, -⟩ := existsUnique_singularCohomology_thomPairOver_iUnion W R M hWo hWe u hu
  let x := TopPair.singularCohomologyMap
    ((thomPairOverUnivIso F E).inv ≫ thomPairOverMap F E hW.ge) _ y
  have hx (i : ι) (b : B) (hb : b ∈ W i) :
      TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ x =
        TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ (u i) := by
    have hb' : fiberThomPairMap F E b ≫ (thomPairOverUnivIso F E).inv ≫
        thomPairOverMap F E hW.ge = fiberThomPairOverMap F E hb ≫
          thomPairOverMap F E (subset_iUnion W i) := by
      rw [← fiberThomPairOverMap_comp_thomPairOverUnivIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
        fiberThomPairOverMap_comp_thomPairOverMap, fiberThomPairOverMap_comp_thomPairOverMap]
    rw [← hy i, ← TopPair.singularCohomologyMap_comp_apply,
      ← TopPair.singularCohomologyMap_comp_apply, hb']
  refine ⟨x, hx, fun z hz ↦ singularCohomology_thomPair_ext_of_iUnion_eq_univ W hW hWo hWe
    fun b ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hW.ge (mem_univ b))
  rw [hz i b hi, hx i b hi]

/-- **Local classes with prescribed fibre restrictions glue**: if every point has an open
neighbourhood `W`, lying in the base set of a linear trivialization, over which some class of
`Hʳ(E|_W, E₀|_W; R, M)`, `r = dim F` and `R` projective, restricts on the fibre pair over each
`b ∈ W` to a prescribed class `g b ∈ Hʳ(E_b, E_b ∖ {0}; R, M)`, then some class of
`Hʳ(E, E₀; R, M)` restricts to `g b` on the fibre pair over every point `b`. The base is
arbitrary; by `TauCeti.singularCohomology_thomPair_ext` the class is unique. -/
theorem exists_singularCohomology_thomPair_fiber
    {k : Type*} [CommRing k] [Linear k (ModuleCat.{w} k)] {R M : ModuleCat.{w} k}
    [Module.Projective k R]
    (g : ∀ b, (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularCohomology
      R k M (finrank ℝ F))
    (hg : ∀ c, ∃ W : Set B, IsOpen W ∧ c ∈ W ∧
      (∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), W ⊆ e.baseSet) ∧
      ∃ u : (thomPairOver F E W).singularCohomology R k M (finrank ℝ F), ∀ b (hb : b ∈ W),
        TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ u = g b) :
    ∃ x : (thomPair F E).singularCohomology R k M (finrank ℝ F),
      ∀ b, TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ x = g b := by
  choose W hWo hcW hWe u hu using hg
  obtain ⟨x, hx, -⟩ := existsUnique_singularCohomology_thomPair_of_iUnion_eq_univ W R M
    (iUnion_eq_univ_iff.2 fun c ↦ ⟨c, hcW c⟩) hWo hWe u
    fun c c' b hc hc' ↦ (hu c b hc).trans (hu c' b hc').symm
  exact ⟨x, fun b ↦ (hx b b (hcW b)).trans (hu b b (hcW b))⟩

end ArbitraryCover

variable {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The homology of the Thom pair of a real vector bundle vanishes below the rank, for a model fibre
in the universe of the base: `TauCeti.isZero_singularHomology_thomPair` for such model fibres. -/
private theorem isZero_singularHomology_thomPair_sameUniverse
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
    (R : C) {n : ℕ} (hn : n < finrank ℝ F) :
    IsZero ((thomPair F E).singularHomology R n) := by
  rw [← TopPair.singularHomologyFunctor_obj (thomPair F E) R n]
  exact (isColimitMapCoconeSingularHomologyThomPairFiniteTrivializingUnion
    (F := F) (E := E) R n).isZero_pt (Functor.isZero _ fun s ↦ by
      simpa only [Functor.comp_obj, thomPairFiniteTrivializingUnionDiagram_obj,
        TopPair.singularHomologyFunctor_obj] using
        isZero_singularHomology_thomPairOver_biUnion R s
          (fun b _ ↦ (trivializationAt F E b).open_baseSet)
          (fun b _ ↦ ⟨trivializationAt F E b, inferInstance, subset_rfl⟩) hn)

/-- The homology of the Thom pair of a real vector bundle vanishes below the rank,
with coefficients in an abelian category with exact filtered colimits. The base is arbitrary, and
the model fibre may lie in any universe. -/
theorem isZero_singularHomology_thomPair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
    (R : C) {n : ℕ} (hn : n < finrank ℝ F) :
    IsZero ((thomPair F E).singularHomology R n) := by
  -- Read `E` with the model fibre `ULift (Fin r → ℝ)`, which lies in the universe of `B` and of
  -- the fibres, with the topology on its total space induced along the identity of points.
  obtain ⟨_, h_ind, _, _⟩ := VectorBundle.exists_modelFiber_ulift_fin.{w} F (𝕜 := ℝ) (E := E)
  exact (isZero_singularHomology_thomPair_sameUniverse R (by simpa using hn)).of_iso
    ((thomPair F E).singularHomologyMapIso R (thomPairModelFiberIso h_ind).symm n)

/-- **Morphisms out of the top-degree homology of the Thom pair are determined on the fibres**:
two morphisms out of `Hᵣ(E, E₀)`, `r = dim F`, which agree after the inclusion of the fibre pair
`(E_b, E_b ∖ {0})` over every point `b`, are equal. Equivalently, the images of the fibre pairs
generate `Hᵣ(E, E₀)`. The base is arbitrary; the coefficients lie in an abelian category with exact
filtered colimits. -/
theorem singularHomology_thomPair_hom_ext
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] {R T : C}
    {g g' : (thomPair F E).singularHomology R (finrank ℝ F) ⟶ T}
    (h : ∀ b, TopPair.singularHomologyMap (fiberThomPairMap F E b) R _ ≫ g =
      TopPair.singularHomologyMap (fiberThomPairMap F E b) R _ ≫ g') : g = g' := by
  -- The homology of the Thom pair is the colimit of its homology over finite unions of
  -- trivializing sets, over each of which `g` and `g'` are determined on the fibres.
  refine (cancel_epi (eqToHom (by simp : ((TopPair.singularHomologyFunctor R _).mapCocone
    (thomPairFiniteTrivializingUnionCocone (F := F) (E := E))).pt =
      (thomPair F E).singularHomology R (finrank ℝ F)))).1
    ((isColimitMapCoconeSingularHomologyThomPairFiniteTrivializingUnion
      (F := F) (E := E) R (finrank ℝ F)).hom_ext fun s ↦ ?_)
  rw [singularHomologyFunctor_mapCocone_thomPairFiniteTrivializingUnionCocone_ι_app_assoc,
    singularHomologyFunctor_mapCocone_thomPairFiniteTrivializingUnionCocone_ι_app_assoc,
    cancel_epi]
  exact singularHomology_thomPairOver_biUnion_hom_ext s
    (fun b _ ↦ (trivializationAt F E b).open_baseSet)
    (fun b _ ↦ ⟨trivializationAt F E b, inferInstance, subset_rfl⟩) fun b _ ↦ by
      simp only [← TopPair.singularHomologyMap_comp_assoc,
        fiberThomPairOverMap_comp_thomPairOverMap_assoc,
        fiberThomPairOverMap_comp_thomPairOverUnivIso_hom, h]

/-- The relative cohomology of a real vector bundle modulo its nonzero vectors vanishes
below the rank, over an arbitrary base and with projective chain coefficients. The model fibre may
lie in any universe. -/
theorem isZero_singularCohomology_thomPair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] {k : Type*} [CommRing k] [Linear k (ModuleCat.{w} k)]
    (R M : ModuleCat.{w} k) [Module.Projective k R] {n : ℕ} (hn : n < finrank ℝ F) :
    IsZero ((thomPair F E).singularCohomology R k M n) :=
  TopPair.isZero_singularCohomology_of_isZero_singularHomology _ R M n fun _ hj ↦
    isZero_singularHomology_thomPair R (hj.trans_lt hn)

/-- **Pullback to the nonzero vectors is injective below the rank.** For a real vector bundle of
rank `r` over an arbitrary base and `n < r`, the pullback `Hⁿ(B) ⟶ Hⁿ(E₀)` along the restriction
`π₀ : E₀ → B` of the projection is injective, with projective chain coefficients: its kernel is the
image of the Euler class map out of `Hⁿ(E, E₀)`, which vanishes. -/
theorem injective_singularCohomologyMap_zeroSectionComplProjHom {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {k : Type*}
    [CommRing k] [Linear k (ModuleCat.{w} k)] (R M : ModuleCat.{w} k) [Module.Projective k R]
    {n : ℕ} (hn : n < finrank ℝ F) :
    Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (zeroSectionComplProjHom F E) n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨u, rfl⟩ :=
    (exact_eulerClass_singularCohomologyMap_zeroSectionComplProjHom R k M F E n x).1 hx
  rw [(ModuleCat.isZero_iff_subsingleton.1 (isZero_singularCohomology_thomPair R M hn)).elim u 0,
    map_zero]

/-- **A top-degree class of the Thom pair is determined by its restrictions to the fibres**, over
an arbitrary base, with projective chain coefficients. -/
theorem singularCohomology_thomPair_ext
    {k : Type*} [CommRing k] [Linear k (ModuleCat.{w} k)] {R M : ModuleCat.{w} k}
    [Module.Projective k R]
    {x y : (thomPair F E).singularCohomology R k M (finrank ℝ F)}
    (h : ∀ b, TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ x =
      TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ y) : x = y :=
  singularCohomology_thomPair_ext_of_iUnion_eq_univ (fun b ↦ (trivializationAt F E b).baseSet)
    (iUnion_eq_univ_iff.2 fun b ↦ ⟨b, mem_baseSet_trivializationAt F E b⟩)
    (fun b ↦ (trivializationAt F E b).open_baseSet)
    (fun b ↦ ⟨trivializationAt F E b, inferInstance, subset_rfl⟩) h

/-- **In characteristic two, every class of the model fibre pair spreads to the Thom pair.** If
`2 = 0` in the commutative ring `K`, then for every class `g ∈ Hʳ(F, F ∖ {0}; R, M)`, `r = dim F`
and `R` projective, there is a unique class of `Hʳ(E, E₀; R, M)` whose restriction to the fibre
pair `(E_b, E_b ∖ {0})` over every point `b` is the pull-back of `g` along every linear
trivialization whose base set contains `b`. No orientation of the bundle is needed, and the base is
arbitrary. With an orientation instead of `2 = 0`, the analogous statement is
`TauCeti.VectorBundleOrientation.existsUnique_singularCohomology_thomPair_fiber`. -/
theorem existsUnique_singularCohomology_thomPair_fiber_of_two_eq_zero {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0) {R M : ModuleCat.{w} K} [Module.Projective K R]
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R K M
      (finrank ℝ F)) :
    ∃! u : (thomPair F E).singularCohomology R K M (finrank ℝ F),
      ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet),
        TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
          TopPair.singularCohomologyMap
            (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g := by
  -- The local classes over the trivializing sets, pulled back from `g`, agree on every fibre, since
  -- two trivializations read `g` alike when `2 = 0`; so they glue.
  choose u hu using fun c ↦
    (trivializationAt F E c).exists_singularCohomology_thomPairOver_fiber ℝ subset_rfl g
  obtain ⟨x, hx, -⟩ := existsUnique_singularCohomology_thomPair_of_iUnion_eq_univ
    (fun c ↦ (trivializationAt F E c).baseSet) R M
    (iUnion_eq_univ_iff.2 fun b ↦ ⟨b, mem_baseSet_trivializationAt F E b⟩)
    (fun c ↦ (trivializationAt F E c).open_baseSet)
    (fun c ↦ ⟨trivializationAt F E c, inferInstance, subset_rfl⟩) u
    fun c c' b hc hc' ↦ by
      rw [hu c b hc, hu c' b hc']
      exact ((trivializationAt F E c).singularCohomologyMap_complZeroPairIso_hom_eq_of_two_eq_zero
        _ h2 hc hc' g).symm
  have hx' (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet) :
      TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ x =
        TopPair.singularCohomologyMap
          (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g := by
    rw [hx b b (mem_baseSet_trivializationAt F E b), hu]
    exact ((trivializationAt F E b).singularCohomologyMap_complZeroPairIso_hom_eq_of_two_eq_zero e
      h2 (mem_baseSet_trivializationAt F E b) hb g).symm
  refine ⟨x, hx', fun y hy ↦ singularCohomology_thomPair_ext fun b ↦ ?_⟩
  have hb := mem_baseSet_trivializationAt F E b
  exact (hy (trivializationAt F E b) b hb).trans (hx' (trivializationAt F E b) b hb).symm

/-- In characteristic two a real vector bundle whose model fibre lies in the universe of the base
has a Thom class: `TauCeti.exists_isThomClass_of_two_eq_zero` for such model fibres. -/
private theorem exists_isThomClass_of_two_eq_zero_sameUniverse (K : Type w) [CommRing K]
    (h2 : (2 : K) = 0) :
    ∃ u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F), IsThomClass F E u := by
  -- A generator `g` of the local cohomology `Hʳ(F, F ∖ {0}; K) ≅ K`, spread over the Thom pair.
  obtain ⟨g, hg⟩ := exists_span_singularCohomology_complSingleton_eq_top (k := K)
    (OpenPartialHomeomorph.refl F) (mem_univ 0)
  obtain ⟨u, hu, -⟩ := existsUnique_singularCohomology_thomPair_fiber_of_two_eq_zero (E := E) h2 g
  -- On each fibre it is the pull-back of `g` along a linear trivialization, which generates.
  refine ⟨u, isThomClass_iff.2 ⟨inferInstance, fun b ↦ ?_⟩⟩
  rw [hu (trivializationAt F E b) b (mem_baseSet_trivializationAt F E b)]
  exact ((TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K)
    (finrank ℝ F)).mapIso ((trivializationAt F E b).continuousLinearEquivAt ℝ b
      (mem_baseSet_trivializationAt F E b)).complZeroPairIso.op
        ).toLinearEquiv.span_singleton_apply_eq_top_iff.2 hg

/-- **In characteristic two every real vector bundle has a Thom class**: if `2 = 0` in the
commutative ring `K`, for instance for every field of characteristic two, then there is a class
of `Hʳ(E, E₀; K, K)`, `r = dim F`, restricting to a generator of `Hʳ(E_b, E_b ∖ {0}; K, K) ≅ K` on
every fibre. No orientation of the bundle is needed, the base is arbitrary, and the model fibre may
lie in any universe. It is unique when `1` is the only unit of `K`
(`TauCeti.existsUnique_isThomClass_of_subsingleton_units`); in general any unit multiple of it is
again a Thom class. -/
theorem exists_isThomClass_of_two_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (K : Type w) [CommRing K] (h2 : (2 : K) = 0) :
    ∃ u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F), IsThomClass F E u := by
  -- Read `E` with the model fibre `ULift (Fin r → ℝ)`, which lies in the universe of `B` and of
  -- the fibres, with the topology on its total space induced along the identity of points.
  obtain ⟨_, h_ind, _, _⟩ := VectorBundle.exists_modelFiber_ulift_fin.{w} F (𝕜 := ℝ) (E := E)
  exact (exists_isThomClass_iff_of_isInducing h_ind (by simp)).2
    (exists_isThomClass_of_two_eq_zero_sameUniverse K h2)

/-- The top-degree cohomology `Hʳ(E_b, E_b ∖ {0}; K, K)`, `r = dim F`, of a fibre pair is a copy of
the coefficient ring `K`. -/
private def fiberCohomologyEquivSelf (K : Type w) [CommRing K] (b : B) :
    (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F) ≃ₗ[K] K :=
  ((TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K)
    (finrank ℝ F)).mapIso ((trivializationAt F E b).continuousLinearEquivAt ℝ b
      (mem_baseSet_trivializationAt F E b)).complZeroPairIso.op).toLinearEquiv.symm.trans
    (singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of K K)
      (OpenPartialHomeomorph.refl F) (mem_univ (0 : F)))

omit [FiniteDimensional ℝ F] in
/-- **A Thom class is nonzero** over a nonempty base, with coefficients in a nontrivial commutative
ring `K`: it restricts on every fibre to a generator of `Hʳ(E_b, E_b ∖ {0}; K, K) ≅ K`, `r = dim F`,
which is not zero. -/
theorem IsThomClass.ne_zero [Nonempty B] {K : Type w} [CommRing K] [Nontrivial K]
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u) : u ≠ 0 := by
  have := (isThomClass_iff.1 hu).1
  rintro rfl
  let b : B := Classical.arbitrary B
  have h := (isThomClass_iff.1 hu).2 b
  rw [map_zero, Submodule.span_singleton_eq_bot.2 rfl] at h
  -- The fibre pair cohomology is a copy of `K`, and `⊥ = ⊤` would make it trivial.
  have := (Submodule.subsingleton_iff K).1 (subsingleton_iff_bot_eq_top.1 h)
  exact not_subsingleton K (fiberCohomologyEquivSelf (F := F) (E := E) K b).surjective.subsingleton

section SubsingletonUnits

variable (K : Type w) [CommRing K] [Subsingleton Kˣ]

/-- With coefficients in a ring whose only unit is `1`, the top-degree cohomology of a fibre pair,
being isomorphic to `K`, has a single generator. -/
private theorem eq_of_span_fiber_eq_top {b : B}
    {x y : (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hx : Submodule.span K {x} = ⊤) (hy : Submodule.span K {y} = ⊤) : x = y :=
  LinearEquiv.eq_of_span_singleton_eq_top (fiberCohomologyEquivSelf (F := F) K b) hx hy

/-- **Every real vector bundle has a unique Thom class** with coefficients in a commutative ring
`K` whose only unit is `1`, such as `ZMod 2`: there is exactly one class of `Hʳ(E, E₀; K, K)`,
`r = dim F`, restricting to a generator of `Hʳ(E_b, E_b ∖ {0}; K, K) ≅ K` on every fibre. No
orientation of the bundle is needed, and the base is arbitrary; for `K = ZMod 2` this is the
mod `2` Thom class. -/
theorem existsUnique_isThomClass_of_subsingleton_units :
    ∃! u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F), IsThomClass F E u := by
  -- The unit `-1` is `1`, so `2 = 0` and a Thom class exists.
  have h2 : (2 : K) = 0 := by
    have h : ((-1 : Kˣ) : K) = ((1 : Kˣ) : K) := congrArg _ (Subsingleton.elim _ _)
    rw [Units.val_neg, Units.val_one] at h
    linear_combination -h
  obtain ⟨x, hx⟩ := exists_isThomClass_of_two_eq_zero (F := F) (E := E) K h2
  -- It is unique, since every fibre class has a single generator.
  exact ⟨x, hx, fun y hy ↦ singularCohomology_thomPair_ext fun b ↦ eq_of_span_fiber_eq_top K
    ((isThomClass_iff.1 hy).2 b) ((isThomClass_iff.1 hx).2 b)⟩

end SubsingletonUnits

end TauCeti
