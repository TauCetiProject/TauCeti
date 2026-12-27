/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.PartialComplex
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute

/-!
# The boundary atlas and the quotient of the absolute partial complex

The boundary term in the absolute partial complex has two descriptions. On a compact set
`K` the boundary atlas gives the invariant chains of its deformation pair over `K ∩ ∂X`,
in virtual dimension `d - 1`. The mapping cone uses the physical boundary of the ambient
deformation space in virtual dimension `d`, shifted by one. The shift negates the differential.

* `boundaryPairIso` identifies the two pairs equivariantly.
* `boundaryPartialVirtualComplexShiftIso` identifies their complexes, with the sign of
  `TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`. It respects the interval weights.
* `shortExact_partialVirtualDiagramToAbsolute` gives the short exact sequence of relative, absolute
  and boundary complexes before taking the flag total. The third term is the pushforward
  of the interval diagram of the boundary atlas.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Definitions 3.2.3, 4.2.5 and 4.2.6,
  Proposition 4.4.2.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-! ### Equivariant comparison of pairs -/

variable {I I' J J' B : Finset A}

/-- The deformation pair of the boundary atlas over `K ∩ ∂X` is equivariantly isomorphic
to the physical boundary pair over `K`. -/
def boundaryPairIso (I : Finset A) (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    𝒜.boundaryAtlas.deformationPairFunctor I hJB
        (Subtype.val ⁻¹' (K.unop : Set X)) ≅
      (𝒜.boundaryPairPresheaf I hJB).obj K := by
  refine NatIso.ofComponents (fun _ ↦ TopPair.ofSubsetIso
    (X := TopCat.of (𝒜.boundaryAtlas.deformationSpace I hJB))
    (Y := TopCat.of (𝒜.deformationBoundary I hJB))
    (B := (𝒜.boundaryAtlas.deformationSupport I hJB
      (Subtype.val ⁻¹' (K.unop : Set X)))ᶜ)
    (B' := (𝒜.boundarySupportHom I hJB K.unop)ᶜ)
    (𝒜.deformationBoundaryHomeomorph I hJB) (fun p ↦ ?_)) ?_
  · rw [Set.mem_compl_iff, Set.mem_compl_iff, 𝒜.boundarySupportHom_apply, Set.mem_preimage,
      val_deformationBoundaryHomeomorph, deformationBoundaryInclusion_mem_deformationSupport_iff]
  · intro x y g
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    rw [TopPair.ofSubsetIso_hom, deformationPairFunctor_map]
    dsimp only [boundaryPairPresheaf, supportPairPresheaf]
    rw [TopPair.ofSubsetActionFunctor_map]
    refine TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _
      fun p ↦ Subtype.ext ?_) ..
    -- The action on the physical boundary is the restriction of the ambient action.
    have heq := deformationBoundaryInclusion_deformationAction (I := I) (hJB := hJB)
      (𝒜 := 𝒜) g p
    rw [← val_deformationBoundaryHomeomorph, ← val_deformationBoundaryHomeomorph] at heq
    exact heq.trans (deformationSpace_smul_def g _).symm

@[simp]
theorem boundaryPairIso_hom_app_fst_apply (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    TopPair.Hom.fst ((𝒜.boundaryPairIso I hJB K).hom.app Y) p =
      𝒜.deformationBoundaryHomeomorph I hJB p := by
  -- The action functors evaluate to subset pairs by definition.
  erw [boundaryPairIso, NatIso.ofComponents_hom_app _ _, TopPair.ofSubsetIso_hom,
    TopPair.ofSubsetMap_fst_apply]
  rfl

@[simp]
theorem boundaryPairIso_inv_app_fst_apply (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst ((𝒜.boundaryPairIso I hJB K).inv.app Y) p =
      (𝒜.deformationBoundaryHomeomorph I hJB).symm p := by
  -- The action functors evaluate to subset pairs by definition.
  erw [boundaryPairIso, NatIso.ofComponents_inv_app _ _, TopPair.ofSubsetIso_inv,
    TopPair.ofSubsetMap_fst_apply]
  rfl

variable {𝒜}

/-- Under the identification of pairs the physical boundary inclusion is the inclusion
of the deformation pair of the boundary atlas. -/
@[reassoc]
theorem boundaryPairIso_hom_comp_boundaryPairInclusion_app (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPairIso I hJB K).hom ≫ (𝒜.boundaryPairInclusion I hJB).app K =
      𝒜.deformationBoundaryPairInclusion I hJB (K := K.unop)
        (K' := Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)
        (Compacts.coe_properPreimage _ _).superset := by
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _ (ConcreteCategory.ext_apply
    fun p ↦ ?_))
  simp only [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [𝒜.boundaryPairIso_hom_app_fst_apply _ _ _ p, boundaryPairInclusion_app_app_fst_apply]
  exact (val_deformationBoundaryHomeomorph hJB p).trans
    (𝒜.deformationBoundaryPairInclusion_app_fst_apply I hJB _ Y p).symm

/-- The boundary pair comparison commutes with shrinking the index interval. -/
@[reassoc]
theorem boundaryPairIso_hom_comp_boundaryPairArrow_app (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPairIso I hJB K).hom ≫ (𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB).app K =
      𝒜.boundaryAtlas.deformationPairArrow hII' hI'J' hJ'J hJB
          (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop) ≫
        (𝒜.boundaryPairIso I' (hJ'J.trans hJB) K).hom := by
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _ (ConcreteCategory.ext_apply
    fun p ↦ Subtype.ext ?_))
  simp only [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [𝒜.boundaryPairIso_hom_app_fst_apply _ _ _ p, boundaryPairArrow_app_app_fst_apply,
    coe_deformationBoundaryMap_apply,
    𝒜.boundaryAtlas.deformationPairArrow_app_fst_apply hII' hI'J' hJ'J hJB _ Y p,
    𝒜.boundaryPairIso_hom_app_fst_apply _ _ _ _]
  refine (congrArg (fun x ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl x 0)
    (val_deformationBoundaryHomeomorph hJB p)).trans ?_
  exact (deformationBoundaryInclusion_deformationMap p 0).symm.trans
    (val_deformationBoundaryHomeomorph (hJ'J.trans hJB) _).symm

/-- The comparison of boundary pairs commutes with restriction to a smaller compact set. -/
@[reassoc]
theorem boundaryPairIso_hom_comp_map (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.boundaryPairIso I hJB K).hom ≫ (𝒜.boundaryPairPresheaf I hJB).map h =
      𝒜.boundaryAtlas.deformationPairRestriction I hJB
        (SetLike.coe_subset_coe.2 (Compacts.properPreimage_mono
          𝒜.isClosed_baseBoundary.isProperMap_subtypeVal (leOfHom h.unop))) ≫
        (𝒜.boundaryPairIso I hJB L).hom := by
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _ (ConcreteCategory.ext_apply
    fun p ↦ ?_))
  simp only [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [𝒜.boundaryPairIso_hom_app_fst_apply _ _ _ p,
    𝒜.boundaryAtlas.deformationPairRestriction_app_fst_apply I hJB _ Y p,
    𝒜.boundaryPairIso_hom_app_fst_apply _ _ _ p]
  dsimp only [boundaryPairPresheaf]
  rw [supportPairPresheaf_map_app]
  -- The action functors evaluate to subset pairs by definition.
  exact (TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (𝒜.deformationBoundary I hJB))) _ _).trans
    (ConcreteCategory.id_apply _)

/-! ### The shift of the boundary chains -/

variable (k : Type u) [CommRing k]

variable (ρ) in
/-- The signed reindexing from boundary dimension `d - 1` to the shift by one in dimension
`d`, with the same obstruction space in both degrees. This abbreviation keeps the component
formulas for `invariantChainsFunctorReindexIso` available. -/
abbrev boundaryInvariantChainsShiftIso (B : Finset A) (d : ℤ) :
    invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ≅
      invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⋙
        shiftFunctor _ (1 : ℤ) :=
  -- Reindexing by -1 shifts by -(-1), which reduces to 1 in ℤ.
  invariantChainsFunctorReindexIso ρ k B (-1) (by omega)

variable (𝒜) in
/-- The boundary partial complex in dimension `d - 1` identifies with the shift by one of
the physical boundary chains in dimension `d`. After identifying the pairs, the sign in
degree `q` is `(-1)^(q+1)`, so the comparison takes the boundary differential to its negative. -/
def boundaryPartialVirtualComplexShiftIso (I : Finset A) (hJB : J ⊆ B) :
    𝒜.boundaryPartialVirtualComplex k I hJB ≅
      𝒜.boundaryPartialComplex k I hJB ⋙ shiftFunctor _ (1 : ℤ) := by
  let F := invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine NatIso.ofComponents (G := 𝒜.boundaryPairPresheaf I hJB ⋙ F)
    (fun K ↦ F.mapIso (𝒜.boundaryPairIso I hJB K)) ?_ ≪≫
    Functor.isoWhiskerLeft (𝒜.boundaryPairPresheaf I hJB)
      (boundaryInvariantChainsShiftIso ρ k B d) ≪≫
    (Functor.associator _ _ _).symm
  intro K L h
  rw [boundaryPartialVirtualComplex_map, partialVirtualComplex_map, Functor.comp_map]
  -- The mapIso components match after unfolding the pushforward at K and L to F applied
  -- to the deformation pairs over their preimages in the boundary.
  erw [Functor.mapIso_hom, Functor.mapIso_hom]
  exact (F.map_commSq (CommSq.mk
    (boundaryPairIso_hom_comp_map (𝒜 := 𝒜) (I := I) hJB h))).w.symm

/-- At `K` the comparison first transports invariant chains along the isomorphism of pairs,
then applies the signed reindexing with parameter `-1`. -/
theorem boundaryPartialVirtualComplexShiftIso_hom_app (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).hom.app K =
      (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          (𝒜.boundaryPairIso I hJB K).hom ≫
        (boundaryInvariantChainsShiftIso ρ k B d).hom.app
          ((𝒜.boundaryPairPresheaf I hJB).obj K) := by
  simp only [boundaryPartialVirtualComplexShiftIso, boundaryPartialComplex, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
    Functor.associator_inv_app, Category.comp_id]
  -- The pushforward at K is definitionally the invariant chains over the preimage of K.
  erw [NatIso.ofComponents_hom_app _ _, Functor.mapIso_hom]
  rfl

/-- The inverse comparison undoes the signed reindexing before transporting chains back
to the deformation pair of the boundary atlas. -/
theorem boundaryPartialVirtualComplexShiftIso_inv_app (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).inv.app K =
      (boundaryInvariantChainsShiftIso ρ k B d).inv.app
        ((𝒜.boundaryPairPresheaf I hJB).obj K) ≫
        (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          (𝒜.boundaryPairIso I hJB K).inv := by
  simp only [boundaryPartialVirtualComplexShiftIso, boundaryPartialComplex, Iso.trans_inv,
    NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Iso.symm_inv,
    Functor.associator_hom_app, Category.id_comp]
  -- The pushforward at K is definitionally the invariant chains over the preimage of K.
  erw [NatIso.ofComponents_inv_app _ _, Functor.mapIso_inv]
  rfl

/-- The shift comparison identifies the chain map from the boundary atlas with the shifted
inclusion of the chains on the physical boundary, using the same sign on the ambient chains. -/
@[reassoc]
theorem boundaryPartialVirtualComplexShiftIso_hom_app_comp_boundaryPartialComplexInclusion_app
    (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).hom.app K ≫
        ((𝒜.boundaryPartialComplexInclusion k I hJB).app K)⟦(1 : ℤ)⟧' =
      (𝒜.boundaryPartialVirtualComplexι k I hJB).app K ≫
        (boundaryInvariantChainsShiftIso ρ k B d).hom.app
          (𝒜.deformationPairFunctor I hJB K.unop) := by
  rw [boundaryPartialVirtualComplexShiftIso_hom_app, boundaryPartialComplexInclusion_app,
    boundaryPartialVirtualComplexι_app]
  let e := boundaryInvariantChainsShiftIso ρ k B d
  -- Associativity requires unfolding the boundary complexes at K to invariant chains
  -- on the two pairs.
  erw [Category.assoc, ← boundaryPairIso_hom_comp_boundaryPairInclusion_app, Functor.map_comp,
    Category.assoc]
  exact congrArg (_ ≫ ·) (e.hom.naturality ((𝒜.boundaryPairInclusion I hJB).app K)).symm

/-- The boundary shift comparison intertwines the unweighted interval maps. -/
@[reassoc]
theorem boundaryPartialVirtualComplexShiftIso_hom_app_comp_boundaryPartialComplexMap_app
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).hom.app K ≫
        ((𝒜.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB).app K)⟦(1 : ℤ)⟧' =
      (𝒜.boundaryAtlas.partialVirtualComplexMap k (d - 1) hII' hI'J' hJ'J hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        (𝒜.boundaryPartialVirtualComplexShiftIso k I' (hJ'J.trans hJB)).hom.app K := by
  simp only [boundaryPartialVirtualComplexShiftIso_hom_app, boundaryPartialComplexMap_app,
    partialVirtualComplexMap_app]
  let e := boundaryInvariantChainsShiftIso ρ k B d
  -- Paste the squares as a term since the complexes at K are invariant chains of the
  -- pairs by definition, and the composite with the shift functor maps f to the shifted map.
  exact (CommSq.horiz_comp
    ((invariantChainsFunctor ρ k B _).map_commSq (CommSq.mk
      (boundaryPairIso_hom_comp_boundaryPairArrow_app (𝒜 := 𝒜) hII' hI'J' hJ'J hJB K)))
    (CommSq.mk (e.hom.naturality ((𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB).app K)).symm)).w

variable (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- The boundary shift comparison intertwines the weighted interval arrows. -/
@[reassoc]
theorem boundaryPartialVirtualComplexShiftIso_hom_app_comp_boundaryPartialComplexArrow_app
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).hom.app K ≫
        ((𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB).app K)⟦(1 : ℤ)⟧' =
      (𝒜.boundaryAtlas.partialVirtualComplexArrow k hΓ (d - 1) hII' hI'J' hJ'J hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        (𝒜.boundaryPartialVirtualComplexShiftIso k I' (hJ'J.trans hJB)).hom.app K := by
  simp only [boundaryPartialComplexArrow_def, partialVirtualComplexArrow_def, NatTrans.app_smul,
    Functor.map_smul, Linear.comp_smul,
    boundaryPartialVirtualComplexShiftIso_hom_app_comp_boundaryPartialComplexMap_app]
  -- The pushforward at K evaluates the boundary atlas complex at the proper preimage of K.
  exact (Linear.smul_comp _ _ _ _ _ _).symm

/-! ### The boundary quotient of the absolute complex -/

variable (𝒜) in
/-- The map from the absolute complex to the boundary atlas. We use Mathlib's triangle
convention (negative first projection), followed by the inverse signed comparison. -/
def absolutePartialVirtualComplexToBoundary (I : Finset A) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualComplex k I hJB ⟶ 𝒜.boundaryPartialVirtualComplex k I hJB :=
  (NatTrans.mappingConeInrShortComplex (𝒜.boundaryPartialComplexInclusion k I hJB)).g ≫
    (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).inv

/-- On a compact set the boundary map is the third arrow of the mapping cone triangle
transported to the boundary atlas. -/
theorem absolutePartialVirtualComplexToBoundary_app (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialVirtualComplexToBoundary k I hJB).app K =
      (CochainComplex.mappingCone.triangle
        ((𝒜.boundaryPartialComplexInclusion k I hJB).app K)).mor₃ ≫
      (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).inv.app K := (rfl)

/-- Restriction from the relative to the absolute complex has zero boundary component. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexToAbsolute_comp_absolutePartialVirtualComplexToBoundary (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexToAbsolute k I hJB ≫ 𝒜.absolutePartialVirtualComplexToBoundary k I hJB =
      0 := by
  let S := NatTrans.mappingConeInrShortComplex (𝒜.boundaryPartialComplexInclusion k I hJB)
  have hf : 𝒜.partialVirtualComplexToAbsolute k I hJB = S.f :=
    NatTrans.ext (funext fun K ↦ 𝒜.partialVirtualComplexToAbsolute_app k I hJB K)
  rw [hf, absolutePartialVirtualComplexToBoundary]
  exact (S.zero_assoc (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).inv).trans Limits.zero_comp

/-- The relative, absolute and boundary partial complexes form a short exact sequence of
K-presheaves, without any invertibility condition on the group orders. -/
theorem shortExact_partialVirtualComplexToAbsolute (I : Finset A) (hJB : J ⊆ B) :
    (ShortComplex.mk _ _
      (partialVirtualComplexToAbsolute_comp_absolutePartialVirtualComplexToBoundary
        (𝒜 := 𝒜) (I := I) k hJB)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_
    (NatTrans.shortExact_mappingConeInrShortComplex (𝒜.boundaryPartialComplexInclusion k I hJB))
  -- The first two objects are the relative complex and its cone by definition.
  -- Unfolding absolutePartialVirtualComplexToBoundary gives the projection followed by the
  -- inverse shift comparison, so the second square reduces to identity composition.
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).symm
    ?_ (Category.id_comp _)
  refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  exact NatTrans.ext (funext fun K ↦ 𝒜.partialVirtualComplexToAbsolute_app k I hJB K)

/-- The map to the boundary atlas is natural for weighted interval arrows. -/
@[reassoc]
theorem absolutePartialVirtualComplexArrow_app_comp_absolutePartialVirtualComplexToBoundary_app
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialVirtualComplexArrow k hΓ hII' hI'J' hJ'J hJB).app K ≫
        (𝒜.absolutePartialVirtualComplexToBoundary k I' (hJ'J.trans hJB)).app K =
      (𝒜.absolutePartialVirtualComplexToBoundary k I hJB).app K ≫
        (𝒜.boundaryAtlas.partialVirtualComplexArrow k hΓ (d - 1) hII' hI'J' hJ'J hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) := by
  rw [absolutePartialVirtualComplexToBoundary_app, absolutePartialVirtualComplexToBoundary_app,
    absolutePartialVirtualComplexArrow_app]
  -- Paste the projection square of the cone triangle with the inverse comparison square.
  have hcone := (CochainComplex.mappingCone.triangleMap _ _
    ((𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB).app K)
    ((𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB).app K)
    (NatTrans.congr_app (boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow
      hΓ hII' hI'J' hJ'J hJB) K)).comm₃
  refine (CommSq.vert_comp (CommSq.mk hcone.symm)
    (CommSq.vert_inv
      (g := (𝒜.boundaryPartialVirtualComplexShiftIso k I hJB).app K)
      (h := (𝒜.boundaryPartialVirtualComplexShiftIso k I' (hJ'J.trans hJB)).app K) ?_)).w
  exact ⟨(boundaryPartialVirtualComplexShiftIso_hom_app_comp_boundaryPartialComplexArrow_app
    k hΓ hII' hI'J' hJ'J hJB K).symm⟩

variable (𝒜)

/-- The quotient map from the absolute interval diagram to the boundary atlas diagram. -/
def absolutePartialVirtualDiagramToBoundary (B : Finset A) :
    𝒜.absolutePartialVirtualDiagram k hΓ B ⟶ 𝒜.boundaryPartialVirtualDiagram k hΓ B where
  app x := 𝒜.absolutePartialVirtualComplexToBoundary k x.unop.fst.val x.unop.snd.property
  naturality _ _ f := by
    refine NatTrans.ext (funext fun K ↦ ?_)
    -- Composition at K requires unfolding the diagram objects to the interval complexes.
    erw [NatTrans.comp_app, NatTrans.comp_app _ ((𝒜.boundaryPartialVirtualDiagram k hΓ B).map f)]
    rw [absolutePartialVirtualDiagram_map, boundaryPartialVirtualDiagram_map_app]
    exact absolutePartialVirtualComplexArrow_app_comp_absolutePartialVirtualComplexToBoundary_app
      k hΓ _ _ _ _ K

@[simp]
theorem absolutePartialVirtualDiagramToBoundary_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.absolutePartialVirtualDiagramToBoundary k hΓ B).app x =
      𝒜.absolutePartialVirtualComplexToBoundary k x.unop.fst.val x.unop.snd.property := (rfl)

/-- The relative diagram maps to zero in the boundary diagram. -/
@[reassoc (attr := simp)]
theorem partialVirtualDiagramToAbsolute_comp_absolutePartialVirtualDiagramToBoundary
    (B : Finset A) :
    𝒜.partialVirtualDiagramToAbsolute k hΓ B ≫ 𝒜.absolutePartialVirtualDiagramToBoundary k hΓ B =
      0 := by
  ext x : 2
  rw [NatTrans.comp_app, partialVirtualDiagramToAbsolute_app,
    absolutePartialVirtualDiagramToBoundary_app, NatTrans.app_zero]
  exact partialVirtualComplexToAbsolute_comp_absolutePartialVirtualComplexToBoundary k _

/-- The relative, absolute and boundary interval diagrams form a short exact sequence of
diagrams of K-presheaves, with the boundary diagram pushed forward to the base. -/
theorem shortExact_partialVirtualDiagramToAbsolute (B : Finset A) :
    (ShortComplex.mk _ _
      (𝒜.partialVirtualDiagramToAbsolute_comp_absolutePartialVirtualDiagramToBoundary
        k hΓ B)).ShortExact := by
  refine ShortComplex.shortExact_of_forall_evaluation _ fun x ↦ ?_
  refine ShortComplex.shortExact_of_iso ?_
    (shortExact_partialVirtualComplexToAbsolute (𝒜 := 𝒜) k x.unop.fst.val x.unop.snd.property)
  -- Evaluation at x gives the three interval complexes by definition. The two app lemmas
  -- identify the evaluated diagram maps with the inclusion and boundary quotient at x.
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans ((partialVirtualDiagramToAbsolute_app hΓ B x).trans
      (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans ((𝒜.absolutePartialVirtualDiagramToBoundary_app k hΓ B x).trans
      (Category.comp_id _).symm)

end TauCeti.ImplicitAtlasWithBoundary
