/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Restrict
public import TauCeti.Topology.ImplicitAtlas.Trace
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# The partial virtual complexes of a restricted implicit atlas

Let `𝒞 = (𝒜.restrictThickening hC Y hY).restrictRegLocus hR` be the restriction of an implicit
atlas `𝒜` on `X` to a subthickening `C_I ⊆ X_I` over `Y ⊆ X`, with regular loci `R_I ⊆ C_I`, such
as a transverse cut (`TauCeti.ImplicitAtlas.Core.transverseCut`) or the fiber product
`Z = X₁ ×_M X₂` of two implicit atlases inside their product (`TauCeti.ImplicitAtlas.fiberProd`,
whose data are such a restriction of `𝒜₁.prod 𝒜₂` by `TauCeti.ImplicitAtlas.toCore_fiberProd`).
The inclusion of deformation spaces `ι : D^𝒞_(I,J,B) → D^𝒜_(I,J,B)`
(`TauCeti.ImplicitAtlas.Core.deformationInclusion`) is an equivariant map of pairs. This file
passes it to the deformation pairs and to the partial virtual complexes
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`).

* **The deformation pairs.** For subsets `K' ⊆ Y` and `K ⊆ X` with `K ∩ Y ⊆ K'`, `ι` maps the pair
  `(D^𝒞, D^𝒞 ∖ Z_K')` to `(D^𝒜, D^𝒜 ∖ Z_K)`, equivariantly for `Γ_B`
  (`TauCeti.ImplicitAtlas.Core.deformationPairInclusion`). It commutes with the restrictions of the
  deformation pairs along inclusions of supports
  (`TauCeti.ImplicitAtlas.Core.deformationPairRestriction_comp_deformationPairInclusion`) and with
  the comparisons `D_(I,J,B) → D_(I',J',B)` behind the interval arrows
  (`TauCeti.ImplicitAtlas.Core.deformationPairInclusion_comp_deformationPairArrow`).
* **The partial virtual complexes.** Taking invariant relative chains, the inclusion induces, for
  every `d`, a map of K-presheaves on `Y` from the partial virtual complex `R^𝒞_IJ` of `𝒞` to the
  pullback along `Y → X` (`TopCat.KPresheaf.pullback`) of that of `𝒜`, whose value on a compact
  `K ⊆ Y` is `R^𝒜_IJ(K)` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion`): in each
  degree `q` it is the map of invariant chains
  `C_(d + m_B - q)(D^𝒞, D^𝒞 ∖ Z_K) → C_(d + m_B - q)(D^𝒜, D^𝒜 ∖ Z_K)` of the inclusion.
  It commutes with the comparisons of partial virtual complexes and with the weighted interval
  arrows (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion_comp_pullback_map_
  partialVirtualComplexMap`, `TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion_comp_
  pullback_map_partialVirtualComplexArrow`), with the same weights `|Γ_(J ∖ J')|⁻¹`, since the
  groups of `𝒞` are those of `𝒜`.
* **The traces.** On the deformation pairs of the whole compact spaces `Y` and `X`, the inclusion
  keeps the obstruction coordinate, so it commutes with the projections `(e, t, x) ↦ e` to the
  obstruction pair `(E_B, E_B ∖ 0)`
  (`TauCeti.ImplicitAtlas.Core.deformationPairInclusion_comp_deformationPairToObstructionPair`), and
  with the partial traces `|Γ_J|⁻¹ · pr_e*` (`TauCeti.ImplicitAtlas.Core.invariantChainsFunctor_
  map_deformationPairInclusion_comp_partialVirtualTrace`), which have the same weights and the same
  target for `𝒞` and for `𝒜`.

Both partial complexes are formed with the same virtual dimension `d`: this is Pardon's raw
reindexing, a chain map with the unshifted boundary. For a fiber product of virtual dimension
`d_Z = d₁ + d₂ - n` inside the product of virtual dimension `d₁ + d₂`, the partial complexes of the
product formed with `d₁ + d₂` are those formed with `d_Z` shifted by `-n`, with the sign
`(-1)^(n (q - n))` in degree `q` (`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`); so in
the native grading of the product the inclusion raises the cochain degree by `n`, the codimension
of the diagonal of `M`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5 and 4.2.6 (the
  partial virtual complexes and their interval arrows) and the introduction to Section 5, which
  names the fiber-product property of virtual classes.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]

namespace Core

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {C : ∀ I : Finset A, Set (T I)}
  {hC : 𝒜.IsSubthickening C} {Y : Set X} {hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y}
  {R : ∀ I : Finset A, Set (C I)} (hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R)

/-! ### The deformation pairs -/

/-- **The inclusion of deformation pairs** `(D^𝒞_(I,J,B), D^𝒞_(I,J,B) ∖ Z_K') ⟶
(D^𝒜_(I,J,B), D^𝒜_(I,J,B) ∖ Z_K)` of the restriction `𝒞` of `𝒜` to a subthickening with regular
loci `R_I`, for subsets `K' ⊆ Y` and `K ⊆ X` with `K ∩ Y ⊆ K'`, induced by the inclusion of
deformation spaces. It is equivariant for `Γ_B`
(`TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationAction`), and a point outside `Z_K'`
goes to a point outside `Z_K`
(`TauCeti.ImplicitAtlas.Core.deformationInclusion_mem_deformationSupport_iff`). -/
def deformationPairInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) {K' : Set Y}
    {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K') :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationPairFunctor I hJB K' ⟶
      𝒜.deformationPairFunctor I hJB K where
  app _ := TopPair.ofSubsetMap (TopCat.ofHom (deformationInclusion hR I hJB))
    fun p hp h ↦ hp (deformationSupport_mono hK
      ((deformationInclusion_mem_deformationSupport_iff hR p).1 h))
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    dsimp only [deformationPairFunctor_map]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun p ↦ deformationInclusion_deformationAction hR g p)

/-- The inclusion of deformation pairs is the inclusion of deformation spaces. -/
@[simp]
theorem deformationPairInclusion_app_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K' : Set Y} {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K')
    (y : SingleObj ((α : B) → Γ α))
    (p : ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB) :
    TopPair.Hom.fst ((deformationPairInclusion hR I hJB hK).app y) p =
      deformationInclusion hR I hJB p :=
  TopPair.ofSubsetMap_fst_apply
    (X := TopCat.of (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB))
    _ _ p

/-- **The inclusion of deformation pairs commutes with the restrictions** of the deformation pairs
along inclusions of supports `K'₁ ⊆ K'₂` in `Y` and `K₁ ⊆ K₂` in `X`: both composites are induced
by the inclusion of deformation spaces. -/
@[reassoc]
theorem deformationPairRestriction_comp_deformationPairInclusion (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) {K'₁ K'₂ : Set Y} {K₁ K₂ : Set X} (h' : K'₁ ⊆ K'₂) (h : K₁ ⊆ K₂)
    (hK₁ : Subtype.val ⁻¹' K₁ ⊆ K'₁) (hK₂ : Subtype.val ⁻¹' K₂ ⊆ K'₂) :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationPairRestriction I hJB h' ≫
        deformationPairInclusion hR I hJB hK₁ =
      deformationPairInclusion hR I hJB hK₂ ≫ 𝒜.deformationPairRestriction I hJB h := by
  -- Both composites have ambient map `deformationInclusion`, since the restrictions are identities.
  refine NatTrans.ext (funext fun y ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  have h₁ := deformationPairRestriction_app_fst_apply
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR) I hJB h' y p
  have h₂ := deformationPairInclusion_app_fst_apply hR I hJB hK₂ y p
  have h₃ := deformationPairInclusion_app_fst_apply hR I hJB hK₁ y p
  have h₄ := deformationPairRestriction_app_fst_apply 𝒜 I hJB h y (deformationInclusion hR I hJB p)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h₁, h₂, h₃, h₄]

/-- **The inclusion of deformation pairs commutes with the comparisons** of deformation pairs
`D_(I,J,B) → D_(I',J',B)` (`TauCeti.ImplicitAtlas.Core.deformationPairArrow`), for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B` (`TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationMap`). -/
@[reassoc]
theorem deformationPairInclusion_comp_deformationPairArrow {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) {K' : Set Y} {K : Set X}
    (hK : Subtype.val ⁻¹' K ⊆ K') :
    deformationPairInclusion hR I hJB hK ≫ 𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationPairArrow hII' hI'J' hJ'J
          hJB K' ≫ deformationPairInclusion hR I' (hJ'J.trans hJB) hK := by
  refine NatTrans.ext (funext fun y ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  have h₁ := deformationPairInclusion_app_fst_apply hR I hJB hK y p
  have h₂ := deformationPairArrow_app_fst_apply
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR) hII' hI'J' hJ'J hJB K' y p
  have h₃ := deformationPairArrow_app_fst_apply 𝒜 hII' hI'J' hJ'J hJB K y
    (deformationInclusion hR I hJB p)
  have h₄ := deformationPairInclusion_app_fst_apply hR I' (hJ'J.trans hJB) hK y
    (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationMap hII' (hII'.trans hI'J')
      hJ'J hJB subset_rfl p 0)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h₁, h₂, h₃, h₄]
  exact (deformationInclusion_deformationMap hR hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p
    0).symm

/-! ### The partial virtual complexes -/

section Complexes

variable (k : Type u) [CommRing k] (d : ℤ)

/-- **The inclusion of partial virtual complexes** `R^𝒞_IJ(K) ⟶ R^𝒜_IJ(K)` of the restriction `𝒞`
of `𝒜` to a subthickening with regular loci `R_I`, for compact sets `K` of `Y`, read as compact
sets of `X` through the pullback of K-presheaves along `Y → X` (`TopCat.KPresheaf.pullback`): the
map of invariant relative chains
`C_(d + m_B - q)(D^𝒞, D^𝒞 ∖ Z_K; o_(E_B)^∨)^(Γ_B) → C_(d + m_B - q)(D^𝒜, D^𝒜 ∖ Z_K;
o_(E_B)^∨)^(Γ_B)` induced by the inclusion of deformation pairs, a map of K-presheaves. Both
complexes are formed with the same virtual dimension `d`. -/
def partialVirtualComplexInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplex k d I hJB ⟶
      (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).obj
        (𝒜.partialVirtualComplex k d I hJB) where
  app K := (invariantChainsFunctor ρ k B _).map
    (deformationPairInclusion hR I hJB (Set.preimage_image_eq _ Subtype.val_injective).subset)
  naturality K L h := by
    let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    exact F.congr_map (deformationPairRestriction_comp_deformationPairInclusion hR I hJB
      (SetLike.coe_subset_coe.2 (leOfHom h.unop))
      (Compacts.map_mono _ (TopCat.ofHom (ContinuousMap.subtypeVal Y)).hom.continuous
        (leOfHom h.unop)) _ _)

variable {k d}

/-- The component at `K` of the inclusion of partial virtual complexes is the map of invariant
relative chains induced by the inclusion of the deformation pairs of `K`. -/
theorem partialVirtualComplexInclusion_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    (partialVirtualComplexInclusion hR k d I hJB).app K =
      (invariantChainsFunctor ρ k B _).map (deformationPairInclusion hR I hJB
        (Set.preimage_image_eq _ Subtype.val_injective).subset) :=
  (rfl)

/-- **The inclusion of partial virtual complexes commutes with their comparisons**
`R_IJ ⟶ R_I'J'` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`), for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`. -/
@[reassoc]
theorem partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexMap
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    partialVirtualComplexInclusion hR k d I hJB ≫
        (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map
          (𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB) =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplexMap k d hII'
          hI'J' hJ'J hJB ≫ partialVirtualComplexInclusion hR k d I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pullback_map_app,
    partialVirtualComplexMap_app, partialVirtualComplexMap_app, partialVirtualComplexInclusion_app,
    partialVirtualComplexInclusion_app]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
  exact F.congr_map
    (deformationPairInclusion_comp_deformationPairArrow hR hII' hI'J' hJ'J hJB _)

/-- **The inclusion of partial virtual complexes commutes with the interval arrows**
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`): the comparisons commute with it, and the
weights `|Γ_(J ∖ J')|⁻¹` are the same, since the groups of the restriction are those of `𝒜`. -/
@[reassoc]
theorem partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexArrow
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    partialVirtualComplexInclusion hR k d I hJB ≫
        (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map
          (𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB) =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplexArrow k hΓ d hII'
          hI'J' hJ'J hJB ≫ partialVirtualComplexInclusion hR k d I' (hJ'J.trans hJB) := by
  -- Pulling back along `Y → X` commutes with scalar multiplication of maps of K-presheaves.
  have hsmul (r : k) (φ : 𝒜.partialVirtualComplex k d I hJB ⟶
      𝒜.partialVirtualComplex k d I' (hJ'J.trans hJB)) :
      (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map (r • φ) =
        r • (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map φ :=
    NatTrans.ext (funext fun _ ↦ rfl)
  rw [partialVirtualComplexArrow_def, partialVirtualComplexArrow_def, hsmul, Linear.comp_smul,
    Linear.smul_comp, partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexMap]

end Complexes

/-! ### The traces -/

section Traces

variable [CompactSpace X] [CompactSpace Y]

/-- **The inclusion of deformation pairs commutes with the projections to the obstruction pair**
`(e, t, x) ↦ e` (`TauCeti.ImplicitAtlas.Core.deformationPairToObstructionPair`), on the deformation
pairs of the whole spaces `Y` and `X`: the inclusion does not change the obstruction
coordinate. -/
@[reassoc]
theorem deformationPairInclusion_comp_deformationPairToObstructionPair (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B)
    (hK : Subtype.val ⁻¹' ((⊤ : Compacts (TopCat.of X)) : Set X) ⊆
      ((⊤ : Compacts (TopCat.of Y)) : Set Y)) :
    deformationPairInclusion hR I hJB hK ≫ 𝒜.deformationPairToObstructionPair I hJB =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationPairToObstructionPair I
        hJB := by
  refine NatTrans.ext (funext fun y ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  have h₁ := deformationPairInclusion_app_fst_apply hR I hJB hK y p
  have h₂ := deformationPairToObstructionPair_app_fst_apply I hJB y
    (deformationInclusion hR I hJB p)
  have h₃ := deformationPairToObstructionPair_app_fst_apply
    (𝒜 := (𝒜.restrictThickening hC Y hY).restrictRegLocus hR) I hJB y p
  rw [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, h₁, h₂, h₃]
  exact congrArg Prod.fst (val_deformationInclusion_apply hR p)

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-- **The inclusion of partial virtual complexes commutes with the traces**
(`TauCeti.ImplicitAtlas.Core.partialVirtualTrace`): on the partial virtual complexes of the whole
spaces, the trace `|Γ_J|⁻¹ · pr_e*` of `𝒜` after the inclusion is the trace of the restriction.
Both land in the invariant chains of the same obstruction pair `(E_B, E_B ∖ 0)`, with the same
weight, since the groups and obstruction spaces of the restriction are those of `𝒜`. -/
theorem invariantChainsFunctor_map_deformationPairInclusion_comp_partialVirtualTrace
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (hK : Subtype.val ⁻¹' ((⊤ : Compacts (TopCat.of X)) : Set X) ⊆
      ((⊤ : Compacts (TopCat.of Y)) : Set Y)) :
    (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
        (deformationPairInclusion hR I hJB hK) ≫ 𝒜.partialVirtualTrace k hΓ d I hJB =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualTrace k hΓ d I hJB := by
  have h := congrArg (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
    (deformationPairInclusion_comp_deformationPairToObstructionPair hR I hJB hK)
  rw [Functor.map_comp] at h
  rw [partialVirtualTrace_def, partialVirtualTrace_def, ← h]
  exact Linear.comp_smul _ _ _ _ _ _

end Traces

end Core

end TauCeti.ImplicitAtlas
