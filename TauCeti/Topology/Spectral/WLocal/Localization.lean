/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.WLocal.Basic
public import TauCeti.Topology.Spectral.Limits.Basic
import TauCeti.Topology.Spectral.SpectralMap
import TauCeti.Topology.Spectral.ConnectedComponents
import Mathlib.Topology.WithTopology

/-!
# The w-localization of a spectral space

To keep a separate copy of the generalizations of each point of `X`, take the pairs `(x, y)`
with `y ⤳ x` in the product of the constructible topology and the original topology. The
first projection identifies the space of connected components with `WithConstructibleTopology X`.
The second projection is universal for spectral maps from w-local spaces, provided the lifts
are required to preserve closed points. Even when `X` is w-local, these two projections need
not agree as functions to the underlying set of `X`.

This is the topological construction of Bhatt–Scholze, *The pro-étale topology for schemes*,
Lemma 2.1.10 and Remark 2.1.11, used in Scholze, *Étale cohomology of diamonds*, §7,
Proposition 7.12 and Lemmas 7.13–7.14. We work directly in the mixed product rather than
passing to a system of finite spaces.
-/

public section

open Function Set Topology TopologicalSpace

namespace TauCeti

/-- The w-localization of `X`, with the subspace topology from `X_cons × X`. -/
abbrev WLocalization (X : Type*) [TopologicalSpace X] :=
  ↥{p : WithConstructibleTopology X × X | p.2 ⤳ p.1.ofTopology}

namespace WLocalization

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The label of a component, with the constructible topology. -/
def componentLabel (p : WLocalization X) : WithConstructibleTopology X := p.val.1

/-- The counit forgets the choice of specialization. -/
def toBase (p : WLocalization X) : X := p.val.2

@[simp]
theorem componentLabel_mk (x : WithConstructibleTopology X) (y : X) (h : y ⤳ x.ofTopology) :
    componentLabel (X := X) ⟨(x, y), h⟩ = x := (rfl)

@[simp]
theorem toBase_mk (x : WithConstructibleTopology X) (y : X) (h : y ⤳ x.ofTopology) :
    toBase (X := X) ⟨(x, y), h⟩ = y := (rfl)

/-- The point in the base generalizes the component label. -/
theorem specializes (p : WLocalization X) : p.toBase ⤳ p.componentLabel.ofTopology :=
  p.property

@[ext]
theorem ext {p q : WLocalization X} (hx : p.componentLabel = q.componentLabel)
    (hy : p.toBase = q.toBase) : p = q :=
  Subtype.ext (Prod.ext hx hy)

@[fun_prop]
theorem continuous_componentLabel : Continuous (componentLabel (X := X)) :=
  continuous_subtypeVal.fst

@[fun_prop]
theorem continuous_toBase : Continuous (toBase (X := X)) := continuous_subtypeVal.snd

/-- The diagonal point is the distinguished specialization in the fibre over `x`. -/
def diagonal (x : WithConstructibleTopology X) : WLocalization X :=
  ⟨(x, x.ofTopology), specializes_rfl⟩

@[simp]
theorem componentLabel_diagonal (x : WithConstructibleTopology X) :
    (diagonal x).componentLabel = x := (rfl)

@[simp]
theorem toBase_diagonal (x : WithConstructibleTopology X) :
    (diagonal x).toBase = x.ofTopology := (rfl)

@[fun_prop]
theorem continuous_diagonal [PrespectralSpace X] : Continuous (diagonal (X := X)) :=
  (continuous_id.prodMk (continuous_ofTopology_withConstructibleTopology X)).subtype_mk _

/-- The counit is surjective, even before imposing spectrality on the base. -/
theorem surjective_toBase : Surjective (toBase (X := X)) := fun x ↦
  ⟨diagonal (WithTopology.toTopology _ x), by simp⟩

/-- Every point specializes to the diagonal pair in its fibre. -/
theorem specializes_diagonal (p : WLocalization X) : p ⤳ diagonal p.componentLabel :=
  (subtype_specializes_iff _ _).mpr (specializes_rfl.prod p.specializes)

/-- The fibre with label `x` has exactly the original subspace topology on the
generalizations of `x`. -/
def componentFibre (x : WithConstructibleTopology X) :
    {p : WLocalization X // p.componentLabel = x} ≃ₜ {y : X // y ⤳ x.ofTopology} where
  toFun p := ⟨p.val.toBase, by simpa only [p.property] using p.val.specializes⟩
  invFun y := ⟨⟨(x, y.val), y.property⟩, rfl⟩
  left_inv p := Subtype.ext (ext p.property.symm rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem componentFibre_apply (x : WithConstructibleTopology X)
    (p : {p : WLocalization X // p.componentLabel = x}) :
    (componentFibre x p).val = p.val.toBase := (rfl)

@[simp]
theorem toBase_componentFibre_symm (x : WithConstructibleTopology X)
    (y : {y : X // y ⤳ x.ofTopology}) :
    ((componentFibre x).symm y).val.toBase = y.val := (rfl)

section Prespectral

variable [PrespectralSpace X] [T0Space X]

/-- The closed points are exactly the diagonal pairs. -/
theorem mem_closedPoints_iff {p : WLocalization X} :
    p ∈ closedPoints (WLocalization X) ↔ p.toBase = p.componentLabel.ofTopology := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ closure_subset_iff_isClosed.mp ?_⟩
  · have heq : diagonal p.componentLabel = p := p.specializes_diagonal.mem_closed hp rfl
    exact (congrArg toBase heq).symm
  · intro q hq
    have h := specializes_iff_mem_closure.mpr hq
    have he := (h.map continuous_componentLabel).eq
    apply ext he.symm
    exact (q.specializes.antisymm (by rw [← he, ← hp]; exact h.map continuous_toBase)).eq.trans
      (by rw [← he, hp])

@[simp]
theorem isClosed_singleton_diagonal (x : WithConstructibleTopology X) :
    IsClosed {diagonal x} := mem_closedPoints_iff.mpr (by simp)

theorem range_diagonal : range (diagonal (X := X)) = closedPoints (WLocalization X) := by
  ext p
  exact ⟨by rintro ⟨x, rfl⟩; exact isClosed_singleton_diagonal x,
    fun hp ↦ ⟨p.componentLabel, ext rfl (mem_closedPoints_iff.mp hp).symm⟩⟩

/-- A non-diagonal pair is separated from the diagonal by a compact open of `X` containing
its generalizing endpoint but not its label. -/
theorem isClosed_closedPoints : IsClosed (closedPoints (WLocalization X)) := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_)
  have hn : ¬ p.componentLabel.ofTopology ⤳ p.toBase := fun h ↦
    hp (mem_closedPoints_iff.mpr (p.specializes.antisymm h).eq)
  obtain ⟨U, ho, hc, hy, hx⟩ := PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact.mp hn
  refine ⟨toBase ⁻¹' U ∩ componentLabel ⁻¹' (WithTopology.ofTopology ⁻¹' U)ᶜ, ?_,
    (ho.preimage continuous_toBase).inter
      ((hc.isClopen_preimage_ofTopology_of_isOpen ho).compl.isOpen.preimage
        continuous_componentLabel), hy, hx⟩
  exact fun q hq h ↦ hq.2 ((mem_closedPoints_iff.mp h) ▸ hq.1 : q.componentLabel.ofTopology ∈ U)

/-- The diagonal embeds the patch space as a closed subspace. -/
theorem isClosedEmbedding_diagonal : IsClosedEmbedding (diagonal (X := X)) :=
  ⟨IsEmbedding.of_leftInverse componentLabel_diagonal continuous_componentLabel continuous_diagonal,
    by rw [range_diagonal]; exact isClosed_closedPoints⟩

/-- Two points belong to the same connected component precisely when their labels agree. -/
theorem mk_eq_mk_iff {p q : WLocalization X} :
    ConnectedComponents.mk p = ConnectedComponents.mk q ↔ p.componentLabel = q.componentLabel := by
  refine ⟨fun h ↦ continuous_componentLabel.image_eq_of_connectedComponent_eq p q
    (ConnectedComponents.coe_eq_coe.mp h), fun h ↦ ?_⟩
  have hd (r : WLocalization X) : ConnectedComponents.mk (diagonal r.componentLabel) =
      ConnectedComponents.mk r := ConnectedComponents.coe_eq_coe'.mpr
    (r.specializes_diagonal.mem_closed isClosed_connectedComponent mem_connectedComponent)
  rw [← hd p, ← hd q, h]

/-- The component quotient is the base with the constructible topology. -/
def pi0 : ConnectedComponents (WLocalization X) ≃ₜ WithConstructibleTopology X where
  toFun := continuous_componentLabel.connectedComponentsLift
  invFun := ConnectedComponents.mk ∘ diagonal
  left_inv := ConnectedComponents.surjective_coe.forall.mpr fun _ ↦ mk_eq_mk_iff.mpr rfl
  right_inv _ := rfl
  continuous_toFun := continuous_componentLabel.connectedComponentsLift_continuous
  continuous_invFun := ConnectedComponents.continuous_coe.comp continuous_diagonal

@[simp]
theorem pi0_mk (p : WLocalization X) : pi0 (ConnectedComponents.mk p) = p.componentLabel :=
  continuous_componentLabel.connectedComponentsLift_apply_coe p

@[simp]
theorem pi0_symm_apply (x : WithConstructibleTopology X) :
    pi0.symm x = ConnectedComponents.mk (diagonal x) := (rfl)

end Prespectral

section Spectral

variable [SpectralSpace X]

/-- The specialization condition is pro-constructible even in the mixed product. -/
theorem isProConstructible : IsProConstructible
    {p : WithConstructibleTopology X × X | p.2 ⤳ p.1.ofTopology} := by
  have := spectralSpace_of_zeroDimensionalSpace (WithConstructibleTopology X)
  have hs : IsSpectralMap (Prod.snd : WithConstructibleTopology X × X → X) :=
    isProperMap_snd_of_compactSpace.isSpectralMap
  apply isProConstructible_iff_isClosed.mpr
  exact WithConstructibleTopology.isClosed_iff.mp <|
    (isClosed_setOfPred_specializes_withConstructibleTopology X).preimage
      (hs.continuous_withConstructibleTopology.prodMk
        (continuous_ofTopology_withConstructibleTopology _).fst)

instance : SpectralSpace (WLocalization X) := by
  have := spectralSpace_of_zeroDimensionalSpace (WithConstructibleTopology X)
  exact isProConstructible.spectralSpace

/-- The counit is a spectral map. -/
theorem isSpectralMap_toBase : IsSpectralMap (toBase (X := X)) := by
  have := spectralSpace_of_zeroDimensionalSpace (WithConstructibleTopology X)
  exact isProConstructible.isSpectralMap_snd

/-- The pair space is w-local: each component has its diagonal point as unique closed point,
and these points form a closed subset. -/
theorem isWLocalSpace : IsWLocalSpace (WLocalization X) := by
  rw [isWLocalSpace_def]
  refine ⟨inferInstance, (openCoversSplit_iff _).mpr fun p ↦ ?_, isClosed_closedPoints⟩
  refine ⟨diagonal p.componentLabel, ⟨ConnectedComponents.coe_eq_coe'.mp (mk_eq_mk_iff.mpr rfl),
    isClosed_singleton_diagonal _⟩, fun q ⟨hq, hc⟩ ↦ ?_⟩
  have h := mk_eq_mk_iff.mp (ConnectedComponents.coe_eq_coe'.mpr hq)
  exact ext h ((mem_closedPoints_iff.mp hc).trans (congrArg WithTopology.ofTopology h))

/-- Spectrality into the pair space can be tested on its two projections. Continuity
suffices for the component label since compact opens in the patch space are closed. -/
theorem isSpectralMap_iff {g : Y → WLocalization X} :
    IsSpectralMap g ↔ Continuous (componentLabel ∘ g) ∧ IsSpectralMap (toBase ∘ g) := by
  refine ⟨fun h ↦ ⟨continuous_componentLabel.comp h.continuous, isSpectralMap_toBase.comp h⟩,
    fun ⟨hx, hy⟩ ↦ ?_⟩
  have := spectralSpace_of_zeroDimensionalSpace (WithConstructibleTopology X)
  have hb := (PrespectralSpace.isTopologicalBasis (X := WithConstructibleTopology X)).prod
    (PrespectralSpace.isTopologicalBasis (X := X))
  have hi : IsInducing (Subtype.val : WLocalization X → _) := .subtypeVal
  refine isSpectralMap_of_isTopologicalBasis (f := g) (hi.isTopologicalBasis hb)
    (hi.continuous_iff.mpr (hx.prodMk hy.continuous)) ?_
  rintro _ ⟨_, ⟨U, ⟨-, hUc⟩, V, ⟨hVo, hVc⟩, rfl⟩, rfl⟩
  exact (hVc.preimage_of_isOpen hy hVo).inter_left (hUc.isClosed.preimage hx)

/-- The right-adjoint property: a spectral map from a w-local space lifts uniquely through
`toBase` as a spectral map preserving closed points. -/
theorem universal (hY : IsWLocalSpace Y) {f : Y → X} (hf : IsSpectralMap f) :
    ∃! g : Y → WLocalization X, IsWLocalMap g ∧ toBase ∘ g = f := by
  have := hY.spectralSpace
  let e := hY.closedPointsHomeomorphConnectedComponents
  let c (y : Y) := e.symm (ConnectedComponents.mk y)
  let label := WithTopology.toTopology (constructibleTopology X) ∘ f ∘ Subtype.val ∘ c
  -- On components, the base map evaluated at their closed points is patch-continuous.
  have hc : Continuous label := by
    have he := hY.isClosed_closedPoints.isClosedEmbedding_subtypeVal.isProperMap.isSpectralMap
    have h := hf.comp (he.comp e.symm.isProperMap.isSpectralMap)
    exact h.continuous_toTopology_constructibleTopology.comp ConnectedComponents.continuous_coe
  have hs (y : Y) : y ⤳ (c y : Y) :=
    hY.specializes_closedPointsHomeomorphConnectedComponents_symm_mk y
  let g : Y → WLocalization X := fun y ↦ ⟨(label y, f y), (hs y).map hf.continuous⟩
  refine ⟨g, ⟨⟨isSpectralMap_iff.mpr ⟨hc, hf⟩, ?_⟩, rfl⟩, ?_⟩
  · intro y hy
    have hcy : c y = ⟨y, hy⟩ := hY.closedPointsHomeomorphConnectedComponents_symm_mk ⟨y, hy⟩
    exact mem_closedPoints_iff.mpr (congrArg (f ∘ Subtype.val) hcy.symm)
  · rintro k ⟨hk, hfk⟩
    funext y
    refine ext ?_ (congrFun hfk y)
    -- Labels are constant under specialization and are forced at closed points.
    refine ((hs y).map (continuous_componentLabel.comp hk.isSpectralMap.continuous)).eq.trans ?_
    apply WithTopology.ofTopology_injective (constructibleTopology X)
    exact (mem_closedPoints_iff.mp (hk.mapsTo_closedPoints (c y).property)).symm.trans
      (congrFun hfk (c y))

end Spectral

/-! ### Functoriality and open subspaces -/

variable {f : X → Y} {g : Y → Z}

/-- Apply a continuous map to both endpoints of a specialization pair. -/
def map (hf : Continuous f) (p : WLocalization X) : WLocalization Y :=
  ⟨(WithTopology.toTopology _ (f p.componentLabel.ofTopology), f p.toBase), p.specializes.map hf⟩

@[simp]
theorem componentLabel_map (hf : Continuous f) (p : WLocalization X) :
    (map hf p).componentLabel = WithTopology.toTopology _ (f p.componentLabel.ofTopology) := (rfl)

@[simp]
theorem toBase_map (hf : Continuous f) (p : WLocalization X) :
    (map hf p).toBase = f p.toBase := (rfl)

@[simp]
theorem map_diagonal (hf : Continuous f) (x : WithConstructibleTopology X) :
    map hf (diagonal x) = diagonal (WithTopology.toTopology _ (f x.ofTopology)) := (rfl)

@[simp]
theorem map_id : map (continuous_id (X := X)) = id := by
  funext p
  exact ext (by simp) (by simp)

theorem map_comp (hg : Continuous g) (hf : Continuous f) :
    map (hg.comp hf) = map hg ∘ map hf := (rfl)

/-- Naturality of the counit. -/
theorem toBase_naturality (hf : Continuous f) : toBase ∘ map hf = f ∘ toBase := (rfl)

/-- The functorial map induced by a spectral map is w-local. -/
theorem isWLocalMap_map [SpectralSpace X] [SpectralSpace Y] (hf : IsSpectralMap f) :
    IsWLocalMap (map hf.continuous) := by
  refine ⟨isSpectralMap_iff.mpr ⟨hf.continuous_withConstructibleTopology.comp
    continuous_componentLabel, hf.comp isSpectralMap_toBase⟩, fun p hp ↦ ?_⟩
  simp only [mem_closedPoints_iff, toBase_map, componentLabel_map,
    WithTopology.ofTopology_toTopology, mem_closedPoints_iff.mp hp]

/-- For a generalizing map the image consists of entire label fibres, precisely those whose
labels lie in the image of the original map. For a spectral target these fibres are components. -/
theorem range_map (hf : Continuous f) (hg : GeneralizingMap f) :
    range (map hf) = componentLabel ⁻¹' (WithTopology.ofTopology ⁻¹' range f) := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.componentLabel.ofTopology, rfl⟩
  · rintro ⟨x, hx⟩
    have hs : p.toBase ⤳ f x := hx.symm ▸ p.specializes
    obtain ⟨y, hy, he⟩ := hg hs
    exact ⟨⟨(WithTopology.toTopology _ x, y), hy⟩, ext (WithTopology.ofTopology_injective _ hx) he⟩

/-- A quasi-compact open inclusion induces an open embedding of w-localizations. -/
theorem isOpenEmbedding_map [CompactSpace X] [SpectralSpace Y] (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (map hf.continuous) := by
  have := hf.spectralSpace
  have he := hf.isSpectralMap.continuous_withConstructibleTopology.isClosedEmbedding
    ((WithTopology.toTopology_injective _).comp
      (hf.injective.comp (WithTopology.ofTopology_injective _)))
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp
    ((he.isEmbedding.prodMap hf.isEmbedding).comp IsEmbedding.subtypeVal), ?_⟩
  rw [range_map _ hf.generalizingMap]
  exact (hf.isOpen_range.preimage (continuous_ofTopology_withConstructibleTopology Y)).preimage
    continuous_componentLabel

/-- A jointly surjective family of generalizing maps (in particular, an open cover)
remains jointly surjective after w-localization. -/
theorem iUnion_range_map_eq_univ {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    {f : ∀ i, A i → X} (hf : ∀ i, Continuous (f i)) (hg : ∀ i, GeneralizingMap (f i))
    (h : ⋃ i, range (f i) = univ) : ⋃ i, range (map (hf i)) = univ := by
  simp_rw [fun i ↦ range_map (hf i) (hg i)]
  rw [← preimage_iUnion, ← preimage_iUnion, h, preimage_univ, preimage_univ]

/-- On a Jacobson space the counit cannot be open if some closed point has quasi-compact
complement and a strict generalization. Its component is open, but its image with that point
removed is nonempty and contains no closed points. -/
theorem not_isOpenMap_toBase [JacobsonSpace X] {x y : X} (hx : IsClosed {x})
    (hc : IsCompact {x}ᶜ) (hy : y ⤳ x) (hne : y ≠ x) : ¬ IsOpenMap (toBase (X := X)) := by
  intro ho
  have hlabel : IsOpen (WithTopology.ofTopology ⁻¹' {x} : Set (WithConstructibleTopology X)) :=
    WithConstructibleTopology.isOpen_iff.mpr (hc.isOpen_constructibleTopology_of_isClosed hx)
  have hU := (ho _ (hlabel.preimage continuous_componentLabel)).inter hx.isOpen_compl
  have h := fun hnonempty ↦ nonempty_inter_closedPoints hnonempty hU.isLocallyClosed
  obtain ⟨_, ⟨⟨p, hp, rfl⟩, hz⟩, hclosed⟩ :=
    h ⟨y, ⟨⟨(WithTopology.toTopology _ x, y), hy⟩, rfl, rfl⟩, hne⟩
  have he : p.componentLabel.ofTopology = p.toBase := p.specializes.mem_closed hclosed rfl
  exact hz (he.symm.trans hp)

end WLocalization

end TauCeti
