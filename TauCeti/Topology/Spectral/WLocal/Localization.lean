/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.WLocal.Basic
public import TauCeti.Topology.Spectral.ConnectedComponents
public import TauCeti.Topology.Spectral.Limits.Basic
import Mathlib.Topology.WithTopology

/-!
# The w-localization of a spectral space

The w-localization of `X` consists of specialization pairs `(x, y)` with `y ⤳ x`, with the
subspace topology from the constructible topology on the first factor and the original topology
on the second. Its connected components are the generalization spaces of the points of `X`.
The projection to the second factor is the counit of the w-localization construction.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, §2.1, Lemma 2.1.10.
* P. Scholze, *Étale cohomology of diamonds*, §7, Lemmas 7.13–7.14.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The w-localization of a space consists of pairs of a point in the constructible topology
and a generalization of that point in the original topology. -/
abbrev WLocalization (X : Type*) [TopologicalSpace X] :=
  {p : WithConstructibleTopology X × X // p.2 ⤳ p.1.ofTopology}

namespace WLocalization

/-- The component label of a specialization pair, in the constructible topology. -/
def componentLabel (z : WLocalization X) : WithConstructibleTopology X := z.val.1

/-- The counit sends a specialization pair to its generalizing endpoint. -/
def toBase (z : WLocalization X) : X := z.val.2

@[simp]
theorem componentLabel_mk (p : WithConstructibleTopology X × X) (h : p.2 ⤳ p.1.ofTopology) :
    componentLabel (⟨p, h⟩ : WLocalization X) = p.1 := (rfl)

@[simp]
theorem toBase_mk (p : WithConstructibleTopology X × X) (h : p.2 ⤳ p.1.ofTopology) :
    toBase (⟨p, h⟩ : WLocalization X) = p.2 := (rfl)

/-- A point of the w-localization is determined by its component label and its image in the base. -/
@[ext]
theorem ext {a b : WLocalization X} (h₁ : a.componentLabel = b.componentLabel)
    (h₂ : a.toBase = b.toBase) : a = b :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The image in the base generalizes the component label. -/
theorem specializes_componentLabel (z : WLocalization X) :
    z.toBase ⤳ z.componentLabel.ofTopology := z.property

/-- The diagonal specialization pair over a constructible point. -/
def diagonal (x : WithConstructibleTopology X) : WLocalization X :=
  ⟨(x, x.ofTopology), specializes_rfl⟩

@[simp]
theorem componentLabel_diagonal (x : WithConstructibleTopology X) :
    (diagonal x).componentLabel = x := (rfl)

@[simp]
theorem toBase_diagonal (x : WithConstructibleTopology X) :
    (diagonal x).toBase = x.ofTopology := (rfl)

/-- The diagonal map is continuous for the constructible topology on the base. -/
theorem continuous_diagonal [PrespectralSpace X] :
    Continuous (diagonal : WithConstructibleTopology X → WLocalization X) :=
  (continuous_id.prodMk (continuous_ofTopology_withConstructibleTopology X)).subtype_mk _

/-- The component label is continuous. -/
theorem continuous_componentLabel : Continuous (componentLabel : WLocalization X → _) :=
  continuous_fst.comp continuous_subtypeVal

/-- The counit is continuous. -/
theorem continuous_toBase : Continuous (toBase : WLocalization X → X) :=
  continuous_snd.comp continuous_subtypeVal

/-- Every point of the base has a diagonal lift. -/
theorem surjective_toBase : Function.Surjective (toBase : WLocalization X → X) :=
  fun x ↦ ⟨diagonal (WithTopology.toTopology _ x), rfl⟩

/-- The counit is injective exactly when the original space is T₁. In particular any strict
specialization in the base prevents the counit from being an isomorphism. -/
theorem injective_toBase_iff : Function.Injective (toBase : WLocalization X → X) ↔ T1Space X := by
  refine ⟨fun h ↦ t1Space_iff_specializes_imp_eq.mpr fun x y hxy ↦ ?_, fun h a b hab ↦ ?_⟩
  · let z : WLocalization X := ⟨(WithTopology.toTopology _ y, x), hxy⟩
    have he : z = diagonal (WithTopology.toTopology _ x) := h rfl
    exact congrArg (fun w : WLocalization X ↦ w.componentLabel.ofTopology) he.symm
  · apply ext ?_ hab
    exact (WithTopology.ofTopology_injective _)
      ((a.specializes_componentLabel.eq.symm.trans hab).trans b.specializes_componentLabel.eq)

/-- The component label is surjective. -/
theorem surjective_componentLabel : Function.Surjective (componentLabel : WLocalization X → _) :=
  fun x ↦ ⟨diagonal x, componentLabel_diagonal x⟩

/-- The specialization-pair locus is pro-constructible in the product of the constructible
and original topologies. -/
theorem isProConstructible [SpectralSpace X] :
    IsProConstructible {p : WithConstructibleTopology X × X | p.2 ⤳ p.1.ofTopology} := by
  let : SpectralSpace (WithConstructibleTopology X) := spectralSpace_of_zeroDimensionalSpace _
  have hsnd : IsSpectralMap (Prod.snd : WithConstructibleTopology X × X → X) :=
    isProperMap_snd_of_compactSpace.isSpectralMap
  have hfst := continuous_fst.comp
    (continuous_ofTopology_withConstructibleTopology (WithConstructibleTopology X × X))
  apply isProConstructible_iff_isClosed.mpr
  exact WithConstructibleTopology.isClosed_iff.mp
    ((isClosed_setOfPred_specializes_withConstructibleTopology X).preimage
      (hsnd.continuous_withConstructibleTopology.prodMk hfst))

/-- The w-localization of a spectral space is spectral. -/
instance [SpectralSpace X] : SpectralSpace (WLocalization X) := by
  let : SpectralSpace (WithConstructibleTopology X) := spectralSpace_of_zeroDimensionalSpace _
  exact (isProConstructible (X := X)).spectralSpace

/-- The counit is a spectral map. -/
theorem isSpectralMap_toBase [SpectralSpace X] :
    IsSpectralMap (toBase : WLocalization X → X) := by
  let : SpectralSpace (WithConstructibleTopology X) := spectralSpace_of_zeroDimensionalSpace _
  exact (isProConstructible (X := X)).isSpectralMap_snd

/-- On a Hausdorff spectral space the counit is a homeomorphism. -/
theorem isHomeomorph_toBase [SpectralSpace X] [T2Space X] :
    IsHomeomorph (toBase : WLocalization X → X) :=
  isHomeomorph_iff_continuous_bijective.mpr
    ⟨continuous_toBase, injective_toBase_iff.mpr inferInstance, surjective_toBase⟩

/-- The component label is a spectral map. -/
theorem isSpectralMap_componentLabel [SpectralSpace X] :
    IsSpectralMap (componentLabel : WLocalization X → _) := by
  let : SpectralSpace (WithConstructibleTopology X) := spectralSpace_of_zeroDimensionalSpace _
  exact (isProConstructible (X := X)).isSpectralMap_fst

/-- Specialization keeps the label fixed and acts by specialization in the base. -/
theorem specializes_iff [PrespectralSpace X] [T0Space X] {a b : WLocalization X} :
    a ⤳ b ↔ a.componentLabel = b.componentLabel ∧ a.toBase ⤳ b.toBase := by
  rw [subtype_specializes_iff, specializes_prod, specializes_iff_eq]
  rfl

/-- Every specialization pair has a specialization to the diagonal pair in its component. -/
theorem specializes_diagonal [PrespectralSpace X] [T0Space X] (z : WLocalization X) :
    z ⤳ diagonal z.componentLabel :=
  specializes_iff.mpr ⟨(componentLabel_diagonal _).symm, z.specializes_componentLabel⟩

/-- Closed points are precisely the diagonal pairs. -/
theorem mem_closedPoints_iff [PrespectralSpace X] [T0Space X] (z : WLocalization X) :
    z ∈ closedPoints (WLocalization X) ↔ z.toBase = z.componentLabel.ofTopology := by
  constructor
  · intro hz
    have h := (z.specializes_diagonal).mem_closed hz (mem_singleton z)
    exact congrArg toBase (mem_singleton_iff.mp h).symm
  · intro hz
    rw [closedPoints, mem_ofPred_eq, ← closure_subset_iff_isClosed]
    intro w hw
    obtain ⟨h₁, h₂⟩ := specializes_iff.mp (specializes_iff_mem_closure.mpr hw)
    apply mem_singleton_iff.mpr
    apply ext h₁.symm
    rw [hz, h₁] at h₂ ⊢
    exact (w.specializes_componentLabel.antisymm h₂).eq

/-- The diagonal is closed in the w-localization. -/
theorem isClosed_closedPoints [PrespectralSpace X] [T0Space X] :
    IsClosed (closedPoints (WLocalization X)) := by
  have heq : closedPoints (WLocalization X) =
      ⋂ U ∈ {U : Set X | IsOpen U ∧ IsCompact U},
        componentLabel ⁻¹' (WithTopology.ofTopology ⁻¹' U) ∪ toBase ⁻¹' Uᶜ := by
    ext z
    simp only [mem_closedPoints_iff, mem_iInter, mem_union, mem_preimage, mem_compl_iff]
    constructor
    · intro h U _
      by_cases hz : z.toBase ∈ U
      · exact Or.inl (h ▸ hz)
      · exact Or.inr hz
    · intro h
      suffices hrev : z.componentLabel.ofTopology ⤳ z.toBase from
        (z.specializes_componentLabel.antisymm hrev).eq
      by_contra hn
      obtain ⟨U, hUo, hUc, hy, hx⟩ :=
        PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact.mp hn
      exact (h U ⟨hUo, hUc⟩).elim hx (· hy)
  rw [heq]
  exact isClosed_biInter fun U hU ↦
    ((hU.2.isClopen_preimage_ofTopology_of_isOpen hU.1).isClosed.preimage
      continuous_componentLabel).union (hU.1.isClosed_compl.preimage continuous_toBase)

/-- Two points belong to the same connected component precisely when their labels agree. -/
theorem connectedComponents_mk_eq_iff [PrespectralSpace X] [T0Space X] {a b : WLocalization X} :
    ConnectedComponents.mk a = ConnectedComponents.mk b ↔
      a.componentLabel = b.componentLabel := by
  constructor
  · intro h
    exact continuous_componentLabel.image_eq_of_connectedComponent_eq a b
      (ConnectedComponents.coe_eq_coe.mp h)
  · intro h
    have hd (z : WLocalization X) : ConnectedComponents.mk (diagonal z.componentLabel) =
        ConnectedComponents.mk z :=
      ConnectedComponents.coe_eq_coe'.mpr
        (z.specializes_diagonal.mem_closed isClosed_connectedComponent mem_connectedComponent)
    rw [← hd a, ← hd b, h]

/-- The w-localization is w-local: each component has its diagonal point as its unique closed
point, and the closed-point locus is closed. -/
theorem isWLocalSpace [SpectralSpace X] : IsWLocalSpace (WLocalization X) := by
  rw [isWLocalSpace_def]
  refine ⟨inferInstance, (openCoversSplit_iff _).mpr fun z ↦ ?_, isClosed_closedPoints⟩
  refine ⟨diagonal z.componentLabel, ⟨?_, ?_⟩, ?_⟩
  · exact ConnectedComponents.coe_eq_coe'.mp (connectedComponents_mk_eq_iff.mpr (by simp))
  · exact (mem_closedPoints_iff _).mpr (by simp)
  · rintro w ⟨hw, hwcl⟩
    have he := connectedComponents_mk_eq_iff.mp (ConnectedComponents.coe_eq_coe'.mpr hw)
    exact ext (he.trans (componentLabel_diagonal _).symm)
      (by rw [toBase_diagonal, ← he]; exact (mem_closedPoints_iff _).mp hwcl)

/-- The connected component quotient is canonically the constructible topology of the base. -/
noncomputable def pi0 [SpectralSpace X] : ConnectedComponents (WLocalization X) ≃ₜ
    WithConstructibleTopology X := by
  let f := (continuous_componentLabel (X := X)).connectedComponentsLift
  have hf : Continuous f := continuous_componentLabel.connectedComponentsLift_continuous
  refine (isHomeomorph_iff_continuous_bijective.mpr ⟨hf, ?_, ?_⟩).homeomorph f
  · intro a b hab
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    exact connectedComponents_mk_eq_iff.mpr (by simpa [f] using hab)
  · intro x
    exact ⟨ConnectedComponents.mk (diagonal x), by simp [f]⟩

/-- The component comparison sends the component of a point to its label. -/
@[simp]
theorem pi0_mk [SpectralSpace X] (z : WLocalization X) :
    pi0 (ConnectedComponents.mk z) = z.componentLabel := by
  simp [pi0]

/-- The fibre of the component label over `x` is homeomorphic to the space of generalizations
of `x`, with its subspace topology from the original space. -/
def componentFibre (x : WithConstructibleTopology X) :
    (componentLabel ⁻¹' {x} : Set (WLocalization X)) ≃ₜ {y : X // y ⤳ x.ofTopology} := by
  let f : (componentLabel ⁻¹' {x} : Set (WLocalization X)) → {y : X // y ⤳ x.ofTopology} :=
    fun z ↦ ⟨z.val.toBase, by
      have h : z.val.componentLabel = x := z.property
      simpa only [h] using z.val.specializes_componentLabel⟩
  let g : {y : X // y ⤳ x.ofTopology} → (componentLabel ⁻¹' {x} : Set (WLocalization X)) :=
    fun y ↦ ⟨⟨(x, y.val), y.property⟩, rfl⟩
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro z
    exact Subtype.ext (ext (mem_singleton_iff.mp z.property).symm rfl)
  · intro y
    rfl
  · exact (continuous_toBase.comp continuous_subtypeVal).subtype_mk _
  · exact ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- The fibre homeomorphism recovers the generalizing endpoint. -/
@[simp]
theorem componentFibre_apply (x : WithConstructibleTopology X)
    (z : (componentLabel ⁻¹' {x} : Set (WLocalization X))) :
    (componentFibre x z).val = z.val.toBase := (rfl)

/-- The inverse fibre homeomorphism gives a pair with the prescribed generalizing endpoint. -/
@[simp]
theorem componentFibre_symm_toBase (x : WithConstructibleTopology X)
    (y : {y : X // y ⤳ x.ofTopology}) :
    ((componentFibre x).symm y).val.toBase = y.val := (rfl)

/-- A map into the w-localization of a spectral space is spectral exactly when its two
projections are spectral. -/
theorem isSpectralMap_iff [SpectralSpace X] [QuasiSeparatedSpace Y] {f : Y → WLocalization X} :
    IsSpectralMap f ↔ IsSpectralMap (componentLabel ∘ f) ∧ IsSpectralMap (toBase ∘ f) := by
  refine ⟨fun hf ↦ ⟨isSpectralMap_componentLabel.comp hf, isSpectralMap_toBase.comp hf⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  let : SpectralSpace (WithConstructibleTopology X) := spectralSpace_of_zeroDimensionalSpace _
  have hb := (IsInducing.subtypeVal (t := {p : WithConstructibleTopology X × X |
      p.2 ⤳ p.1.ofTopology})).isTopologicalBasis
    ((PrespectralSpace.isTopologicalBasis (X := WithConstructibleTopology X)).prod
      (PrespectralSpace.isTopologicalBasis (X := X)))
  refine isSpectralMap_of_isTopologicalBasis hb ?_ ?_
  · exact (IsInducing.subtypeVal (t := {p : WithConstructibleTopology X × X |
        p.2 ⤳ p.1.ofTopology})).continuous_iff.mpr (h₁.continuous.prodMk h₂.continuous)
  · rintro _ ⟨_, ⟨U, ⟨hUo, hUc⟩, V, ⟨hVo, hVc⟩, rfl⟩, rfl⟩
    exact (h₁.isCompact_preimage_of_isOpen hUo hUc).inter_of_isOpen
      (h₂.isCompact_preimage_of_isOpen hVo hVc) (hUo.preimage h₁.continuous)
      (hVo.preimage h₂.continuous)

/-- A spectral map induces a map on w-localizations by applying it to both endpoints. -/
def map {f : X → Y} (hf : IsSpectralMap f) (z : WLocalization X) : WLocalization Y :=
  ⟨(WithTopology.toTopology _ (f z.componentLabel.ofTopology), f z.toBase),
    z.specializes_componentLabel.map hf.continuous⟩

/-- The induced map acts on the label by the map of constructible spaces. -/
@[simp]
theorem componentLabel_map {f : X → Y} (hf : IsSpectralMap f) (z : WLocalization X) :
    (map hf z).componentLabel = WithTopology.toTopology _ (f z.componentLabel.ofTopology) := (rfl)

/-- The induced map commutes with the counit. -/
@[simp]
theorem toBase_map {f : X → Y} (hf : IsSpectralMap f) (z : WLocalization X) :
    (map hf z).toBase = f z.toBase := (rfl)

@[simp]
theorem map_id (z : WLocalization X) : map isSpectralMap_id z = z := by
  ext <;> simp

@[simp]
theorem map_comp {Z : Type*} [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hf : IsSpectralMap f) (hg : IsSpectralMap g) (z : WLocalization X) :
    map (hg.comp hf) z = map hg (map hf z) := by
  ext <;> simp

/-- The induced map of w-localizations is spectral. -/
theorem isSpectralMap_map [SpectralSpace X] [SpectralSpace Y] {f : X → Y} (hf : IsSpectralMap f) :
    IsSpectralMap (map hf) := by
  refine isSpectralMap_iff.mpr ⟨?_, ?_⟩
  · have hcont := hf.continuous_withConstructibleTopology
    have hspec := hcont.isProperMap.isSpectralMap
    convert hspec.comp (isSpectralMap_componentLabel (X := X)) using 1
    funext z
    simp
  · convert hf.comp (isSpectralMap_toBase (X := X)) using 1
    funext z
    simp

end WLocalization

/-- A w-local map is a spectral map that sends closed points to closed points. -/
def IsWLocalMap (f : X → Y) : Prop :=
  IsSpectralMap f ∧ MapsTo f (closedPoints X) (closedPoints Y)

/-- A map is w-local exactly when it is spectral and preserves closed points. -/
theorem isWLocalMap_iff {f : X → Y} :
    IsWLocalMap f ↔ IsSpectralMap f ∧ MapsTo f (closedPoints X) (closedPoints Y) := Iff.rfl

/-- A w-local map is spectral. -/
theorem IsWLocalMap.isSpectralMap {f : X → Y} (hf : IsWLocalMap f) : IsSpectralMap f :=
  (isWLocalMap_iff.mp hf).1

/-- A w-local map preserves closed points. -/
theorem IsWLocalMap.mapsTo_closedPoints {f : X → Y} (hf : IsWLocalMap f) :
    MapsTo f (closedPoints X) (closedPoints Y) := (isWLocalMap_iff.mp hf).2

@[simp]
theorem isWLocalMap_id : IsWLocalMap (@id X) :=
  isWLocalMap_iff.mpr ⟨isSpectralMap_id, mapsTo_id _⟩

/-- W-local maps are closed under composition. -/
theorem IsWLocalMap.comp {Z : Type*} [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hg : IsWLocalMap g) (hf : IsWLocalMap f) : IsWLocalMap (g ∘ f) :=
  isWLocalMap_iff.mpr ⟨hg.isSpectralMap.comp hf.isSpectralMap,
    hg.mapsTo_closedPoints.comp hf.mapsTo_closedPoints⟩

namespace IsWLocalSpace

/-- The canonical closed point of the connected component of a point in a w-local space. -/
noncomputable def componentClosedPoint (hX : IsWLocalSpace X) (x : X) : closedPoints X :=
  hX.closedPointsHomeomorphConnectedComponents.symm (ConnectedComponents.mk x)

/-- The component's canonical closed point belongs to the component. -/
theorem componentClosedPoint_mem (hX : IsWLocalSpace X) (x : X) :
    (hX.componentClosedPoint x : X) ∈ connectedComponent x :=
  hX.closedPointsHomeomorphConnectedComponents_symm_mk_mem x

/-- Each point specializes to the unique closed point of its component. -/
theorem specializes_componentClosedPoint (hX : IsWLocalSpace X) (x : X) :
    x ⤳ (hX.componentClosedPoint x : X) := by
  have := hX.spectralSpace
  obtain ⟨y, hy, hycl⟩ := isClosed_closure.exists_closed_singleton
    (show (closure ({x} : Set X)).Nonempty from ⟨x, subset_closure rfl⟩)
  have hxy := specializes_iff_mem_closure.mpr hy
  have hmem := hxy.mem_closed isClosed_connectedComponent mem_connectedComponent
  have he : y = (hX.componentClosedPoint x : X) :=
    hX.openCoversSplit.eq_of_mem_connectedComponent
      ((connectedComponent_eq (hX.componentClosedPoint_mem x)) ▸ hmem) hycl
      (hX.componentClosedPoint x).property
  exact he ▸ hxy

/-- The canonical closed point of an already closed point is itself. -/
@[simp]
theorem componentClosedPoint_of_mem (hX : IsWLocalSpace X) (x : closedPoints X) :
    hX.componentClosedPoint x = x :=
  hX.closedPointsHomeomorphConnectedComponents_symm_mk x

/-- The map to canonical closed points of components is spectral. -/
theorem isSpectralMap_componentClosedPoint (hX : IsWLocalSpace X) :
    IsSpectralMap hX.componentClosedPoint := by
  have := hX.spectralSpace
  exact hX.closedPointsHomeomorphConnectedComponents.symm.isProperMap.isSpectralMap.comp
    ConnectedComponents.isSpectralMap_coe

end IsWLocalSpace

namespace WLocalization

/-- The functorial map on w-localizations preserves closed points. -/
theorem isWLocalMap_map [SpectralSpace X] [SpectralSpace Y] {f : X → Y} (hf : IsSpectralMap f) :
    IsWLocalMap (map hf) := by
  refine isWLocalMap_iff.mpr ⟨isSpectralMap_map hf, fun z hz ↦ ?_⟩
  rw [mem_closedPoints_iff] at hz ⊢
  simp [hz]

/-- The canonical lift of a spectral map from a w-local space labels each point by the image of
its component's unique closed point. -/
noncomputable def lift (hX : IsWLocalSpace X) {f : X → Y} (hf : IsSpectralMap f) (x : X) :
    WLocalization Y :=
  ⟨(WithTopology.toTopology _ (f (hX.componentClosedPoint x)), f x),
    (hX.specializes_componentClosedPoint x).map hf.continuous⟩

@[simp]
theorem componentLabel_lift (hX : IsWLocalSpace X) {f : X → Y} (hf : IsSpectralMap f) (x : X) :
    (lift hX hf x).componentLabel = WithTopology.toTopology _ (f (hX.componentClosedPoint x)) :=
  (rfl)

@[simp]
theorem toBase_lift (hX : IsWLocalSpace X) {f : X → Y} (hf : IsSpectralMap f) (x : X) :
    (lift hX hf x).toBase = f x := (rfl)

/-- The canonical lift is w-local. -/
theorem isWLocalMap_lift [SpectralSpace Y] (hX : IsWLocalSpace X) {f : X → Y}
    (hf : IsSpectralMap f) : IsWLocalMap (lift hX hf) := by
  have := hX.spectralSpace
  have hC := hX.isClosed_closedPoints.spectralSpace
  have hT : T2Space (closedPoints X) :=
    hX.closedPointsHomeomorphConnectedComponents.isEmbedding.t2Space
  have hg : IsSpectralMap (f ∘ (Subtype.val : closedPoints X → X)) :=
    hf.comp hX.isClosed_closedPoints.isProConstructible.isSpectralMap_subtypeVal
  have hhome : IsHomeomorph (WithTopology.ofTopology :
      WithConstructibleTopology (closedPoints X) → closedPoints X) := by
    rw [isHomeomorph_iff_continuous_bijective]
    exact ⟨continuous_ofTopology_withConstructibleTopology _,
      WithTopology.ofTopology_injective _, WithTopology.ofTopology_surjective _⟩
  have hcont : Continuous (WithTopology.toTopology (constructibleTopology Y) ∘ f ∘
      (Subtype.val : closedPoints X → X)) := by
    have h := hg.continuous_withConstructibleTopology.comp (hhome.homeomorph _).symm.continuous
    convert h using 1
    funext x
    have hx := (hhome.homeomorph (WithTopology.ofTopology :
      WithConstructibleTopology (closedPoints X) → closedPoints X)).apply_symm_apply x
    simp only [Function.comp_apply] at hx ⊢
    have he : ((hhome.homeomorph _).symm x).ofTopology = x := hx
    rw [he]
  refine isWLocalMap_iff.mpr ⟨isSpectralMap_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · convert hcont.isProperMap.isSpectralMap.comp hX.isSpectralMap_componentClosedPoint using 1
    funext x
    simp
  · convert hf using 1
    funext x
    simp
  · intro x hx
    rw [mem_closedPoints_iff]
    have he := hX.componentClosedPoint_of_mem (⟨x, hx⟩ : closedPoints X)
    simp [he]

/-- The canonical lift is the unique w-local map whose composite with the counit equals the
original spectral map. -/
theorem universal [SpectralSpace Y] (hX : IsWLocalSpace X) {f : X → Y} (hf : IsSpectralMap f) :
    ∃! g : X → WLocalization Y, IsWLocalMap g ∧ toBase ∘ g = f := by
  refine ⟨lift hX hf, ⟨isWLocalMap_lift hX hf, funext (toBase_lift hX hf)⟩, ?_⟩
  intro g ⟨hg, hgf⟩
  funext x
  have hspec := (hX.specializes_componentClosedPoint x).map hg.isSpectralMap.continuous
  have hl := (specializes_iff.mp hspec).1
  have hc := (mem_closedPoints_iff _).mp
    (hg.mapsTo_closedPoints (hX.componentClosedPoint x).property)
  apply ext
  · rw [hl, componentLabel_lift, ← congrFun hgf (hX.componentClosedPoint x)]
    simpa only [WithTopology.toTopology_ofTopology, Function.comp_apply] using
      congrArg (WithTopology.toTopology (constructibleTopology Y)) hc.symm
  · exact (congrFun hgf x).trans (toBase_lift hX hf x).symm

/-- For an open embedding, the image of the induced map of w-localizations consists of the
components whose labels belong to the image of the base map. -/
theorem range_map_of_isOpenEmbedding {f : X → Y} (hf : IsSpectralMap f)
    (he : IsOpenEmbedding f) : range (map hf) =
    componentLabel ⁻¹' (WithTopology.ofTopology ⁻¹' range f) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.componentLabel.ofTopology, by simp⟩
  · intro hz
    obtain ⟨x, hx⟩ := hz
    have hy : z.toBase ∈ range f := z.specializes_componentLabel.mem_open he.isOpen_range
      ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hy
    have hxy : y ⤳ x := he.isInducing.specializes_iff.mp (by
      rw [hx, hy]
      exact z.specializes_componentLabel)
    refine ⟨⟨(WithTopology.toTopology _ x, y), hxy⟩, ext ?_ ?_⟩
    · apply WithTopology.ofTopology_injective (constructibleTopology Y)
      rw [componentLabel_map, WithTopology.ofTopology_toTopology]
      simpa only [componentLabel_mk, WithTopology.ofTopology_toTopology] using hx
    · rw [toBase_map, toBase_mk]
      exact hy

/-- The w-localization of an open spectral embedding between spectral spaces is an open embedding.
In particular its image is a quasicompact open union of components. -/
theorem map_openEmbedding [SpectralSpace X] [SpectralSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) (he : IsOpenEmbedding f) : IsOpenEmbedding (map hf) := by
  let fp := WithTopology.toTopology (constructibleTopology Y) ∘ f ∘
    (WithTopology.ofTopology : WithConstructibleTopology X → X)
  have hfp : IsEmbedding fp := (hf.continuous_withConstructibleTopology.isClosedEmbedding
    ((WithTopology.toTopology_injective _).comp
      (he.injective.comp (WithTopology.ofTopology_injective _)))).isEmbedding
  have hprod := (hfp.prodMap he.isEmbedding).comp
    (IsEmbedding.subtypeVal (p := fun p : WithConstructibleTopology X × X ↦ p.2 ⤳ p.1.ofTopology))
  have hcomp : IsEmbedding (Subtype.val ∘ map hf) := hprod
  refine ⟨(IsEmbedding.subtypeVal.of_comp_iff.mp hcomp), ?_⟩
  rw [range_map_of_isOpenEmbedding hf he]
  exact ((isCompact_range he.continuous).isClopen_preimage_ofTopology_of_isOpen
    he.isOpen_range).isOpen.preimage continuous_componentLabel

end WLocalization
end TauCeti
