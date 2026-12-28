/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Boundary

/-!
# The physical boundary piece of a deformation space

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) of virtual
dimension `d` on `X`, with boundary `∂X`, thickenings `X_I` and their boundaries `∂X_I`. For finite
sets of indices `I ⊆ J ⊆ B`, its deformation space `D_(I,J,B)`
(`TauCeti.ImplicitAtlas.Core.deformationSpace`) consists of triples `(e, t, x)` with `x ∈ X_J`.
Its **physical boundary piece** (Pardon, Definition 4.2.1) is the set

`∂ₓD_(I,J,B) = {(e, t, x) ∈ D_(I,J,B) | x ∈ ∂X_J}`

(`TauCeti.ImplicitAtlasWithBoundary.deformationBoundary`). It is the part of the boundary of
`D_(I,J,B)` coming from the boundary of `X`, as opposed to the faces `t_α = 0`, and the absolute
partial virtual complexes of an atlas with boundary are cones over the chains on it.

This file proves the properties of `∂ₓD` that these complexes use.

* **It is closed and invariant.** `∂ₓD` is closed in `D_(I,J,B)`
  (`TauCeti.ImplicitAtlasWithBoundary.isClosed_deformationBoundary`) and invariant under `Γ_B`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationAction_mem_deformationBoundary_iff`).
* **It is cut out by the comparison maps.** A comparison map
  `D_(I,J,B) × E_(B' \ B) → D_(I',J',B')` (`TauCeti.ImplicitAtlas.Core.deformationMap`) sends a
  point into `∂ₓD_(I',J',B')` exactly when the point lies in `∂ₓD_(I,J,B)`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationMap_mem_deformationBoundary_iff`), because the
  footprint maps satisfy `ψ_J'J⁻¹(∂X_J') = Z_J'J ∩ ∂X_J`. So the comparison map
  `D_(I,J,B) → D_(I',J',B)` restricts to a continuous equivariant map `∂ₓD_(I,J,B) → ∂ₓD_(I',J',B)`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryMap`), along which the absolute partial
  complexes have their interval arrows.
* **It is the deformation space of the boundary atlas.** The restriction of `𝒜` to its boundary
  (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`) is an implicit atlas of virtual dimension
  `d - 1` on `∂X`, with thickenings `∂X_I`. Its deformation space `D^∂_(I,J,B)` consists of
  triples `(e, t, x)` with `x ∈ ∂X_J`, and the conditions defining it are those of `D_(I,J,B)`
  (`TauCeti.ImplicitAtlasWithBoundary.mem_deformationSpace_boundaryAtlas_iff`). So the inclusion
  `∂X_J ⊆ X_J` induces a map `D^∂_(I,J,B) → D_(I,J,B)`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryInclusion`), which is a closed embedding
  (`TauCeti.ImplicitAtlasWithBoundary.isClosedEmbedding_deformationBoundaryInclusion`) with image
  `∂ₓD_(I,J,B)` (`TauCeti.ImplicitAtlasWithBoundary.range_deformationBoundaryInclusion`). It is
  equivariant (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryInclusion_deformationAction`),
  commutes with the comparison maps
  (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryInclusion_deformationMap`), and the
  preimage of the support `Z_K` of `K ⊆ X` is the support of `K ∩ ∂X` for the boundary atlas
  (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryInclusion_mem_deformationSupport_iff`).
  Hence the chains on `(∂ₓD, ∂ₓD ∖ Z_K)` are the chains of the deformation pairs of the boundary
  atlas, whose partial complexes have virtual dimension `d - 1`.

## Checks

* Regular charts of dimension `0` have empty boundary, so `∂ₓD_(I,J,B)` is empty when
  `d + m_J ≤ 0` (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundary_eq_empty`).
* For an implicit atlas without boundary, viewed as an atlas with empty boundary, `∂ₓD` is empty
  (`TauCeti.ImplicitAtlas.deformationBoundary_toImplicitAtlasWithBoundary`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.2.3 (the restriction
  to the boundary), Definition 4.2.1 (deformation spaces) and Definition 4.2.5 (the partial
  complexes of an atlas with boundary).
-/

public section

open Set Topology

namespace TauCeti

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ}

namespace ImplicitAtlasWithBoundary

variable {bd : Set X} (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-! ### The physical boundary piece

The physical boundary piece `∂ₓD_(I,J,B)` itself, its membership criterion and its closedness are
`TauCeti.ImplicitAtlasWithBoundary.deformationBoundary`,
`TauCeti.ImplicitAtlasWithBoundary.mem_deformationBoundary` and
`TauCeti.ImplicitAtlasWithBoundary.isClosed_deformationBoundary`, in
`TauCeti.Topology.ImplicitAtlas.DeformationSpace.Boundary`. -/

variable {𝒜}

/-- The physical boundary piece `∂ₓD_(I,J,B)` is invariant under `Γ_B`. -/
theorem deformationAction_mem_deformationBoundary_iff {I J B : Finset A} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (p : 𝒜.deformationSpace I hJB) :
    𝒜.deformationAction I hJB g p ∈ 𝒜.deformationBoundary I hJB ↔
      p ∈ 𝒜.deformationBoundary I hJB := by
  simp only [mem_deformationBoundary, val_deformationAction_apply, act_mem_boundary_iff]

/-- **The comparison maps cut out the physical boundary pieces.** The comparison map
`D_(I,J,B) × E_(B' \ B) → D_(I',J',B')` sends `(p, e')` into `∂ₓD_(I',J',B')` exactly when
`p ∈ ∂ₓD_(I,J,B)`, since `ψ_J'J⁻¹(∂X_J') = Z_J'J ∩ ∂X_J`. -/
theorem deformationMap_mem_deformationBoundary_iff {I I' J J' B B' : Finset A} {hII' : I ⊆ I'}
    {hIJ' : I ⊆ J'} {hJ'J : J' ⊆ J} {hJB : J ⊆ B} {hBB' : B ⊆ B'}
    (p : 𝒜.deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    𝒜.deformationMap hII' hIJ' hJ'J hJB hBB' p e' ∈
        𝒜.deformationBoundary I' (hJ'J.trans (hJB.trans hBB')) ↔
      p ∈ 𝒜.deformationBoundary I hJB := by
  rw [mem_deformationBoundary, mem_deformationBoundary, val_deformationMap_snd_snd]
  exact 𝒜.footprintMap_mem_boundary_iff hJ'J _

variable (𝒜) in
/-- **The comparison map of physical boundary pieces.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, the comparison
map `D_(I,J,B) → D_(I',J',B)`, `(e, t, x) ↦ (e, t, ψ_J'J(x))`, with no new obstruction coordinates,
restricted to a continuous map `∂ₓD_(I,J,B) → ∂ₓD_(I',J',B)`
(`deformationMap_mem_deformationBoundary_iff`). -/
def deformationBoundaryMap {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    C(𝒜.deformationBoundary I hJB, 𝒜.deformationBoundary I' (hJ'J.trans hJB)) where
  toFun p := ⟨𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p.val 0,
    (deformationMap_mem_deformationBoundary_iff p.val 0).2 p.property⟩
  continuous_toFun := (continuous_deformationMap.comp
    (continuous_subtypeVal.prodMk continuous_const)).subtype_mk _

/-- The comparison map of physical boundary pieces is the comparison map of deformation spaces. -/
@[simp]
theorem coe_deformationBoundaryMap_apply {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (p : 𝒜.deformationBoundary I hJB) :
    (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB p : 𝒜.deformationSpace I' (hJ'J.trans hJB)) =
      𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p.val 0 :=
  (rfl)

/-- The comparison map of physical boundary pieces is equivariant under `Γ_B`
(`deformationMap_deformationAction`). -/
theorem deformationBoundaryMap_smul {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (g : (α : B) → Γ α) (p : 𝒜.deformationBoundary I hJB) :
    𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB (g • p) =
      g • 𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB p := by
  have h := 𝒜.deformationMap_deformationAction (hII' := hII') (hIJ' := hII'.trans hI'J')
    (hJ'J := hJ'J) (hBB' := subset_rfl) g p.val 0
  simp only [Pi.zero_apply, map_zero] at h
  exact Subtype.ext h

/-- The comparison map of the physical boundary piece of an interval with itself is the identity
(`deformationMap_self`). -/
@[simp]
theorem deformationBoundaryMap_self {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationBoundaryMap subset_rfl hIJ subset_rfl hJB = ContinuousMap.id _ :=
  ContinuousMap.ext fun p ↦ Subtype.ext (deformationMap_self hIJ p.val 0)

/-- Comparison maps of physical boundary pieces compose (`deformationMap_deformationMap`). -/
@[simp]
theorem deformationBoundaryMap_comp_deformationBoundaryMap {I I' I'' J J' J'' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') (hJB : J ⊆ B) :
    (𝒜.deformationBoundaryMap hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB)).comp
        (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB) =
      𝒜.deformationBoundaryMap (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB :=
  ContinuousMap.ext fun p ↦
    Subtype.ext (𝒜.deformationMap_deformationMap _ _ _ subset_rfl p.val 0 0 0 rfl rfl)

/-- **Regular charts of dimension `0` have empty boundary**: the physical boundary piece
`∂ₓD_(I,J,B)` is empty when the expected dimension `d + m_J` is at most `0`, since `D_(I,J,B)`
lies over the regular locus `X_J^reg`. -/
theorem deformationBoundary_eq_empty {I J B : Finset A} {hJB : J ⊆ B}
    (hJ : d + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) ≤ 0) :
    (𝒜.deformationBoundary I hJB : Set (𝒜.deformationSpace I hJB)) = ∅ :=
  eq_empty_of_forall_notMem fun p hp ↦ (eq_empty_iff_forall_notMem.1
    (𝒜.regLocus_inter_boundary_eq_empty hJ)) _
      ⟨mem_regLocus_of_mem_deformationSpace p.property,
        mem_deformationBoundary.1 (SetLike.mem_coe.1 hp)⟩

/-! ### The deformation spaces of the boundary atlas -/

/-- **The deformation spaces of the boundary atlas.** A triple `(e, t, x)` with `x ∈ ∂X_J` lies
in the deformation space `D^∂_(I,J,B)` of the boundary atlas exactly when `(e, t, x)` lies in the
deformation space `D_(I,J,B)` of `𝒜`: the Kuranishi maps, the regular loci and the footprint maps
of the boundary atlas are those of `𝒜`, restricted to the boundaries. -/
theorem mem_deformationSpace_boundaryAtlas_iff {I J B : Finset A} {hJB : J ⊆ B}
    {p : ((α : B) → E α) × (B → ℝ) × 𝒜.boundary J} :
    p ∈ 𝒜.boundaryAtlas.deformationSpace I hJB ↔
      (p.1, p.2.1, (p.2.2 : T J)) ∈ 𝒜.deformationSpace I hJB := by
  simp only [mem_deformationSpace, kuranishi_boundaryAtlas, mem_kuranishiZeroSet_boundaryAtlas,
    regLocus_boundaryAtlas, mem_preimage, coe_footprintMap_boundaryAtlas]

variable (𝒜) in
/-- **The inclusion of the deformation spaces of the boundary atlas**
`D^∂_(I,J,B) → D_(I,J,B)`, `(e, t, x) ↦ (e, t, x)`, induced by the inclusion `∂X_J ⊆ X_J`. It is
a closed embedding with image the physical boundary piece `∂ₓD_(I,J,B)`. -/
def deformationBoundaryInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (p : 𝒜.boundaryAtlas.deformationSpace I hJB) : 𝒜.deformationSpace I hJB :=
  ⟨(p.val.1, p.val.2.1, p.val.2.2), mem_deformationSpace_boundaryAtlas_iff.1 p.property⟩

@[simp]
theorem val_deformationBoundaryInclusion {I J B : Finset A} {hJB : J ⊆ B}
    (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    (𝒜.deformationBoundaryInclusion I hJB p).val = (p.val.1, p.val.2.1, (p.val.2.2 : T J)) :=
  (rfl)

variable (𝒜) in
theorem continuous_deformationBoundaryInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Continuous (𝒜.deformationBoundaryInclusion I hJB) :=
  (continuous_subtypeVal.fst.prodMk (continuous_subtypeVal.snd.fst.prodMk
    (continuous_subtypeVal.comp continuous_subtypeVal.snd.snd))).subtype_mk _

variable (𝒜) in
/-- The image of the inclusion `D^∂_(I,J,B) → D_(I,J,B)` is the physical boundary piece
`∂ₓD_(I,J,B)`. -/
theorem range_deformationBoundaryInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    range (𝒜.deformationBoundaryInclusion I hJB) =
      (𝒜.deformationBoundary I hJB : Set (𝒜.deformationSpace I hJB)) := by
  refine Subset.antisymm (range_subset_iff.2 fun p ↦
    SetLike.mem_coe.2 (mem_deformationBoundary.2 (p.val.2.2).property)) fun q hq ↦ ?_
  exact ⟨⟨(q.val.1, q.val.2.1, ⟨q.val.2.2, mem_deformationBoundary.1 (SetLike.mem_coe.1 hq)⟩),
    mem_deformationSpace_boundaryAtlas_iff.2
    q.property⟩, rfl⟩

variable (𝒜) in
/-- **The physical boundary piece is the deformation space of the boundary atlas**: the inclusion
`D^∂_(I,J,B) → D_(I,J,B)` is a closed embedding, with image `∂ₓD_(I,J,B)`
(`range_deformationBoundaryInclusion`). -/
theorem isClosedEmbedding_deformationBoundaryInclusion (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) : IsClosedEmbedding (𝒜.deformationBoundaryInclusion I hJB) := by
  refine ⟨?_, by
    rw [range_deformationBoundaryInclusion]
    exact 𝒜.isClosed_deformationBoundary I hJB⟩
  -- Read in the ambient products, the inclusion is `id × id × (∂X_J ↪ X_J)` on the subspaces.
  have hcomp : ((↑) : 𝒜.deformationSpace I hJB → ((α : B) → E α) × (B → ℝ) × T J) ∘
      𝒜.deformationBoundaryInclusion I hJB =
      Prod.map id (Prod.map id ((↑) : 𝒜.boundary J → T J)) ∘ (↑) :=
    (rfl)
  have hamb : IsEmbedding (Prod.map id (Prod.map id ((↑) : 𝒜.boundary J → T J)) ∘
      ((↑) : 𝒜.boundaryAtlas.deformationSpace I hJB →
        ((α : B) → E α) × (B → ℝ) × 𝒜.boundary J)) :=
    (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).comp
      IsEmbedding.subtypeVal
  rw [← hcomp] at hamb
  exact IsEmbedding.subtypeVal.of_comp_iff.1 hamb

variable (𝒜) in
/-- The deformation space of the boundary atlas, identified with the physical boundary piece
of the deformation space of the ambient atlas. -/
noncomputable def deformationBoundaryHomeomorph (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    𝒜.boundaryAtlas.deformationSpace I hJB ≃ₜ 𝒜.deformationBoundary I hJB :=
  (𝒜.isClosedEmbedding_deformationBoundaryInclusion I hJB).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (𝒜.range_deformationBoundaryInclusion I hJB))

@[simp]
theorem val_deformationBoundaryHomeomorph {I J B : Finset A} (hJB : J ⊆ B)
    (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    (𝒜.deformationBoundaryHomeomorph I hJB p).val = 𝒜.deformationBoundaryInclusion I hJB p :=
  (rfl)

@[simp]
theorem deformationBoundaryInclusion_deformationBoundaryHomeomorph_symm {I J B : Finset A}
    (hJB : J ⊆ B) (p : 𝒜.deformationBoundary I hJB) :
    𝒜.deformationBoundaryInclusion I hJB ((𝒜.deformationBoundaryHomeomorph I hJB).symm p) =
      p.val := by
  rw [← val_deformationBoundaryHomeomorph, Homeomorph.apply_symm_apply]

/-- The inclusion `D^∂_(I,J,B) → D_(I,J,B)` is equivariant for `Γ_B`, which acts on `∂X_J` by the
restriction of its action on `X_J`. -/
theorem deformationBoundaryInclusion_deformationAction {I J B : Finset A} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    𝒜.deformationBoundaryInclusion I hJB (𝒜.boundaryAtlas.deformationAction I hJB g p) =
      𝒜.deformationAction I hJB g (𝒜.deformationBoundaryInclusion I hJB p) :=
  Subtype.ext <| by
    simp only [val_deformationBoundaryInclusion, val_deformationAction_apply,
      coe_restrictAct_apply]

/-- **The supports of the boundary atlas.** The inclusion `D^∂_(I,J,B) → D_(I,J,B)` sends a point
into the support `Z_K` of `K ⊆ X` exactly when the point lies in the support of `K ∩ ∂X` for the
boundary atlas. -/
@[simp]
theorem deformationBoundaryInclusion_mem_deformationSupport_iff {I J B : Finset A}
    {hJB : J ⊆ B} {K : Set X} (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    𝒜.deformationBoundaryInclusion I hJB p ∈ 𝒜.deformationSupport I hJB K ↔
      p ∈ 𝒜.boundaryAtlas.deformationSupport I hJB (Subtype.val ⁻¹' K) := by
  simp only [mem_deformationSupport, val_deformationBoundaryInclusion, mem_preimage,
    coe_baseHomeomorph_boundaryAtlas, coe_footprintMap_boundaryAtlas,
    mem_kuranishiZeroSet_boundaryAtlas]

/-- **The inclusion commutes with the comparison maps**: the comparison maps of the boundary atlas
are those of `𝒜`, restricted to the physical boundary pieces. -/
theorem deformationBoundaryInclusion_deformationMap {I I' J J' B B' : Finset A} {hII' : I ⊆ I'}
    {hIJ' : I ⊆ J'} {hJ'J : J' ⊆ J} {hJB : J ⊆ B} {hBB' : B ⊆ B'}
    (p : 𝒜.boundaryAtlas.deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    𝒜.deformationBoundaryInclusion I' (hJ'J.trans (hJB.trans hBB'))
        (𝒜.boundaryAtlas.deformationMap hII' hIJ' hJ'J hJB hBB' p e') =
      𝒜.deformationMap hII' hIJ' hJ'J hJB hBB' (𝒜.deformationBoundaryInclusion I hJB p) e' := by
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_))
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · simp only [val_deformationBoundaryInclusion, val_deformationMap_snd_snd,
      coe_footprintMap_boundaryAtlas]

end ImplicitAtlasWithBoundary

/-- For an implicit atlas without boundary, viewed as an atlas with empty boundary, the physical
boundary pieces of the deformation spaces are empty. -/
@[simp]
theorem ImplicitAtlas.deformationBoundary_toImplicitAtlasWithBoundary
    (𝒜 : ImplicitAtlas Γ E ρ T act X d) (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.toImplicitAtlasWithBoundary.deformationBoundary I hJB :
      Set (𝒜.toImplicitAtlasWithBoundary.deformationSpace I hJB)) = ∅ :=
  eq_empty_of_forall_notMem fun _ hp ↦ by
    simp [ImplicitAtlasWithBoundary.mem_deformationBoundary] at hp

end TauCeti
