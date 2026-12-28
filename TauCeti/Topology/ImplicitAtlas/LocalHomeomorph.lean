/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocallyRepresented
public import TauCeti.CategoryTheory.Preadditive.NSMul
public import TauCeti.Topology.Homeomorph.Action
public import TauCeti.Topology.ImplicitAtlas.Basic

import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Footprint maps of an implicit atlas are local homeomorphisms over the regular locus

Let `𝒜` be an implicit atlas (`TauCeti.ImplicitAtlas.Core`), with thickenings `X_I`, Kuranishi
maps `s_α`, regular loci `X_I^reg` and footprint maps `ψ_IJ : Z_IJ → X_I` defined on the zero sets
`Z_IJ = {x ∈ X_J | s_α(x) = 0 for α ∈ J \ I}`. The footprint map identifies `Z_IJ / Γ_(J \ I)` with
its open image `U_IJ`, and over `X_I^reg` the finite group `Γ_(J \ I)` acts freely. A free action
of a finite group on a Hausdorff space is properly discontinuous, so the quotient map is a covering
map. This file proves the local half of that statement for the footprint maps, and its consequence
for local homology, on which the orientation lines of the charts of an implicit atlas are built.

* **Local injectivity.** A point `x ∈ Z_IJ` over `X_I^reg` has a neighbourhood on which `ψ_IJ` is
  injective (`TauCeti.ImplicitAtlas.Core.exists_mem_nhds_injOn_footprintMap`): it is separated from
  each of its finitely many translates `g x`, `g ∈ Γ_(J \ I)`, `g ≠ 1`, which are distinct from it
  by freeness, and two points of `Z_IJ` with the same image differ by such a `g`.
* **Local homeomorphism.** Since `ψ_IJ` is also an open map
  (`TauCeti.ImplicitAtlas.Core.isOpenMap_footprintMap`), it is a local homeomorphism on the open
  set `ψ_IJ⁻¹(X_I^reg)` (`TauCeti.ImplicitAtlas.Core.isLocalHomeomorphOn_footprintMap`), and its
  restriction to that set is a local homeomorphism
  (`TauCeti.ImplicitAtlas.Core.isLocalHomeomorph_restrict_footprintMap`).
* **Local homology.** Consequently, at `x ∈ Z_IJ` over `X_I^reg`, the footprint map identifies the
  local homology `Hₖ(Z_IJ, Z_IJ ∖ {x})` of the zero set with the local homology
  `Hₖ(X_I, X_I ∖ {ψ_IJ x})` of the thickening at the image point
  (`TauCeti.ImplicitAtlas.Core.localHomologyFootprintMapIso`), through excision into
  `ψ_IJ⁻¹(X_I^reg)` and `TauCeti.localHomologyIsoOfIsLocalHomeomorph`. It is the isomorphism of any
  open partial homeomorphism at `x` that agrees with `ψ_IJ` near `x`
  (`TauCeti.ImplicitAtlas.Core.localHomologyFootprintMapIso_eq_localHomologyIso`).
* **Local constancy.** These identifications preserve and reflect the families of local homology
  classes which are locally represented by a single class
  (`TauCeti.ImplicitAtlas.Core.isLocallyRepresentedAt_localHomologyFootprintMapIso_hom_iff`).
* **Equivariance.** The action of `g ∈ Γ_J` on `Z_IJ` (`TauCeti.ImplicitAtlas.Core.zeroSetAct`)
  covers the action of its restriction `g|_I ∈ Γ_I` on `X_I`, so these identifications intertwine
  the maps the two actions induce on local homology
  (`TauCeti.ImplicitAtlas.Core.localHomologyMap_zeroSetAct_comp_localHomologyFootprintMapIso_hom`),
  by `TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyMap`. In particular an
  element fixing `x` acts on the local homology of `Z_IJ` at `x` as multiplication by an integer
  `c` exactly when its restriction acts on the local homology of `X_I` at `ψ_IJ x` as
  multiplication by `c`
  (`TauCeti.ImplicitAtlas.Core.localHomologyMap_zeroSetAct_eq_zsmul_id_iff`).

The local orientation line of the regular locus `X_J^reg` at a point `x ∈ Z_IJ` over `X_I^reg` is
that of `Z_IJ` at `x` tensored with the orientation line of the normal directions `E_(J \ I)`, read
through the local product model of the atlas, and the identification above moves the first factor
to `X_I`. This is how the orientation lines `o_x ⊗ o_(E_I)^∨` of the charts are compared along the
footprint maps. The normal factor, and the resulting passage of the local orientability condition
along a coordinate change, are in
`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.CoordinateChange`.

## Main definition

* `TauCeti.ImplicitAtlas.Core.localHomologyFootprintMapIso`: the isomorphism
  `Hₖ(Z_IJ, Z_IJ ∖ {x}) ≅ Hₖ(X_I, X_I ∖ {ψ_IJ x})` at a point over the regular locus.

## Main results

* `TauCeti.ImplicitAtlas.Core.isLocalHomeomorphOn_footprintMap`: the footprint map is a local
  homeomorphism on `ψ_IJ⁻¹(X_I^reg)`.
* `TauCeti.ImplicitAtlas.Core.localHomologyMap_zeroSetAct_comp_localHomologyFootprintMapIso_hom`:
  the local homology isomorphisms of the footprint maps are equivariant.
* `TauCeti.ImplicitAtlas.Core.localHomologyMap_zeroSetAct_eq_zsmul_id_iff`: an element fixing a
  point acts as multiplication by an integer `c` on the local homology of `Z_IJ` exactly when its
  restriction acts as multiplication by `c` on that of `X_I`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases) and Definitions 4.1.1–4.1.3 (orientation lines and the virtual orientation sheaf).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 1.40 (free properly discontinuous actions give covering maps) and Section 3.3 (local
  homology).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Filter

universe w v u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-! ### Footprint maps are local homeomorphisms over the regular locus -/

/-- **The footprint map is injective near a point over the regular locus.** A point
`x ∈ Z_IJ` with `ψ_IJ x ∈ X_I^reg` has a neighbourhood on which `ψ_IJ` is injective. -/
theorem exists_mem_nhds_injOn_footprintMap {I J : Finset A} (h : I ⊆ J)
    {x : kuranishiZeroSet 𝒜.kuranishi I J} (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I) :
    ∃ W ∈ 𝓝 x, InjOn (𝒜.footprintMap h) W := by
  -- The nontrivial elements of `Γ_(J \ I)` move `x`.
  set G : Set ((α : J) → Γ α) := {g | Finset.restrict₂ (π := Γ) h g = 1 ∧ g ≠ 1}
  have hne (g : (α : J) → Γ α) (hg : g ∈ G) : x ≠ 𝒜.zeroSetAct I g x := fun heq ↦
    hg.right (𝒜.eq_one_of_act_eq h x hx g hg.left
      ((𝒜.coe_zeroSetAct_apply I g x).symm.trans (congrArg Subtype.val heq).symm))
  -- Separate `x` from each translate `g x`, `g ∈ G`.
  have key (g : (α : J) → Γ α) (hg : g ∈ G) :
      ∃ W ∈ 𝓝 x, ∀ y ∈ W, 𝒜.zeroSetAct I g y ∉ W := by
    obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds (hne g hg)
    refine ⟨U ∩ 𝒜.zeroSetAct I g ⁻¹' V,
      inter_mem hU ((𝒜.zeroSetAct I g).continuous.continuousAt.preimage_mem_nhds hV),
      fun y hy hgy ↦ hUV.ne_of_mem hgy.1 hy.2 rfl⟩
  choose! W hW hWg using key
  refine ⟨⋂ g ∈ G, W g, (biInter_mem (Set.toFinite G)).2 hW, fun y hy y' hy' hyy' ↦ ?_⟩
  obtain ⟨g, hgI, hgy⟩ := (𝒜.footprintMap_eq_footprintMap_iff h y y').1 hyy'
  by_cases hg1 : g = 1
  · subst hg1
    exact Subtype.ext (by simpa using hgy)
  · have hgG : g ∈ G := ⟨hgI, hg1⟩
    have hy'g : 𝒜.zeroSetAct I g y = y' := Subtype.ext ((𝒜.coe_zeroSetAct_apply I g y).trans hgy)
    exact absurd (hy'g ▸ mem_iInter₂.1 hy' g hgG) (hWg g hgG y (mem_iInter₂.1 hy g hgG))

/-- **The footprint map is a local homeomorphism over the regular locus.** On the open set
`ψ_IJ⁻¹(X_I^reg)` of points of `Z_IJ` over the regular locus of `X_I`, the footprint map
`ψ_IJ : Z_IJ → X_I` is a local homeomorphism: it is open, and injective near each such point. -/
theorem isLocalHomeomorphOn_footprintMap {I J : Finset A} (h : I ⊆ J) :
    IsLocalHomeomorphOn (𝒜.footprintMap h) (𝒜.footprintMap h ⁻¹' 𝒜.regLocus I) := by
  refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 fun x hx ↦ ?_
  obtain ⟨W, hW, hWinj⟩ := 𝒜.exists_mem_nhds_injOn_footprintMap h hx
  obtain ⟨U, hUW, hU, hxU⟩ := mem_nhds_iff.1 hW
  have hinj := hWinj.mono hUW
  refine ⟨U, hU.mem_nhds hxU, .of_continuous_injective_isOpenMap
    ((𝒜.continuous_footprintMap h).comp continuous_subtypeVal) ?_
    ((𝒜.isOpenMap_footprintMap h).domRestrict hU)⟩
  exact fun a b hab ↦ Subtype.ext (hinj a.property b.property hab)

/-- The footprint map restricted to the open set `ψ_IJ⁻¹(X_I^reg)` of points over the regular
locus is a local homeomorphism `ψ_IJ⁻¹(X_I^reg) → X_I`. -/
theorem isLocalHomeomorph_restrict_footprintMap {I J : Finset A} (h : I ⊆ J) :
    IsLocalHomeomorph fun p : 𝒜.footprintMap h ⁻¹' 𝒜.regLocus I ↦ 𝒜.footprintMap h p :=
  (𝒜.isLocalHomeomorphOn_footprintMap h).isLocalHomeomorph_domRestrict
    (𝒜.isOpen_preimage_regLocus h)

/-! ### Local homology along the footprint maps -/

variable {𝒞 : Type u} [Category.{v} 𝒞] [HasCoproducts.{w} 𝒞] [Abelian 𝒞] (R : 𝒞)

/-- **The local homology of the zero set and of the thickening along the footprint map.** At a
point `x ∈ Z_IJ` over the regular locus of `X_I`, the footprint map identifies the local homology
`Hₖ(Z_IJ, Z_IJ ∖ {x})` with `Hₖ(X_I, X_I ∖ {ψ_IJ x})`: excision into the open set
`ψ_IJ⁻¹(X_I^reg)`, followed by the isomorphism of the local homeomorphism
`ψ_IJ⁻¹(X_I^reg) → X_I` (`TauCeti.localHomologyIsoOfIsLocalHomeomorph`). -/
def localHomologyFootprintMapIso {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I) (k : ℕ) :
    localHomology R ({x} : Set (kuranishiZeroSet 𝒜.kuranishi I J)) k ≅
      localHomology R ({𝒜.footprintMap h x} : Set (T I)) k :=
  (localHomologyIsoOfIsOpenEmbedding R (𝒜.isOpen_preimage_regLocus h).isOpenEmbedding_subtypeVal
      (⟨x, hx⟩ : 𝒜.footprintMap h ⁻¹' 𝒜.regLocus I) k).symm ≪≫
    localHomologyIsoOfIsLocalHomeomorph R (𝒜.isLocalHomeomorph_restrict_footprintMap h)
      ⟨x, hx⟩ k

/-- The isomorphism `TauCeti.ImplicitAtlas.Core.localHomologyFootprintMapIso` is the inverse of
excision into `ψ_IJ⁻¹(X_I^reg)` followed by the isomorphism of the local homeomorphism
`ψ_IJ⁻¹(X_I^reg) → X_I`. -/
theorem localHomologyFootprintMapIso_hom {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I) (k : ℕ) :
    (𝒜.localHomologyFootprintMapIso R h x hx k).hom =
      (localHomologyIsoOfIsOpenEmbedding R (𝒜.isOpen_preimage_regLocus h).isOpenEmbedding_subtypeVal
          (⟨x, hx⟩ : 𝒜.footprintMap h ⁻¹' 𝒜.regLocus I) k).inv ≫
        (localHomologyIsoOfIsLocalHomeomorph R (𝒜.isLocalHomeomorph_restrict_footprintMap h)
          ⟨x, hx⟩ k).hom := by
  simp only [localHomologyFootprintMapIso, Iso.trans_hom, Iso.symm_hom]

/-- **The isomorphism of a footprint map, in a chart.** The isomorphism
`TauCeti.ImplicitAtlas.Core.localHomologyFootprintMapIso` at `x` is that of every open partial
homeomorphism `Ψ` defined at `x` which agrees with `ψ_IJ` near `x`, such as those provided by
`TauCeti.ImplicitAtlas.Core.isLocalHomeomorphOn_footprintMap`. -/
theorem localHomologyFootprintMapIso_eq_localHomologyIso {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I)
    (Ψ : OpenPartialHomeomorph (kuranishiZeroSet 𝒜.kuranishi I J) (T I)) (hxΨ : x ∈ Ψ.source)
    (hΨ : ∀ᶠ y in 𝓝 x, Ψ y = 𝒜.footprintMap h y) (k : ℕ) :
    𝒜.localHomologyFootprintMapIso R h x hx k =
      Ψ.localHomologyIso R hxΨ hΨ.self_of_nhds k := by
  have hi := (𝒜.isOpen_preimage_regLocus h).isOpenEmbedding_subtypeVal
  have : Nonempty (𝒜.footprintMap h ⁻¹' 𝒜.regLocus I) := ⟨⟨x, hx⟩⟩
  let i := hi.toOpenPartialHomeomorph
  have hi' : (⟨x, hx⟩ : 𝒜.footprintMap h ⁻¹' 𝒜.regLocus I) ∈ i.source := by simp [i]
  have hix : i ⟨x, hx⟩ = x := by simp [i]
  have hval : (localHomologyIsoOfIsOpenEmbedding R hi
      (⟨x, hx⟩ : 𝒜.footprintMap h ⁻¹' 𝒜.regLocus I) k).hom =
        (i.localHomologyIso R hi' hix k).hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom]
    exact (i.localHomologyIso_hom_eq_localHomologyMap R hi' hix
      (Eventually.of_forall fun y ↦ by simp [i]) _ k).symm
  ext : 1
  rw [localHomologyFootprintMapIso_hom, Iso.inv_comp_eq, hval, ← Iso.trans_hom,
    ← OpenPartialHomeomorph.localHomologyIso_trans]
  exact congrArg Iso.hom (localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIso R _ _ _
    ((continuous_subtypeVal.continuousAt.eventually hΨ).mono fun y hy ↦ by simp [i, hy]) k)

/-- **The local homology isomorphisms of the footprint maps are locally constant.** Let `α` be a
family of local homology classes of `Z_IJ` at points `q y` over the regular locus of `X_I`. It is
locally represented at `y₀` exactly when its image in the local homology of `X_I` at the points
`ψ_IJ (q y)` is. -/
theorem isLocallyRepresentedAt_localHomologyFootprintMapIso_hom_iff {Λ : Type w} [Ring Λ]
    (N : ModuleCat.{w} Λ) {I J : Finset A} (h : I ⊆ J) {Y : Type*} [TopologicalSpace Y]
    {q : Y → kuranishiZeroSet 𝒜.kuranishi I J} (hreg : ∀ y, 𝒜.footprintMap h (q y) ∈ 𝒜.regLocus I)
    {k : ℕ} {α : ∀ y, (localHomology N {q y} k : ModuleCat.{w} Λ)} {y₀ : Y}
    (hq : ContinuousAt q y₀) :
    IsLocallyRepresentedAt N (fun y ↦ 𝒜.footprintMap h (q y)) k
        (fun y ↦ (𝒜.localHomologyFootprintMapIso N h (q y) (hreg y) k).hom (α y)) y₀ ↔
      IsLocallyRepresentedAt N q k α y₀ := by
  have key : ∀ α : ∀ y, (localHomology N {q y} k : ModuleCat.{w} Λ),
      IsLocallyRepresentedAt N q k α y₀ → IsLocallyRepresentedAt N (fun y ↦ 𝒜.footprintMap h (q y))
        k (fun y ↦ (𝒜.localHomologyFootprintMapIso N h (q y) (hreg y) k).hom (α y)) y₀ := by
    intro α hα
    -- Near `q y₀`, the footprint map is an open partial homeomorphism.
    obtain ⟨Ψ, hΨ₀, hΨ⟩ := 𝒜.isLocalHomeomorphOn_footprintMap h (q y₀) (hreg y₀)
    refine hα.localHomologyIso hq Ψ ((hq.eventually_mem (Ψ.open_source.mem_nhds hΨ₀)).mono
      fun y hy ↦ ⟨hy, congrFun hΨ.symm _, ?_⟩)
    rw [𝒜.localHomologyFootprintMapIso_eq_localHomologyIso N h (q y) (hreg y) Ψ hy
      (.of_forall (congrFun hΨ.symm))]
  exact ⟨.of_map _ key
    (.of_forall fun y ↦ ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1) hq
    ((𝒜.continuous_footprintMap h).continuousAt.comp hq), key α⟩

/-- **The local homology isomorphisms of the footprint maps are equivariant.** For `g ∈ Γ_J`
sending `x ∈ Z_IJ` over the regular locus to `y`, the map induced by `g` from the local homology
of `Z_IJ` at `x` to that at `y`, followed by the isomorphism of the footprint map at `y`, is the
isomorphism at `x` followed by the map induced by the restriction `g|_I ∈ Γ_I` from the local
homology of `X_I` at `ψ_IJ x` to that at `ψ_IJ y`. -/
@[reassoc]
theorem localHomologyMap_zeroSetAct_comp_localHomologyFootprintMapIso_hom {I J : Finset A}
    (h : I ⊆ J) (g : (α : J) → Γ α) {x y : kuranishiZeroSet 𝒜.kuranishi I J}
    (hxy : 𝒜.zeroSetAct I g x = y) (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I) (k : ℕ) :
    localHomologyMap R (𝒜.zeroSetAct I g).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq hxy) k ≫
        (𝒜.localHomologyFootprintMapIso R h y
          (𝒜.footprintMap_zeroSetAct_mem_regLocus h g hxy hx) k).hom =
      (𝒜.localHomologyFootprintMapIso R h x hx k).hom ≫
        localHomologyMap R (act I (Finset.restrict₂ (π := Γ) h g)).toContinuousMap
          (𝒜.act_preimage_singleton_footprintMap_subset h g hxy) k := by
  subst hxy
  set P := 𝒜.footprintMap h ⁻¹' 𝒜.regLocus I
  have hP : IsOpenEmbedding (Subtype.val : P → kuranishiZeroSet 𝒜.kuranishi I J) :=
    (𝒜.isOpen_preimage_regLocus h).isOpenEmbedding_subtypeVal
  -- The action of `g` on `P`, which it preserves.
  let gP : P ≃ₜ P := (𝒜.zeroSetAct I g).subtype fun z ↦
    (𝒜.zeroSetAct_mem_preimage_regLocus_iff h g z).symm
  have hgP_coe (z : P) : (gP z : kuranishiZeroSet 𝒜.kuranishi I J) = 𝒜.zeroSetAct I g z :=
    Homeomorph.subtype_apply_coe _ _ z
  have hx' : x ∈ P := hx
  have hy : 𝒜.zeroSetAct I g x ∈ P := 𝒜.footprintMap_zeroSetAct_mem_regLocus h g rfl hx
  have hπ := 𝒜.isLocalHomeomorph_restrict_footprintMap h
  have hgP : ⇑gP.toContinuousMap ⁻¹' {⟨𝒜.zeroSetAct I g x, hy⟩} ⊆ {⟨x, hx'⟩} :=
    fun _ hz ↦ gP.injective (mem_singleton_iff.1 hz)
  -- On `P`, the action of `g` covers the action of `g|_I` along the local homeomorphism `ψ_IJ`.
  have e₁ : (localHomologyIsoOfIsLocalHomeomorph R hπ ⟨x, hx'⟩ k).hom ≫
      localHomologyMap R (act I (Finset.restrict₂ (π := Γ) h g)).toContinuousMap
        (𝒜.act_preimage_singleton_footprintMap_subset h g rfl) k =
      localHomologyMap R gP.toContinuousMap hgP k ≫
        (localHomologyIsoOfIsLocalHomeomorph R hπ ⟨𝒜.zeroSetAct I g x, hy⟩ k).hom :=
    localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyMap R hπ hπ
      (fun z ↦ (congrArg (𝒜.footprintMap h) (hgP_coe z)).trans
        (𝒜.footprintMap_zeroSetAct h g z)) ⟨x, hx'⟩ hgP
      (𝒜.act_preimage_singleton_footprintMap_subset h g rfl) k
  -- On `Z_IJ`, the action of `g` is read on `P` by excision.
  have e₂ : (localHomologyIsoOfIsOpenEmbedding R hP ⟨x, hx'⟩ k).hom ≫
      localHomologyMap R (𝒜.zeroSetAct I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq (e := 𝒜.zeroSetAct I g) rfl) k =
      localHomologyMap R gP.toContinuousMap hgP k ≫
        (localHomologyIsoOfIsOpenEmbedding R hP ⟨𝒜.zeroSetAct I g x, hy⟩ k).hom :=
    localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap R hP hP ⟨x, hx'⟩
      ⟨𝒜.zeroSetAct I g x, hy⟩ (fun z ↦ (hgP_coe z).symm) hgP
      (Homeomorph.preimage_singleton_subset_of_apply_eq (e := 𝒜.zeroSetAct I g) rfl) k
  have e₃ : (localHomologyIsoOfIsOpenEmbedding R hP ⟨x, hx'⟩ k).inv ≫
      localHomologyMap R gP.toContinuousMap hgP k =
      localHomologyMap R (𝒜.zeroSetAct I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq (e := 𝒜.zeroSetAct I g) rfl) k ≫
        (localHomologyIsoOfIsOpenEmbedding R hP ⟨𝒜.zeroSetAct I g x, hy⟩ k).inv := by
    rw [Iso.inv_comp_eq, reassoc_of% e₂, Iso.hom_inv_id, Category.comp_id]
  rw [localHomologyFootprintMapIso_hom, localHomologyFootprintMapIso_hom, Category.assoc,
    ← reassoc_of% e₃, ← e₁]

/-- **An element fixing a point acts as multiplication by an integer on the local homology of the
zero set exactly when its restriction does so on that of the thickening.** Let `g ∈ Γ_J` fix a
point `x ∈ Z_IJ` over the regular locus of `X_I`. Then `g` acts on the local homology of `Z_IJ`
at `x` as multiplication by an integer `c` exactly when its restriction `g|_I ∈ Γ_I` acts on the
local homology of `X_I` at `ψ_IJ x` as multiplication by `c`. -/
theorem localHomologyMap_zeroSetAct_eq_zsmul_id_iff {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α) {x : kuranishiZeroSet 𝒜.kuranishi I J} (hgx : 𝒜.zeroSetAct I g x = x)
    (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I) (k : ℕ) (c : ℤ) :
    localHomologyMap R (𝒜.zeroSetAct I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hgx) k = c • 𝟙 _ ↔
      localHomologyMap R (act I (Finset.restrict₂ (π := Γ) h g)).toContinuousMap
        (𝒜.act_preimage_singleton_footprintMap_subset h g hgx) k = c • 𝟙 _ :=
  (𝒜.localHomologyFootprintMapIso R h x hx k).eq_zsmul_id_iff_of_comp_hom_eq_hom_comp
    (𝒜.localHomologyMap_zeroSetAct_comp_localHomologyFootprintMapIso_hom R h g hgx hx k) c

end TauCeti.ImplicitAtlas.Core
