/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.DeformationSpace
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pushforward

/-!
# The boundary partial complexes of an implicit atlas with boundary

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) of virtual
dimension `d` on `X`, with closed boundary `∂X`, and let `I ⊆ J ⊆ B` be finite sets of indices,
`m_B = dim E_B`. Its partial virtual complexes
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`)

`R_IJ(K)^q = C_(d + m_B - q)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`

are the relative ones. The absolute partial complexes of Pardon are cones over the **boundary
partial complexes**, the invariant chains on the physical boundary piece `∂ₓD_(I,J,B)`
(`TauCeti.ImplicitAtlasWithBoundary.deformationBoundary`) one dimension lower:

`N_IJ(K)^q = C_(d + m_B - 1 - q)(∂ₓD_(I,J,B), ∂ₓD_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`.

The physical boundary piece is the deformation space `D^∂_(I,J,B)` of the boundary atlas
(`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`), an implicit atlas of virtual dimension
`d - 1` on `∂X`, through the closed embedding
`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryInclusion`, and the support `Z_K ∩ ∂ₓD` is
the support of `K ∩ ∂X` for the boundary atlas. So `N_IJ(K)` is the partial virtual complex of the
boundary atlas at the compact set `K ∩ ∂X`, and this file defines it that way: `N_IJ` is the
pushforward along the closed inclusion `∂X ⊆ X` (`TopCat.KPresheaf.pushforward`) of the partial
virtual complex of the boundary atlas, of virtual dimension `d - 1`
(`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplex`). This makes it a K-presheaf
of cochain complexes on `X`, with the interval arrows of the boundary atlas.

* **The inclusion of the boundary pairs.** For compact `K ⊆ X`, the inclusion
  `D^∂_(I,J,B) → D_(I,J,B)` is an equivariant map of pairs
  `(D^∂, D^∂ ∖ Z^∂_(K ∩ ∂X)) ⟶ (D, D ∖ Z_K)`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryPairInclusion`), compatible with the
  restrictions in `K` and with the comparison maps of the deformation pairs.
* **The boundary chain map.** On invariant chains it induces the map of K-presheaves
  `N_IJ ⟶ R_IJ^(d-1)` from the boundary partial complex to the partial virtual complex
  `R_IJ^(d-1)` of `𝒜` computed with virtual dimension `d - 1`, that is,
  `R_IJ^(d-1)(K)^q = C_(d + m_B - 1 - q)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`
  (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplexι`). This is the pushforward
  `i_*` of chains along `∂ₓD ⊆ D`, the map from which the absolute partial complex is the cone. It
  commutes with the unweighted comparison maps and with the interval arrows, which carry the same
  weights `|Γ_(J ∖ J')|⁻¹` on both sides
  (`boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexArrow_app` in the namespace
  `TauCeti.ImplicitAtlasWithBoundary`).
  So the boundary partial complexes form an interval diagram on the subsets of `B`
  (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagram`), and the boundary chain maps
  form a map of interval diagrams to the partial virtual complexes of virtual dimension `d - 1`
  (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagramι`).
* **Homotopy K-sheaf.** On a locally compact Hausdorff space, and for coefficients in which the
  orders of the isotropy groups are units, the boundary partial complexes are homotopy K-sheaves
  (`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_boundaryPartialVirtualComplex`), as
  pushforwards of the partial virtual complexes of the boundary atlas along a proper map.

The cone itself, with its comparison to the native cochain cone, is not treated here.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.2.3 (the restriction
  to the boundary), Definition 4.2.5 (the relative and absolute partial complexes), Definition 4.2.6
  (the weighted interval arrows) and Lemma A.3.3 (pushforward of homotopy K-sheaves).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module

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

/-! ### The inclusion of the boundary deformation pairs -/

/-- **The inclusion of the boundary deformation pairs.** For `K' ⊆ ∂X` containing `K ∩ ∂X`, the
inclusion `D^∂_(I,J,B) → D_(I,J,B)` of the deformation space of the boundary atlas
(`deformationBoundaryInclusion`) is an equivariant map of pairs
`(D^∂_(I,J,B), D^∂_(I,J,B) ∖ Z^∂_K') ⟶ (D_(I,J,B), D_(I,J,B) ∖ Z_K)`: a point whose image lies in
`Z_K` lies in the support of `K ∩ ∂X` for the boundary atlas
(`deformationBoundaryInclusion_mem_deformationSupport_iff`). -/
def deformationBoundaryPairInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) {K' : Set bd}
    {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K') :
    𝒜.boundaryAtlas.deformationPairFunctor I hJB K' ⟶ 𝒜.deformationPairFunctor I hJB K where
  app _ := TopPair.ofSubsetMap
    (TopCat.ofHom ⟨𝒜.deformationBoundaryInclusion I hJB,
      𝒜.continuous_deformationBoundaryInclusion I hJB⟩)
    fun p hp h ↦ hp (deformationSupport_mono hK
      ((deformationBoundaryInclusion_mem_deformationSupport_iff p).1 h))
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    dsimp only [deformationPairFunctor_map]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _ fun p ↦
      deformationBoundaryInclusion_deformationAction g p) ..

/-- The inclusion of the boundary deformation pairs is the inclusion `D^∂_(I,J,B) → D_(I,J,B)`. -/
@[simp]
theorem deformationBoundaryPairInclusion_app_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) {K' : Set bd} {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K')
    (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    TopPair.Hom.fst ((𝒜.deformationBoundaryPairInclusion I hJB hK).app Y) p =
      𝒜.deformationBoundaryInclusion I hJB p :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜.boundaryAtlas.deformationSpace I hJB)) _ _ p

/-- The components of the inclusion of the boundary deformation pairs are the maps of pairs
induced by the inclusion `D^∂_(I,J,B) → D_(I,J,B)`. -/
theorem deformationBoundaryPairInclusion_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K' : Set bd} {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K') (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.deformationBoundaryPairInclusion I hJB hK).app Y = TopPair.ofSubsetMap
      (B := (𝒜.boundaryAtlas.deformationSupport I hJB K')ᶜ) (B' := (𝒜.deformationSupport I hJB K)ᶜ)
      (TopCat.ofHom ⟨𝒜.deformationBoundaryInclusion I hJB,
        𝒜.continuous_deformationBoundaryInclusion I hJB⟩)
      fun p hp h ↦ hp (deformationSupport_mono hK
        ((deformationBoundaryInclusion_mem_deformationSupport_iff p).1 h)) :=
  (rfl)

variable {𝒜}

/-- The inclusion of the boundary deformation pairs commutes with the restrictions along
`K ⊆ L` and `K' ⊆ L'`. -/
@[reassoc]
theorem deformationPairRestriction_comp_deformationBoundaryPairInclusion {I J B : Finset A}
    (hJB : J ⊆ B) {K' L' : Set bd} {K L : Set X} (h' : K' ⊆ L') (h : K ⊆ L)
    (hK : Subtype.val ⁻¹' K ⊆ K') (hL : Subtype.val ⁻¹' L ⊆ L') :
    𝒜.boundaryAtlas.deformationPairRestriction I hJB h' ≫
        𝒜.deformationBoundaryPairInclusion I hJB hK =
      𝒜.deformationBoundaryPairInclusion I hJB hL ≫ 𝒜.deformationPairRestriction I hJB h := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  simp only [NatTrans.comp_app, deformationPairRestriction_app,
    deformationBoundaryPairInclusion_app]
  -- Both composites have ambient map the inclusion, since the restrictions are identities.
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The inclusion of the boundary deformation pairs commutes with the comparisons of deformation
pairs (`deformationBoundaryInclusion_deformationMap`). -/
@[reassoc]
theorem deformationBoundaryPairInclusion_comp_deformationPairArrow {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) {K' : Set bd} {K : Set X}
    (hK : Subtype.val ⁻¹' K ⊆ K') :
    𝒜.deformationBoundaryPairInclusion I hJB hK ≫ 𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K =
      𝒜.boundaryAtlas.deformationPairArrow hII' hI'J' hJ'J hJB K' ≫
        𝒜.deformationBoundaryPairInclusion I' (hJ'J.trans hJB) hK := by
  -- Both composites have ambient map `p ↦ (e, t, ψ_J'J(x))`.
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _ (ConcreteCategory.ext_apply
    fun p ↦ ?_))
  simp only [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [deformationBoundaryPairInclusion_app_fst_apply (p := p), deformationPairArrow_app_fst_apply,
    𝒜.boundaryAtlas.deformationPairArrow_app_fst_apply (p := p),
    deformationBoundaryPairInclusion_app_fst_apply]
  exact (deformationBoundaryInclusion_deformationMap p 0).symm

/-! ### The boundary partial complexes -/

section Complexes

variable (k : Type u) [CommRing k]

variable (𝒜) in
/-- **The boundary partial complex** `N_IJ` of an implicit atlas with boundary of virtual
dimension `d` (Pardon, Definition 4.2.5), for `I ⊆ J ⊆ B`: the K-presheaf of cochain complexes on
`X` whose value on a compact set `K` is the partial virtual complex of the boundary atlas, of
virtual dimension `d - 1`, at `K ∩ ∂X`, namely
`N_IJ(K)^q = C_(d + m_B - 1 - q)(∂ₓD_(I,J,B), ∂ₓD_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`. It is the
pushforward along the proper inclusion `∂X ⊆ X` (`TopCat.KPresheaf.pushforward`) of the partial
virtual complex of the boundary atlas. -/
-- The body is exposed so that the values are definitionally the partial virtual complexes of the
-- boundary atlas: the boundary chain map, a map out of these values, typechecks only then.
@[expose]
def boundaryPartialVirtualComplex (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
    𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).obj
      (𝒜.boundaryAtlas.partialVirtualComplex k (d - 1) I hJB)

/-- The value of the boundary partial complex on a compact set `K ⊆ X` is the partial virtual
complex of the boundary atlas, of virtual dimension `d - 1`, on `K ∩ ∂X`. -/
@[simp]
theorem boundaryPartialVirtualComplex_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplex k I hJB).obj K =
      (𝒜.boundaryAtlas.partialVirtualComplex k (d - 1) I hJB).obj
        (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) :=
  TopCat.KPresheaf.pushforward_obj_obj ..

/-- The restrictions of the boundary partial complex are those of the partial virtual complex of
the boundary atlas, of virtual dimension `d - 1`, along `L ∩ ∂X ⊆ K ∩ ∂X`. -/
theorem boundaryPartialVirtualComplex_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.boundaryPartialVirtualComplex k I hJB).map h =
      (𝒜.boundaryAtlas.partialVirtualComplex k (d - 1) I hJB).map
        (homOfLE (Compacts.properPreimage_mono 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal
          (leOfHom h.unop))).op :=
  TopCat.KPresheaf.pushforward_obj_map ..

variable (𝒜) in
/-- **The boundary chain map** `i_* : N_IJ ⟶ R_IJ^(d-1)` of an implicit atlas with boundary: the
map of K-presheaves from the boundary partial complex to the partial virtual complex `R_IJ^(d-1)`
of `𝒜` computed with virtual dimension `d - 1`, induced on invariant chains by the inclusion of the
boundary deformation pairs. In cochain degree `q` it pushes the chains of dimension
`d + m_B - 1 - q` on `∂ₓD_(I,J,B)` forward to `D_(I,J,B)`. -/
def boundaryPartialVirtualComplexι (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.boundaryPartialVirtualComplex k I hJB ⟶ 𝒜.partialVirtualComplex k (d - 1) I hJB where
  app K := (invariantChainsFunctor ρ k B _).map
    (𝒜.deformationBoundaryPairInclusion I hJB (K := K.unop)
      (K' := Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)
      (Compacts.coe_properPreimage _ _).superset)
  naturality K L h := by
    let F := invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    refine F.congr_map ?_
    simp only [deformationPairPresheaf_map]
    exact deformationPairRestriction_comp_deformationBoundaryPairInclusion hJB _ _ _ _

/-- The component at `K` of the boundary chain map is the map of invariant chains induced by the
inclusion of the boundary deformation pairs of `K`. -/
theorem boundaryPartialVirtualComplexι_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexι k I hJB).app K = (invariantChainsFunctor ρ k B _).map
      (𝒜.deformationBoundaryPairInclusion I hJB (K := K.unop)
        (K' := Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)
        (Compacts.coe_properPreimage _ _).superset) :=
  (rfl)

/-- **The boundary chain map commutes with the comparisons of partial complexes**, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B` and a compact set `K ⊆ X`: the comparison maps of the boundary atlas, at
`K ∩ ∂X`, are those of `𝒜` restricted to the physical boundary pieces. -/
@[reassoc]
theorem boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexMap_app
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexι k I hJB).app K ≫
        (𝒜.partialVirtualComplexMap k (d - 1) hII' hI'J' hJ'J hJB).app K =
      (𝒜.boundaryAtlas.partialVirtualComplexMap k (d - 1) hII' hI'J' hJ'J hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        (𝒜.boundaryPartialVirtualComplexι k I' (hJ'J.trans hJB)).app K := by
  simp only [partialVirtualComplexMap_app, boundaryPartialVirtualComplexι_app]
  -- Both sides are images under the invariant chains of composites of maps of pairs.
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _
    (deformationBoundaryPairInclusion_comp_deformationPairArrow hII' hI'J' hJ'J hJB _)).trans
      (Functor.map_comp _ _ _))

variable (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The boundary chain map commutes with the interval arrows**, for `I ⊆ I' ⊆ J' ⊆ J ⊆ B` and a
compact set `K ⊆ X`: both interval arrows are the comparison maps weighted by
`|Γ_(J ∖ J')|⁻¹`. -/
@[reassoc]
theorem boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexArrow_app
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexι k I hJB).app K ≫
        (𝒜.partialVirtualComplexArrow k hΓ (d - 1) hII' hI'J' hJ'J hJB).app K =
      (𝒜.boundaryAtlas.partialVirtualComplexArrow k hΓ (d - 1) hII' hI'J' hJ'J hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        (𝒜.boundaryPartialVirtualComplexι k I' (hJ'J.trans hJB)).app K := by
  simp only [partialVirtualComplexArrow_def, NatTrans.app_smul, Linear.comp_smul,
    boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexMap_app]
  exact (Linear.smul_comp _ _ _ _ _ _).symm

variable (𝒜) in
/-- **The interval diagram of boundary partial complexes** of a finite set `B` of indices: the
boundary partial complex `N_IJ` on each interval `I ⊆ J` of subsets of `B`, and the weighted
interval arrows of the boundary atlas, pushed forward to `X` (`TopCat.KPresheaf.pushforward`). -/
-- The body is exposed so that the values are definitionally the boundary partial complexes: the
-- statement of `boundaryPartialVirtualDiagram_obj` typechecks only then.
@[expose]
def boundaryPartialVirtualDiagram (B : Finset A) :
    IntervalDiagram (Set.Iic B)
      (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)) :=
  𝒜.boundaryAtlas.partialVirtualDiagram k hΓ (d - 1) B ⋙
    TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
      𝒜.isClosed_baseBoundary.isProperMap_subtypeVal

/-- The value of the interval diagram of boundary partial complexes on an interval `I ⊆ J` of
subsets of `B` is the boundary partial complex `N_IJ`. -/
@[simp]
theorem boundaryPartialVirtualDiagram_obj (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualDiagram k hΓ B).obj x =
      𝒜.boundaryPartialVirtualComplex k x.unop.fst.val x.unop.snd.property :=
  (rfl)

/-- The arrows of the interval diagram of boundary partial complexes are the weighted interval
arrows of the boundary atlas, of virtual dimension `d - 1`, on `K ∩ ∂X`
(`partialVirtualDiagram_map` pushed forward along `∂X ⊆ X`). -/
theorem boundaryPartialVirtualDiagram_map_app (B : Finset A)
    {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ} (f : x ⟶ y) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((𝒜.boundaryPartialVirtualDiagram k hΓ B).map f).app K =
      (𝒜.boundaryAtlas.partialVirtualComplexArrow k hΓ (d - 1)
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).1 y.unop.fst_le_snd
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 x.unop.snd.property).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) :=
  TopCat.KPresheaf.pushforward_map_app ..

variable (𝒜) in
/-- **The boundary chain maps as a map of interval diagrams**: on each interval `I ⊆ J` of
subsets of `B`, the boundary chain map `N_IJ ⟶ R_IJ^(d-1)` to the partial virtual complex of
virtual dimension `d - 1`. These commute with the interval arrows
(`boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexArrow_app`). -/
def boundaryPartialVirtualDiagramι (B : Finset A) :
    𝒜.boundaryPartialVirtualDiagram k hΓ B ⟶ 𝒜.partialVirtualDiagram k hΓ (d - 1) B where
  app x := 𝒜.boundaryPartialVirtualComplexι k x.unop.fst.val x.unop.snd.property
  naturality _ _ _ := NatTrans.ext (funext fun K ↦
    (boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexArrow_app k hΓ _ _ _ _ K).symm)

/-- The component of the map of interval diagrams at an interval `I ⊆ J` is the boundary chain
map `N_IJ ⟶ R_IJ^(d-1)`. -/
@[simp]
theorem boundaryPartialVirtualDiagramι_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualDiagramι k hΓ B).app x =
      𝒜.boundaryPartialVirtualComplexι k x.unop.fst.val x.unop.snd.property :=
  (rfl)

include hΓ in
/-- **The boundary partial complexes are homotopy K-sheaves.** For an implicit atlas with boundary
on a locally compact Hausdorff space, and coefficients in a commutative ring in which the orders of
the isotropy groups are units, the boundary partial complex `N_IJ` is a homotopy K-sheaf: it is the
pushforward along the proper inclusion `∂X ⊆ X` of the partial virtual complex of the boundary
atlas, which is one (`TauCeti.ImplicitAtlas.Core.isHomotopyKSheaf_partialVirtualComplex`), and
pushforward along a proper map preserves homotopy K-sheaves
(`TopCat.KPresheaf.IsHomotopyKSheaf.pushforward`). -/
theorem isHomotopyKSheaf_boundaryPartialVirtualComplex [T2Space X] [LocallyCompactSpace X]
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.boundaryPartialVirtualComplex k I hJB).IsHomotopyKSheaf := by
  have : LocallyCompactSpace bd := 𝒜.isClosed_baseBoundary.locallyCompactSpace
  exact TopCat.KPresheaf.IsHomotopyKSheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
    𝒜.isClosed_baseBoundary.isProperMap_subtypeVal
    (𝒜.boundaryAtlas.isHomotopyKSheaf_partialVirtualComplex (k := k) hΓ (d - 1) I hJB)

end Complexes

end TauCeti.ImplicitAtlasWithBoundary
