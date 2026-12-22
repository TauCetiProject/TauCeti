/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.DeformationSpace
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
public import TauCeti.Topology.Sheaves.KSheaf.ShortExact
import TauCeti.Algebra.BigOperators.Finset.SDiff

/-!
# The absolute partial virtual complexes of an implicit atlas with boundary

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `X`
(`TauCeti.ImplicitAtlasWithBoundary`), with thickenings `X_J` and their boundaries
`∂X_J ⊆ X_J`, and let `I ⊆ J ⊆ B` be finite sets of indices. The partial virtual complex
`R_IJ(K)^q = C_(d + m_B - q)(D, D ∖ Z_K; o_(E_B)^∨)^(Γ_B)` on the deformation space
`D = D_(I,J,B)` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`) is Pardon's *relative*
partial complex: its cohomology computes the virtual cohomology of `X` relative to `∂X`. The
*absolute* partial complex is the mapping cone of the chains on the physical boundary of `D`
(Pardon, Definition 4.2.5). This file constructs it.

The physical boundary `∂ₓD ⊆ D` (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundary`), the
closed invariant subset of the points `(e, t, x)` of `D` with `x ∈ ∂X_J`, is in
`TauCeti.Topology.ImplicitAtlas.DeformationSpace.Boundary`.

* **The boundary complexes** (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplex`). The
  pairs `(∂ₓD, ∂ₓD ∖ Z_K)` along the supports `Z_K ∩ ∂ₓD` form a K-presheaf of pairs with an
  action of `Γ_B` (`boundaryPairPresheaf`), and the inclusion of `∂ₓD` in `D` is an equivariant
  map of pairs `(∂ₓD, ∂ₓD ∖ Z_K) ⟶ (D, D ∖ Z_K)`, natural in `K` (`boundaryPairInclusion`). The
  invariant chains `N'_IJ(K)^q = C_(d + m_B - q)(∂ₓD, ∂ₓD ∖ Z_K; o_(E_B)^∨)^(Γ_B)`, in the same
  cochain degrees as `R_IJ`, form the K-presheaf `boundaryPartialComplex`, and the inclusion
  induces the map `i_* : N'_IJ ⟶ R_IJ` (`boundaryPartialComplexInclusion`). Pardon's boundary
  complex `N_IJ(K)^q = C_(d + m_B - 1 - q)(∂ₓD, ∂ₓD ∖ Z_K; o_(E_B)^∨)^(Γ_B)` is its shift
  `N'_IJ⟦1⟧`, with the differential `-∂` of the native shift.
* **The absolute complex** (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex`).
  It is the mapping cone `K ↦ cone (i_*)` of Mathlib (`CochainComplex.mappingCone`), with terms
  `N_IJ(K)^q ⊕ R_IJ(K)^q = N'_IJ(K)^(q + 1) ⊕ R_IJ(K)^q` and differential
  `(a, b) ↦ (-∂a, i_* a + ∂b)`: Pardon's cone, with the two summands in the opposite order.
* **The restriction from the relative to the absolute complex**
  (`TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexToAbsolute`, Pardon's (4.2.6)). It is the
  inclusion of `R_IJ` in the cone, the first map of the short exact sequence
  `R_IJ ⟶ cone (i_*) ⟶ N'_IJ⟦1⟧` of K-presheaves
  (`CategoryTheory.NatTrans.shortExact_mappingConeInrShortComplex`), whose cokernel is the boundary
  complex `N_IJ = N'_IJ⟦1⟧`. When `∂X_J` is empty the boundary complex
  vanishes and the restriction is an isomorphism
  (`isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty`):
  for an atlas without boundary the relative and absolute complexes agree.
* **Homotopy K-sheaves.** When the orders of the isotropy groups are units of `k` and `X` is locally
  compact Hausdorff, the boundary complexes are homotopy K-sheaves
  (`isHomotopyKSheaf_boundaryPartialComplex`), by the argument for the relative complexes applied to
  the supports `Z_K ∩ ∂ₓD`
  (`TauCeti.ImplicitAtlas.isHomotopyKSheaf_supportPairPresheaf_comp_invariantChainsFunctor`),
  and so are the absolute complexes, as mapping cones of homotopy K-sheaves
  (`isHomotopyKSheaf_absolutePartialVirtualComplex`). This is the part of Pardon's partial purity
  (Pardon, Section 4.3) that holds without orientation hypotheses.

* **The interval arrows** (Pardon, Definition 4.2.6). For `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, the comparison
  map `(e, t, x) ↦ (e, t, ψ_J'J(x))` of deformation spaces carries `∂ₓD_(I,J,B)` into
  `∂ₓD_(I',J',B)` (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryMap`), so it gives a
  comparison of the physical boundary pairs (`boundaryPairArrow`) and of the boundary complexes
  `N'_IJ ⟶ N'_I'J'` (`boundaryPartialComplexMap`), compatible with the inclusions `i_*`
  (`boundaryPartialComplexInclusion_comp_partialVirtualComplexMap`). Weighted by
  `|Γ_(J ∖ J')|⁻¹` as the interval arrows of the relative complexes are, these give the interval
  arrows of the boundary complexes (`boundaryPartialComplexArrow`), and the induced maps of mapping
  cones are the interval arrows `cone (i_*)_IJ ⟶ cone (i_*)_I'J'` of the absolute complexes
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplexArrow`). Identities and
  composites are strict, so the absolute complexes form an interval diagram on the subsets of `B`
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualDiagram`), and the restrictions
  `R_IJ ⟶ cone (i_*)_IJ` form a map of interval diagrams from the relative partial complexes
  (`TauCeti.ImplicitAtlasWithBoundary.partialVirtualDiagramToAbsolute`). The absolute virtual
  complex, the flag total of this diagram, is in
  `TauCeti.Topology.ImplicitAtlas.VirtualComplex.Absolute`.

The identification of `∂ₓD` with the deformation space of the boundary atlas
(`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`) and the purity of the absolute complexes of a
locally orientable atlas are not treated here.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1 (deformation
  spaces and their physical boundary), Definition 4.2.5 (the relative and absolute partial
  complexes), equation (4.2.6) (the restriction from the relative to the absolute complex),
  Definition 4.2.6 (the weighted interval arrows) and Section 4.3 (partial purity).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module Set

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

/-! ### The pairs on the physical boundary -/

/-- The support `Z_K ∩ ∂ₓD ⊆ ∂ₓD` of a compact set `K ⊆ X` on the physical boundary, as a monotone
function of `K`. -/
def boundarySupportHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Compacts (TopCat.of X) →o Set (𝒜.deformationBoundary I hJB) :=
  ⟨fun K ↦ Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K,
    fun _ _ h ↦ preimage_mono (deformationSupport_mono h)⟩

@[simp]
theorem boundarySupportHom_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    𝒜.boundarySupportHom I hJB K = Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K :=
  (rfl)

/-- The supports `Z_K ∩ ∂ₓD` have complements invariant under `Γ_B`, as the supports `Z_K` do. -/
theorem mapsTo_smul_compl_boundarySupportHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)) :
    MapsTo (g • ·) (𝒜.boundarySupportHom I hJB K)ᶜ (𝒜.boundarySupportHom I hJB K)ᶜ :=
  fun p hp ↦ (deformationAction_mem_deformationSupport_iff g p.val).not.2 hp

/-- The inclusion `∂ₓD ⟶ D_(I,J,B)` maps the complement of `Z_K ∩ ∂ₓD` into the complement of
`Z_K`. -/
theorem mapsTo_val_compl_boundarySupportHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    MapsTo Subtype.val (𝒜.boundarySupportHom I hJB K)ᶜ (𝒜.deformationSupport I hJB K)ᶜ :=
  fun _ hp ↦ hp

/-- The comparison map of physical boundary pieces `∂ₓD_(I,J,B) → ∂ₓD_(I',J',B)` maps the
complement of `Z_K ∩ ∂ₓD_(I,J,B)` into the complement of `Z_K ∩ ∂ₓD_(I',J',B)`
(`deformationMap_mem_deformationSupport_iff`). -/
theorem mapsTo_deformationBoundaryMap_compl_boundarySupportHom {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    MapsTo (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB) (𝒜.boundarySupportHom I hJB K)ᶜ
      (𝒜.boundarySupportHom I' (hJ'J.trans hJB) K)ᶜ := fun p hp h ↦ by
  rw [boundarySupportHom_apply, mem_preimage, coe_deformationBoundaryMap_apply,
    deformationMap_mem_deformationSupport_iff] at h
  exact hp h.1

/-- **The pairs on the physical boundary** `(∂ₓD, ∂ₓD ∖ Z_K)`, with the action of `Γ_B`, as a
contravariant functor of the compact set `K ⊆ X`, whose restrictions are induced by the identity
of `∂ₓD`: the pairs along the invariant family of supports `K ↦ Z_K ∩ ∂ₓD`. -/
-- The body is exposed so that the values are definitionally the pairs `(∂ₓD, ∂ₓD ∖ Z_K)`: the
-- inclusion `boundaryPairInclusion`, a map out of them, typechecks only then.
@[expose]
def boundaryPairPresheaf (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :=
  supportPairPresheaf (𝒜.deformationBoundary I hJB) (𝒜.boundarySupportHom I hJB)
    (𝒜.mapsTo_smul_compl_boundarySupportHom I hJB)

/-- **The inclusion of the physical boundary pairs.** The inclusion `∂ₓD ⟶ D_(I,J,B)` is an
equivariant map of pairs `(∂ₓD, ∂ₓD ∖ Z_K) ⟶ (D_(I,J,B), D_(I,J,B) ∖ Z_K)`, natural in the compact
set `K`. -/
def boundaryPairInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.boundaryPairPresheaf I hJB ⟶ 𝒜.deformationPairPresheaf I hJB where
  app K :=
    { app _ := TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
        (𝒜.mapsTo_val_compl_boundarySupportHom I hJB K.unop)
      naturality x y g := by
        obtain rfl : x = SingleObj.star _ := rfl
        obtain rfl : y = SingleObj.star _ := rfl
        -- Both composites send a point `p` of `∂ₓD` to `g • p`, read in `D_(I,J,B)`; the actions
        -- are the maps of pairs `TopPair.ofSubsetActionFunctor_map` and
        -- `deformationPairFunctor_map`.
        exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq
          (h := ConcreteCategory.hom_ext _ _ fun p ↦ deformationSpace_smul_def g p.val) .. }
  naturality K L h := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, deformationPairPresheaf_map,
      deformationPairRestriction_app]
    -- Both composites are the inclusion `∂ₓD ⟶ D_(I,J,B)`, as the restrictions are identities.
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The inclusion of the physical boundary pairs is the inclusion `∂ₓD ⟶ D_(I,J,B)`. -/
@[simp]
theorem boundaryPairInclusion_app_app_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst (((𝒜.boundaryPairInclusion I hJB).app K).app Y) p = p.val :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜.deformationBoundary I hJB)) _ _ p

/-! ### The comparison of the physical boundary pairs -/

/-- **The comparison of the physical boundary pairs.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, the comparison
map of physical boundary pieces `∂ₓD_(I,J,B) → ∂ₓD_(I',J',B)`, `(e, t, x) ↦ (e, t, ψ_J'J(x))`
(`deformationBoundaryMap`), is an equivariant map of pairs
`(∂ₓD_(I,J,B), ∂ₓD_(I,J,B) ∖ Z_K) ⟶ (∂ₓD_(I',J',B), ∂ₓD_(I',J',B) ∖ Z_K)`, natural in the compact
set `K`: the comparison of deformation pairs (`TauCeti.ImplicitAtlas.Core.deformationPairArrow`)
on the physical boundaries. -/
def boundaryPairArrow {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hJB : J ⊆ B) : 𝒜.boundaryPairPresheaf I hJB ⟶ 𝒜.boundaryPairPresheaf I' (hJ'J.trans hJB) where
  app K :=
    { app _ := TopPair.ofSubsetMap (TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB))
        (𝒜.mapsTo_deformationBoundaryMap_compl_boundarySupportHom hII' hI'J' hJ'J hJB K.unop)
      naturality x y g := by
        obtain rfl : x = SingleObj.star _ := rfl
        obtain rfl : y = SingleObj.star _ := rfl
        -- Both composites send `p` to `g • (e, t, ψ_J'J(x))`, as the comparison map is
        -- equivariant.
        exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _
          fun p ↦ deformationBoundaryMap_smul hII' hI'J' hJ'J hJB g p) .. }
  naturality K L h := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    -- Both composites are the comparison map, as the restrictions are identities.
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The components of the comparison of the physical boundary pairs are the maps of pairs induced
by the comparison map of physical boundary pieces. -/
theorem boundaryPairArrow_app_app {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB).app K).app Y =
      TopPair.ofSubsetMap (TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB))
        (𝒜.mapsTo_deformationBoundaryMap_compl_boundarySupportHom hII' hI'J' hJ'J hJB K.unop) :=
  (rfl)

/-- The comparison of the physical boundary pairs is the comparison map of physical boundary
pieces. -/
@[simp]
theorem boundaryPairArrow_app_app_fst_apply {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst (((𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB).app K).app Y) p =
      𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB p := by
  rw [boundaryPairArrow_app_app]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜.deformationBoundary I hJB)) _ _ p

variable {𝒜}

/-- **The comparison of the physical boundary pairs commutes with the inclusion of the physical
boundaries**: on the physical boundary of `D_(I,J,B)`, the comparison of deformation pairs is
the comparison of the physical boundary pairs. -/
@[reassoc]
theorem boundaryPairArrow_app_comp_boundaryPairInclusion_app {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB).app K ≫
        (𝒜.boundaryPairInclusion I' (hJ'J.trans hJB)).app K =
      (𝒜.boundaryPairInclusion I hJB).app K ≫
        𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K.unop := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  -- The second composite passes through `(deformationPairPresheaf I hJB).obj K`, which is the
  -- domain `deformationPairFunctor I hJB K.unop` of `deformationPairArrow` only by definition, so
  -- its `NatTrans.comp_app` is given its arguments explicitly.
  rw [NatTrans.comp_app, NatTrans.comp_app ((𝒜.boundaryPairInclusion I hJB).app K)
    (𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K.unop), boundaryPairArrow_app_app,
    deformationPairArrow_app]
  -- Both composites are maps of pairs `TopPair.ofSubsetMap` with ambient map
  -- `p ↦ (e, t, ψ_J'J(x))`.
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _
    fun p ↦ coe_deformationBoundaryMap_apply hII' hI'J' hJ'J hJB p)

/-- The comparison of the physical boundary pairs of an interval with itself is the identity
(`deformationBoundaryMap_self`). -/
@[simp]
theorem boundaryPairArrow_self {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPairArrow subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
  refine NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun Y ↦
    TopPair.hom_ext_of_fst _ ?_))
  rw [NatTrans.id_app, NatTrans.id_app, TopPair.Hom.fst_id, boundaryPairArrow_app_app,
    TopPair.ofSubsetMap_fst]
  exact
    ((congrArg TopCat.ofHom (deformationBoundaryMap_self (𝒜 := 𝒜) hIJ hJB)).trans TopCat.ofHom_id)

/-- Comparisons of the physical boundary pairs compose
(`deformationBoundaryMap_comp_deformationBoundaryMap`). -/
@[reassoc (attr := simp)]
theorem boundaryPairArrow_comp_boundaryPairArrow {I I' I'' J J' J'' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') (hJB : J ⊆ B) :
    𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB ≫
        𝒜.boundaryPairArrow hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
      𝒜.boundaryPairArrow (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB := by
  refine NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun Y ↦ ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, boundaryPairArrow_app_app, boundaryPairArrow_app_app,
    boundaryPairArrow_app_app]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ ((TopCat.ofHom_comp _ _).symm.trans
    (congrArg TopCat.ofHom (deformationBoundaryMap_comp_deformationBoundaryMap (𝒜 := 𝒜) ..)))

variable (𝒜)

/-! ### The boundary and absolute partial complexes -/

section Complexes

variable (k : Type u) [CommRing k]

/-- **The boundary partial complex** `N'_IJ` of an implicit atlas with boundary of virtual dimension
`d`, for `I ⊆ J ⊆ B`: the K-presheaf of cochain complexes on `X` whose value on a compact set `K`
is the complex of invariant relative chains
`N'_IJ(K)^q = C_(d + m_B - q)(∂ₓD, ∂ₓD ∖ Z_K; o_(E_B)^∨)^(Γ_B)` on the physical boundary `∂ₓD` of
`D_(I,J,B)`, in the cochain degrees of the partial virtual complex `R_IJ`. Pardon's boundary complex
`N_IJ`, with the chains of dimension `d + m_B - 1 - q` in degree `q`, is its shift by `1`. -/
-- The body is exposed so that the values are definitionally the invariant chains of the pairs:
-- the inclusion `boundaryPartialComplexInclusion`, a map out of them, typechecks only then.
@[expose]
def boundaryPartialComplex (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  𝒜.boundaryPairPresheaf I hJB ⋙
    invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))

/-- The boundary partial complex is the invariant chains of the physical boundary pairs. -/
theorem boundaryPartialComplex_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplex k I hJB = 𝒜.boundaryPairPresheaf I hJB ⋙
      invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
  (rfl)

/-- The value of the boundary partial complex on a compact set `K` is the complex of invariant
relative chains of the physical boundary pair of `K`, the limit of the diagonal action of `Γ_B`, in
cochain degrees `d + m_B - •`, in the normal form of `partialVirtualComplex_obj`. -/
@[simp]
theorem boundaryPartialComplex_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialComplex k I hJB).obj K = (limit (TopPair.diagonalChainAction
      (partialVirtualCoefficients ρ k B) ((𝒜.boundaryPairPresheaf I hJB).obj K))).extend
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- The restrictions of the boundary partial complex are induced by the restrictions of the
physical boundary pairs. -/
theorem boundaryPartialComplex_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.boundaryPartialComplex k I hJB).map h =
      (invariantChainsFunctor ρ k B _).map ((𝒜.boundaryPairPresheaf I hJB).map h) :=
  (rfl)

/-- **The inclusion of the boundary chains** `i_* : N'_IJ ⟶ R_IJ`, the map of K-presheaves of
invariant chains induced by the inclusion of the physical boundary pairs. -/
def boundaryPartialComplexInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplex k I hJB ⟶ 𝒜.partialVirtualComplex k d I hJB :=
  Functor.whiskerRight (𝒜.boundaryPairInclusion I hJB) _

/-- The inclusion of the boundary chains is induced by the inclusion of the physical boundary
pairs. -/
theorem boundaryPartialComplexInclusion_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialComplexInclusion k I hJB).app K =
      (invariantChainsFunctor ρ k B _).map ((𝒜.boundaryPairInclusion I hJB).app K) :=
  (rfl)

/-- **The absolute partial virtual complex** of an implicit atlas with boundary of virtual
dimension `d`, for `I ⊆ J ⊆ B` (Pardon, Definition 4.2.5): the mapping cone `K ↦ cone (i_*)` of the
inclusion of the boundary chains `i_* : N'_IJ ⟶ R_IJ`, with terms
`N'_IJ(K)^(q + 1) ⊕ R_IJ(K)^q = C_(d + m_B - 1 - q)(∂ₓD, ⋯) ⊕ C_(d + m_B - q)(D, ⋯)` and
differential `(a, b) ↦ (-∂a, i_* a + ∂b)`. -/
-- The body is exposed so that the values are definitionally mapping cones: the statement of
-- `partialVirtualComplexToAbsolute_app`, a map into them, typechecks only then.
@[expose]
def absolutePartialVirtualComplex (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  NatTrans.mappingConeFunctor (𝒜.boundaryPartialComplexInclusion k I hJB)

/-- The absolute partial virtual complex on a compact set `K` is the mapping cone of the inclusion
of the boundary chains on `K`. -/
@[simp]
theorem absolutePartialVirtualComplex_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialVirtualComplex k I hJB).obj K =
      CochainComplex.mappingCone ((𝒜.boundaryPartialComplexInclusion k I hJB).app K) :=
  (rfl)

/-- The restrictions of the absolute partial virtual complex are the maps of mapping cones induced
by the restrictions of the boundary and relative partial complexes, which commute with the
inclusion of the boundary chains. -/
theorem absolutePartialVirtualComplex_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.absolutePartialVirtualComplex k I hJB).map h =
      CochainComplex.mappingCone.map _ _ ((𝒜.boundaryPartialComplex k I hJB).map h)
        ((𝒜.partialVirtualComplex k d I hJB).map h)
        ((𝒜.boundaryPartialComplexInclusion k I hJB).naturality h).symm :=
  (rfl)

/-- **The restriction from the relative to the absolute partial complex** `R_IJ ⟶ cone (i_*)`
(Pardon, (4.2.6)): the inclusion of `R_IJ` in the mapping cone, the first map of the short exact
sequence `R_IJ ⟶ cone (i_*) ⟶ N'_IJ⟦1⟧` of K-presheaves
(`CategoryTheory.NatTrans.shortExact_mappingConeInrShortComplex`). -/
def partialVirtualComplexToAbsolute (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.partialVirtualComplex k d I hJB ⟶ 𝒜.absolutePartialVirtualComplex k I hJB :=
  (NatTrans.mappingConeInrShortComplex (𝒜.boundaryPartialComplexInclusion k I hJB)).f

/-- On a compact set `K`, the restriction from the relative to the absolute partial complex is the
inclusion `CochainComplex.mappingCone.inr` of `R_IJ(K)` in the mapping cone. -/
@[simp]
theorem partialVirtualComplexToAbsolute_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.partialVirtualComplexToAbsolute k I hJB).app K =
      CochainComplex.mappingCone.inr ((𝒜.boundaryPartialComplexInclusion k I hJB).app K) :=
  (rfl)

/-- If the boundary `∂X_J` of the thickening is empty, the boundary partial complex vanishes. -/
theorem isZero_boundaryPartialComplex_obj_of_boundary_eq_empty (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (hJ : 𝒜.boundary J = ∅) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    IsZero ((𝒜.boundaryPartialComplex k I hJB).obj K) := by
  have := 𝒜.isEmpty_deformationBoundary_of_boundary_eq_empty I hJB hJ
  have hP : Function.Surjective (TopPair.ofSubset
      (X := TopCat.of (𝒜.deformationBoundary I hJB)) (𝒜.boundarySupportHom I hJB K.unop)ᶜ).map :=
    fun p ↦ (this.false p).elim
  exact isZero_invariantChainsFunctor_obj_of_surjective ρ k B _ hP

/-- **For an empty boundary the relative and absolute complexes agree.** If the boundary `∂X_J` of
the thickening is empty, as for an implicit atlas without boundary, the restriction from the
relative to the absolute partial complex is an isomorphism on every compact set. -/
theorem isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (hJ : 𝒜.boundary J = ∅) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    IsIso ((𝒜.partialVirtualComplexToAbsolute k I hJB).app K) :=
  -- The cokernel `N'_IJ(K)⟦1⟧` of the restriction vanishes.
  ((NatTrans.shortExact_mappingConeInrShortComplex (𝒜.boundaryPartialComplexInclusion k I hJB)
    ).map_of_exact ((evaluation _ _).obj K)).isIso_f_iff.2
      ((shiftFunctor _ (1 : ℤ)).map_isZero
        (𝒜.isZero_boundaryPartialComplex_obj_of_boundary_eq_empty k I hJB hJ K))

/-! ### The comparison maps of the boundary partial complexes -/

/-- **The comparison of boundary partial complexes** `N'_IJ ⟶ N'_I'J'`, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`, induced on invariant chains by the comparison of the physical boundary
pairs, without weight. -/
def boundaryPartialComplexMap {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplex k I hJB ⟶ 𝒜.boundaryPartialComplex k I' (hJ'J.trans hJB) :=
  Functor.whiskerRight (𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB) _

variable {𝒜 k}

/-- The component at `K` of the comparison of boundary partial complexes is the map of invariant
chains induced by the comparison of the physical boundary pairs of `K`. -/
theorem boundaryPartialComplexMap_app {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB).app K =
      (invariantChainsFunctor ρ k B _).map ((𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB).app K) :=
  (rfl)

/-- The comparison of a boundary partial complex with itself is the identity. -/
@[simp]
theorem boundaryPartialComplexMap_self {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplexMap k subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
  rw [boundaryPartialComplexMap, boundaryPairArrow_self, Functor.whiskerRight_id']
  -- This is the identity of `boundaryPairPresheaf ⋙ invariantChainsFunctor`, which is the
  -- boundary partial complex by definition (`boundaryPartialComplex_def`).
  rfl

/-- Comparisons of boundary partial complexes compose. -/
@[reassoc (attr := simp)]
theorem boundaryPartialComplexMap_comp_boundaryPartialComplexMap {I I' I'' J J' J'' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB ≫
        𝒜.boundaryPartialComplexMap k hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
      𝒜.boundaryPartialComplexMap k (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB := by
  exact (Functor.whiskerRight_comp _ _ _).symm.trans (congrArg (Functor.whiskerRight · _)
    (boundaryPairArrow_comp_boundaryPairArrow hII' hI'J' hJ'J hI'I'' hI''J'' hJ''J' hJB))

/-- **The inclusion of the boundary chains commutes with the comparisons**: the comparison of
partial virtual complexes restricts on the chains of the physical boundary to the comparison of
boundary partial complexes. -/
@[reassoc]
theorem boundaryPartialComplexInclusion_comp_partialVirtualComplexMap {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplexInclusion k I hJB ≫ 𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB =
      𝒜.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB ≫
        𝒜.boundaryPartialComplexInclusion k I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  simp only [NatTrans.comp_app, partialVirtualComplexMap_app, boundaryPartialComplexInclusion_app,
    boundaryPartialComplexMap_app]
  -- Both sides are the images under the invariant chains `F` of the two equal composites of maps
  -- of pairs (`boundaryPairArrow_app_comp_boundaryPairInclusion_app`). They are composed at the
  -- values of `boundaryPartialComplex` and `partialVirtualComplex`, which are values of `F` only by
  -- definition, so `rw [← F.map_comp]` finds no instance of its pattern; `F.map_comp` is applied
  -- as a term on each side instead.
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  have h := congrArg F.map
    (boundaryPairArrow_app_comp_boundaryPairInclusion_app (𝒜 := 𝒜) hII' hI'J' hJ'J hJB K)
  exact (F.map_comp _ _).symm.trans (h.symm.trans (F.map_comp _ _))

/-! ### The interval arrows of the absolute partial complexes -/

section Arrows

variable (k) (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

variable (𝒜) in
/-- **The interval arrow of boundary partial complexes** `N'_IJ ⟶ N'_I'J'`, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`: the comparison of boundary partial complexes multiplied by
`|Γ_(J ∖ J')|⁻¹`, the weight of the interval arrow of the partial virtual complexes
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`). -/
def boundaryPartialComplexArrow {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplex k I hJB ⟶ 𝒜.boundaryPartialComplex k I' (hJ'J.trans hJB) :=
  (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ : k) • 𝒜.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB

variable {k}

/-- The interval arrow of boundary partial complexes is the weighted comparison. -/
theorem boundaryPartialComplexArrow_def {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB =
      (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ : k) • 𝒜.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB :=
  (rfl)

/-- The interval arrow of boundary partial complexes of an interval to itself is the identity. -/
@[simp]
theorem boundaryPartialComplexArrow_self {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplexArrow k hΓ subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
  simp [boundaryPartialComplexArrow_def]

/-- The interval arrows of boundary partial complexes compose: the comparisons compose and the
weights multiply. -/
@[reassoc (attr := simp)]
theorem boundaryPartialComplexArrow_comp_boundaryPartialComplexArrow
    {I I' I'' J J' J'' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'') (hJ''J' : J'' ⊆ J') (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB ≫
        𝒜.boundaryPartialComplexArrow k hΓ hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
      𝒜.boundaryPartialComplexArrow k hΓ (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB := by
  simp [boundaryPartialComplexArrow_def, smul_smul, ← Units.val_mul, ← mul_inv_rev,
    Finset.prod_sdiff_mul_prod_sdiff hJ'J hJ''J']

/-- **The inclusion of the boundary chains commutes with the interval arrows**, which carry the
same weight `|Γ_(J ∖ J')|⁻¹` on `N'` and on `R`. -/
@[reassoc]
theorem boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.boundaryPartialComplexInclusion k I hJB ≫
        𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB =
      𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB ≫
        𝒜.boundaryPartialComplexInclusion k I' (hJ'J.trans hJB) := by
  rw [partialVirtualComplexArrow_def, boundaryPartialComplexArrow_def, Linear.comp_smul,
    Linear.smul_comp, boundaryPartialComplexInclusion_comp_partialVirtualComplexMap]

variable (𝒜 k) in
/-- **The interval arrow of absolute partial virtual complexes** `cone (i_*)_IJ ⟶ cone (i_*)_I'J'`,
for `I ⊆ I' ⊆ J' ⊆ J ⊆ B` (Pardon, Definition 4.2.6): the map of mapping cones induced by the
interval arrows `N'_IJ ⟶ N'_I'J'` and `R_IJ ⟶ R_I'J'`, both weighted by `|Γ_(J ∖ J')|⁻¹`, which
commute with the inclusions of the boundary chains
(`boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow`). -/
def absolutePartialVirtualComplexArrow {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualComplex k I hJB ⟶
      𝒜.absolutePartialVirtualComplex k I' (hJ'J.trans hJB) where
  app K := CochainComplex.mappingCone.map _ _
    ((𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB).app K)
    ((𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB).app K)
    (NatTrans.congr_app
      (boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow hΓ hII' hI'J' hJ'J hJB) K)
  naturality K L h := by
    -- Both composites are the map of mapping cones induced by the composite squares.
    rw [absolutePartialVirtualComplex_map, absolutePartialVirtualComplex_map]
    refine (CochainComplex.mappingCone.map_comp ..).symm.trans
      (Eq.trans ?_ (CochainComplex.mappingCone.map_comp ..))
    congr 1 <;> exact NatTrans.naturality _ _

/-- On a compact set `K`, the interval arrow of absolute partial virtual complexes is the map of
mapping cones induced by the interval arrows of the boundary and relative partial complexes. -/
theorem absolutePartialVirtualComplexArrow_app {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialVirtualComplexArrow k hΓ hII' hI'J' hJ'J hJB).app K =
      CochainComplex.mappingCone.map _ _
        ((𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB).app K)
        ((𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB).app K)
        (NatTrans.congr_app
          (boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow hΓ hII' hI'J' hJ'J hJB)
          K) :=
  (rfl)

/-- **The interval arrow of an absolute partial complex to itself is the identity.** -/
@[simp]
theorem absolutePartialVirtualComplexArrow_self {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualComplexArrow k hΓ subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [absolutePartialVirtualComplexArrow_app, NatTrans.id_app]
  refine Eq.trans ?_ (CochainComplex.mappingCone.map_id _)
  congr 1 <;> simp

/-- **The interval arrows of absolute partial complexes compose**, for
`I ⊆ I' ⊆ I'' ⊆ J'' ⊆ J' ⊆ J ⊆ B`, as those of the boundary and relative partial complexes do. -/
@[reassoc (attr := simp)]
theorem absolutePartialVirtualComplexArrow_comp_absolutePartialVirtualComplexArrow
    {I I' I'' J J' J'' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'') (hJ''J' : J'' ⊆ J') (hJB : J ⊆ B) :
    𝒜.absolutePartialVirtualComplexArrow k hΓ hII' hI'J' hJ'J hJB ≫
        𝒜.absolutePartialVirtualComplexArrow k hΓ hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
      𝒜.absolutePartialVirtualComplexArrow k hΓ (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J)
        hJB := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, absolutePartialVirtualComplexArrow_app,
    absolutePartialVirtualComplexArrow_app, absolutePartialVirtualComplexArrow_app]
  refine (CochainComplex.mappingCone.map_comp ..).symm.trans ?_
  congr 1
  · exact NatTrans.congr_app (boundaryPartialComplexArrow_comp_boundaryPartialComplexArrow hΓ
      hII' hI'J' hJ'J hI'I'' hI''J'' hJ''J' hJB) K
  · exact NatTrans.congr_app (partialVirtualComplexArrow_comp_partialVirtualComplexArrow hΓ
      hII' hI'J' hJ'J hI'I'' hI''J'' hJ''J' hJB) K

/-- **The restriction from the relative to the absolute partial complexes commutes with the
interval arrows**: the inclusion `R_IJ ⟶ cone (i_*)_IJ` followed by the interval arrow of the
absolute complexes is the interval arrow of the relative complexes followed by the inclusion
`R_I'J' ⟶ cone (i_*)_I'J'`. -/
@[reassoc]
theorem partialVirtualComplexToAbsolute_comp_absolutePartialVirtualComplexArrow
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexToAbsolute k I hJB ≫
        𝒜.absolutePartialVirtualComplexArrow k hΓ hII' hI'J' hJ'J hJB =
      𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB ≫
        𝒜.partialVirtualComplexToAbsolute k I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, partialVirtualComplexToAbsolute_app,
    partialVirtualComplexToAbsolute_app, absolutePartialVirtualComplexArrow_app]
  exact CochainComplex.mappingCone.inr_desc _ _ _ _

variable (𝒜 k) in
/-- **The interval diagram of absolute partial virtual complexes** of a finite set `B` of indices
(Pardon, Definition 4.2.6): the absolute partial virtual complex `cone (i_*)_IJ` on each interval
`I ⊆ J` of subsets of `B`, and the weighted interval arrow on each inclusion of intervals
`I ⊆ I' ⊆ J' ⊆ J`. -/
-- The body is exposed so that the values are definitionally the absolute partial complexes: the
-- statement of `partialVirtualDiagramToAbsolute_app`, a map into these values, typechecks only
-- then.
@[expose]
def absolutePartialVirtualDiagram (B : Finset A) :
    IntervalDiagram (Set.Iic B)
      (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)) where
  obj x := 𝒜.absolutePartialVirtualComplex k x.unop.fst.val x.unop.snd.property
  map {x y} f := 𝒜.absolutePartialVirtualComplexArrow k hΓ
    (NonemptyInterval.le_def.1 (leOfHom f.unop)).1 y.unop.fst_le_snd
    (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 x.unop.snd.property
  map_id _ := absolutePartialVirtualComplexArrow_self hΓ _ _
  map_comp _ _ :=
    (absolutePartialVirtualComplexArrow_comp_absolutePartialVirtualComplexArrow hΓ _ _ _ _ _ _
      _).symm

/-- The value of the interval diagram of absolute partial complexes on an interval `I ⊆ J` of
subsets of `B` is the absolute partial virtual complex `cone (i_*)_IJ`. -/
@[simp]
theorem absolutePartialVirtualDiagram_obj (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.absolutePartialVirtualDiagram k hΓ B).obj x =
      𝒜.absolutePartialVirtualComplex k x.unop.fst.val x.unop.snd.property :=
  (rfl)

/-- The arrows of the interval diagram of absolute partial complexes are the weighted interval
arrows. -/
theorem absolutePartialVirtualDiagram_map (B : Finset A)
    {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ} (f : x ⟶ y) :
    (𝒜.absolutePartialVirtualDiagram k hΓ B).map f =
      𝒜.absolutePartialVirtualComplexArrow k hΓ (NonemptyInterval.le_def.1 (leOfHom f.unop)).1
        y.unop.fst_le_snd (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 x.unop.snd.property :=
  (rfl)

variable (𝒜 k) in
/-- **The restriction from the relative to the absolute partial complexes as a map of interval
diagrams** (Pardon, (4.2.6)): on each interval `I ⊆ J` of subsets of `B`, the inclusion
`R_IJ ⟶ cone (i_*)_IJ`, which commutes with the interval arrows
(`partialVirtualComplexToAbsolute_comp_absolutePartialVirtualComplexArrow`). -/
def partialVirtualDiagramToAbsolute (B : Finset A) :
    𝒜.partialVirtualDiagram k hΓ d B ⟶ 𝒜.absolutePartialVirtualDiagram k hΓ B where
  app x := 𝒜.partialVirtualComplexToAbsolute k x.unop.fst.val x.unop.snd.property
  naturality _ _ _ :=
    (partialVirtualComplexToAbsolute_comp_absolutePartialVirtualComplexArrow hΓ _ _ _ _).symm

/-- The component of the restriction from the relative to the absolute partial complexes at an
interval `I ⊆ J` is the inclusion `R_IJ ⟶ cone (i_*)_IJ`. -/
@[simp]
theorem partialVirtualDiagramToAbsolute_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.partialVirtualDiagramToAbsolute k hΓ B).app x =
      𝒜.partialVirtualComplexToAbsolute k x.unop.fst.val x.unop.snd.property :=
  (rfl)

end Arrows

variable (𝒜 k)

/-! ### Homotopy K-sheaves -/

variable {k} (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) [T2Space X] [LocallyCompactSpace X]

include hΓ in
/-- **The boundary partial complexes are homotopy K-sheaves.** For an implicit atlas with boundary
on a locally compact Hausdorff space and coefficients in a commutative ring in which the orders of
the isotropy groups are units, the boundary partial complex
`K ↦ C_(d + m_B - •)(∂ₓD, ∂ₓD ∖ Z_K; o_(E_B)^∨)^(Γ_B)` is a homotopy K-sheaf: the supports
`Z_K ∩ ∂ₓD` satisfy the hypotheses of Pardon's Lemma A.6.3, as the supports `Z_K` do. -/
theorem isHomotopyKSheaf_boundaryPartialComplex (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.boundaryPartialComplex k I hJB).IsHomotopyKSheaf :=
  isHomotopyKSheaf_supportPairPresheaf_comp_invariantChainsFunctor _ _ _ hΓ
    ((congrArg (Subtype.val ⁻¹' ·) deformationSupport_empty).trans preimage_empty)
    (fun K L _ hp ↦ (deformationSupport_union (K : Set X) L).subset hp)
    (fun K L _ hp ↦ (deformationSupport_inter (K : Set X) L).superset hp)
    (fun K ↦ (isClosed_deformationSupport K.isCompact.isClosed).preimage continuous_subtypeVal)
    (fun K S hS hSK ↦ by
      -- The image of `S` in `D_(I,J,B)` is compact and disjoint from `Z_K`.
      obtain ⟨L, hL, hSL⟩ := 𝒜.exists_mem_compactNhds_disjoint_deformationSupport K
        (hS.image continuous_subtypeVal) (disjoint_image_left.2 hSK)
      exact ⟨L, hL, disjoint_image_left.1 hSL⟩) _

include hΓ in
/-- **The absolute partial virtual complexes are homotopy K-sheaves.** For an implicit atlas with
boundary on a locally compact Hausdorff space and coefficients in a commutative ring in which the
orders of the isotropy groups are units, the absolute partial virtual complex is a homotopy
K-sheaf, as the mapping cone of a morphism of homotopy K-sheaves (Pardon, Lemma A.2.11). -/
theorem isHomotopyKSheaf_absolutePartialVirtualComplex (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) : (𝒜.absolutePartialVirtualComplex k I hJB).IsHomotopyKSheaf :=
  TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor _
    (𝒜.isHomotopyKSheaf_boundaryPartialComplex hΓ I hJB)
    (𝒜.isHomotopyKSheaf_partialVirtualComplex hΓ d I hJB)

end Complexes

end TauCeti.ImplicitAtlasWithBoundary
