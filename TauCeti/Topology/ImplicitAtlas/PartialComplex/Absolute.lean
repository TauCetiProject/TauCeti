/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
public import TauCeti.Topology.Sheaves.KSheaf.ShortExact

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

* **The physical boundary** (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundary`). The points
  `(e, t, x)` of `D` with `x ∈ ∂X_J` form a closed (`isClosed_deformationBoundary`) subset
  `∂ₓD ⊆ D` invariant under `Γ_B`, since the boundaries `∂X_J` are invariant. For an atlas whose
  boundary `∂X_J` is empty, `∂ₓD` is empty (`isEmpty_deformationBoundary`).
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
  vanishes and the restriction is an isomorphism (`isIso_partialVirtualComplexToAbsolute_app`):
  for an atlas without boundary the relative and absolute complexes agree.
* **Homotopy K-sheaves.** When the orders of the isotropy groups are units of `k` and `X` is locally
  compact Hausdorff, the boundary complexes are homotopy K-sheaves
  (`isHomotopyKSheaf_boundaryPartialComplex`), by the argument for the relative complexes applied to
  the supports `Z_K ∩ ∂ₓD`
  (`TauCeti.ImplicitAtlas.isHomotopyKSheaf_supportPairPresheaf_comp_invariantChainsFunctor`),
  and so are the absolute complexes, as mapping cones of homotopy K-sheaves
  (`isHomotopyKSheaf_absolutePartialVirtualComplex`). This is the part of Pardon's partial purity
  (Pardon, Section 4.3) that holds without orientation hypotheses.

The interval arrows of the absolute complexes, the identification of `∂ₓD` with the deformation
space of the boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`), and the purity of
the absolute complexes of a locally orientable atlas are not treated here.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1 (deformation
  spaces and their physical boundary), Definition 4.2.5 (the relative and absolute partial
  complexes), equation (4.2.6) (the restriction from the relative to the absolute complex) and
  Section 4.3 (partial purity).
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

/-! ### The physical boundary of a deformation space -/

/-- **The physical boundary** `∂ₓD ⊆ D_(I,J,B)` of a deformation space of an implicit atlas with
boundary (Pardon, Definition 4.2.1): the points `(e, t, x)` with `x` on the boundary `∂X_J` of the
thickening, a subset invariant under `Γ_B`, since `∂X_J` is invariant under `Γ_J`. -/
def deformationBoundary (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    SubMulAction ((α : B) → Γ α) (𝒜.deformationSpace I hJB) where
  carrier := (fun p ↦ p.val.2.2) ⁻¹' 𝒜.boundary J
  smul_mem' g p hp := by
    rw [mem_preimage, deformationSpace_smul_def, val_deformationAction_apply]
    exact 𝒜.act_mem_boundary J _ _ hp

variable {𝒜} in
/-- A point `(e, t, x)` of `D_(I,J,B)` lies on its physical boundary exactly when `x ∈ ∂X_J`. -/
@[simp]
theorem mem_deformationBoundary {I J B : Finset A} {hJB : J ⊆ B} {p : 𝒜.deformationSpace I hJB} :
    p ∈ 𝒜.deformationBoundary I hJB ↔ p.val.2.2 ∈ 𝒜.boundary J :=
  Iff.rfl

/-- The physical boundary `∂ₓD` is closed in `D_(I,J,B)`, as the preimage of the closed boundary
`∂X_J` under the projection to `X_J`. -/
theorem isClosed_deformationBoundary (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    IsClosed (𝒜.deformationBoundary I hJB : Set (𝒜.deformationSpace I hJB)) :=
  (𝒜.isClosed_boundary J).preimage
    (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))

/-- If the boundary `∂X_J` of the thickening is empty, as for an implicit atlas without boundary,
the physical boundary of `D_(I,J,B)` is empty. -/
theorem isEmpty_deformationBoundary (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (hJ : 𝒜.boundary J = ∅) : IsEmpty (𝒜.deformationBoundary I hJB) :=
  ⟨fun p ↦ by simpa [hJ] using (mem_deformationBoundary (𝒜 := 𝒜)).1 p.property⟩

/-! ### The pairs on the physical boundary -/

/-- The support `Z_K ∩ ∂ₓD ⊆ ∂ₓD` of a compact set `K ⊆ X` on the physical boundary, as a monotone
function of `K`. -/
-- The body is exposed so that membership in it reads as membership of the underlying point in
-- `Z_K`, in the statement of `boundaryPairPresheaf`.
@[expose]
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
theorem isZero_boundaryPartialComplex_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (hJ : 𝒜.boundary J = ∅) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    IsZero ((𝒜.boundaryPartialComplex k I hJB).obj K) := by
  have := 𝒜.isEmpty_deformationBoundary I hJB hJ
  have hP : Function.Surjective (TopPair.ofSubset
      (X := TopCat.of (𝒜.deformationBoundary I hJB)) (𝒜.boundarySupportHom I hJB K.unop)ᶜ).map :=
    fun p ↦ (this.false p).elim
  exact isZero_invariantChainsFunctor_obj_of_surjective ρ k B _ hP

/-- **For an empty boundary the relative and absolute complexes agree.** If the boundary `∂X_J` of
the thickening is empty, as for an implicit atlas without boundary, the restriction from the
relative to the absolute partial complex is an isomorphism on every compact set. -/
theorem isIso_partialVirtualComplexToAbsolute_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (hJ : 𝒜.boundary J = ∅) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    IsIso ((𝒜.partialVirtualComplexToAbsolute k I hJB).app K) :=
  -- The cokernel `N'_IJ(K)⟦1⟧` of the restriction vanishes.
  ((NatTrans.shortExact_mappingConeInrShortComplex (𝒜.boundaryPartialComplexInclusion k I hJB)
    ).map_of_exact ((evaluation _ _).obj K)).isIso_f_iff.2
      ((shiftFunctor _ (1 : ℤ)).map_isZero (𝒜.isZero_boundaryPartialComplex_obj k I hJB hJ K))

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
