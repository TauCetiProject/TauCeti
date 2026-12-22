/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.LocalHomology
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
public import TauCeti.Topology.Sheaves.KSheaf.StalkwiseVanishing
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# The uniform lower bound of the partial virtual complexes

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) of virtual
dimension `d` on a Hausdorff space `X`, let `I` and `J ⊆ B` be finite sets of indices, and let `k`
be a commutative ring in which the orders of the isotropy groups are units. The (relative) partial
virtual complex `R_IJ` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`) is the K-presheaf of
cochain complexes

`K ↦ C_(d + m_B - •)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`,

and the absolute partial virtual complex
(`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex`) is the mapping cone of the
inclusion `N'_IJ ⟶ R_IJ` of the invariant chains
`N'_IJ(K) = C_(d + m_B - •)(∂ₓD, ∂ₓD ∖ Z_K; o_(E_B)^∨)^(Γ_B)` on the physical boundary `∂ₓD` of
`D_(I,J,B)` (`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplex`).

This file proves the weak lower bound in Pardon's partial purity (Pardon, Section 4.3), for both:
the cohomology of `R_IJ(K)` and of the absolute complex on `K` vanishes in every degree
`≤ -|I| - 2`, for every compact `K ⊆ X`
(`TauCeti.ImplicitAtlasWithBoundary.exactAt_partialVirtualComplex_obj`,
`TauCeti.ImplicitAtlasWithBoundary.exactAt_absolutePartialVirtualComplex_obj`). The bounds are
uniform in `K`, so the cohomology of both complexes is locally bounded below
(`TauCeti.ImplicitAtlasWithBoundary.locallyBoundedBelow_partialVirtualComplex`,
`TauCeti.ImplicitAtlasWithBoundary.locallyBoundedBelow_absolutePartialVirtualComplex`), one of the
conditions of a pure homotopy K-sheaf (`TopCat.KPresheaf.IsPure`) and the hypothesis under which
quasi-isomorphisms of homotopy K-sheaves are detected on stalks
(`TopCat.KPresheaf.quasiIso_app_of_forall_quasiIso_app_singleton`). An implicit atlas without
boundary is the case of empty boundary (`TauCeti.ImplicitAtlas.toImplicitAtlasWithBoundary`), whose
absolute and relative complexes agree.

The bounds come from the manifold structure of the deformation spaces alone, not from any duality
theorem. The argument has three steps.

* **Invariants.** Averaging over `Γ_B` makes the invariant chains along supports `Z_K` a retract
  of all relative chains along `Z_K` (`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`),
  so their cohomology in degree `n - q` vanishes whenever the local homology
  `H_q(Y, Y ∖ Z_K; o_(E_B)^∨)` does
  (`TauCeti.ImplicitAtlas.exactAt_supportPairPresheaf_comp_invariantChainsFunctor_obj`).
* **Local homology along the supports.** The deformation space `D_(I,J,B)` is locally a manifold
  with corners of dimension at most `d + m_B + |I|`, and the support `Z_K` is closed in it, though
  in general not compact. So `H_q(D_(I,J,B), D_(I,J,B) ∖ Z_K)` vanishes for `q > d + m_B + |I| + 1`
  (`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_of_isClosed_deformationSpace`). In
  cochain degree `i = d + m_B - q` this is `i < -|I| - 1`. The physical boundary `∂ₓD` is the
  deformation space of the boundary atlas, of virtual dimension `d - 1`, so there the bound is one
  lower (`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_boundarySupportHom`), and
  `N'_IJ(K)` is exact in every degree `≤ -|I| - 1`
  (`TauCeti.ImplicitAtlasWithBoundary.exactAt_boundaryPartialComplex_obj`).
* **The cone.** The mapping cone of `N'_IJ(K) ⟶ R_IJ(K)` is exact in degree `i` when `R_IJ(K)` is
  exact in degree `i` and `N'_IJ(K)` in degree `i + 1` (`CochainComplex.exactAt_mappingCone`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.3 (partial purity) and
  Definition A.5.1 (pure homotopy K-sheaves).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology Module Set

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]
  {k : Type u} [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-! ### Invariant chains along an equivariant family of supports -/

section SupportPairs

variable {B : Finset A} (Y : Type u) [TopologicalSpace Y] [MulAction ((α : B) → Γ α) Y]
  [ContinuousConstSMul ((α : B) → Γ α) Y] (Z : Compacts (TopCat.of X) →o Set Y)
  (hZ : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ)

variable (ρ) in
omit [DecidableEq A] in
include hΓ in
/-- **The invariant chains along the supports are exact where local homology vanishes.** When the
orders of the isotropy groups are units of `k`, the invariant chains
`C_(n - •)(Y, Y ∖ Z_K; o_(E_B)^∨)^(Γ_B)` are exact in cochain degree `i` as soon as the local
homology `H_q(Y, Y ∖ Z_K; o_(E_B)^∨)` vanishes for the chain degree `q = n - i`: they are a retract
of all relative chains along `Z_K`. In degrees `i > n` the hypothesis is vacuous, so the complex
is exact there. -/
theorem exactAt_supportPairPresheaf_comp_invariantChainsFunctor_obj (n : ℤ)
    (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℤ}
    (h : ∀ q : ℕ, n - q = i →
      IsZero (localHomology ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
        (Z K.unop) q)) :
    ((supportPairPresheaf Y Z hZ ⋙ invariantChainsFunctor ρ k B n).obj K).ExactAt i := by
  -- The homology of the invariant chains is a retract of the homology of all relative chains.
  let r := ((supportPairInvariantChainsRetract ρ Y Z hZ hΓ n).map ((evaluation _ _).obj K)).map
    (HomologicalComplex.homologyFunctor _ _ i)
  suffices hL : ((localChainKPresheaf ((partialVirtualCoefficients ρ k B).obj
      (SingleObj.star _)) Z n).obj K).ExactAt i by
    rw [HomologicalComplex.exactAt_iff_isZero_homology] at hL ⊢
    exact IsZero.of_mono r.i hL
  rw [localChainKPresheaf_obj]
  exact (localChainComplex_extend_exactAt_iff _ _ _ _).2 h

end SupportPairs

end TauCeti.ImplicitAtlas

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-! ### Local homology of the physical boundary along the supports -/

/-- **Local homology of the physical boundary along the supports vanishes above its dimension.**
For an implicit atlas with boundary, finite sets of indices `I` and `J ⊆ B` and a compact set
`K ⊆ X`, the local homology `Hₖ(∂ₓD, ∂ₓD ∖ Z_K)` of the physical boundary `∂ₓD` of `D_(I,J,B)`
along the support `Z_K ∩ ∂ₓD`, with coefficients in a module, vanishes in every degree
`k > d + m_B + |I|`. The physical boundary is the deformation space of the boundary atlas, of
virtual dimension `d - 1` (`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryInclusion`), and
the support is closed in it. -/
theorem isZero_localHomology_boundarySupportHom [T2Space X] {Λ : Type u} [Ring Λ]
    (N : ModuleCat.{u} Λ) (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) {k : ℕ}
    (hk : d + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ) + I.card < k) :
    IsZero (localHomology N (𝒜.boundarySupportHom I hJB K) k) := by
  -- The inclusion of the deformation space of the boundary atlas, onto the physical boundary.
  have hr : ∀ q, q ∈ range (𝒜.deformationBoundaryInclusion I hJB) ↔
      q ∈ 𝒜.deformationBoundary I hJB := fun q ↦ by
    rw [𝒜.range_deformationBoundaryInclusion I hJB, SetLike.mem_coe]
  let j : C(𝒜.boundaryAtlas.deformationSpace I hJB, 𝒜.deformationBoundary I hJB) :=
    ⟨fun p ↦ ⟨𝒜.deformationBoundaryInclusion I hJB p, (hr _).1 (mem_range_self p)⟩,
      (𝒜.continuous_deformationBoundaryInclusion I hJB).subtype_mk _⟩
  have hsurj : Function.Surjective j := fun q ↦ by
    obtain ⟨p, hp⟩ := (hr q.val).2 q.property
    exact ⟨p, Subtype.ext hp⟩
  have hj : IsOpenEmbedding j :=
    ((𝒜.isClosedEmbedding_deformationBoundaryInclusion I hJB).isEmbedding.codRestrict _
      fun p ↦ (hr _).1 (mem_range_self p)).isOpenEmbedding_of_surjective hsurj
  have hZ : IsClosed (𝒜.boundarySupportHom I hJB K) := by
    rw [boundarySupportHom_apply]
    exact (𝒜.isClosed_deformationSupport K.isCompact.isClosed).preimage continuous_subtypeVal
  refine (isZero_localHomology_iff_of_isOpenEmbedding N j hj rfl hZ
    (fun q _ ↦ hsurj q) k).1 ?_
  exact ImplicitAtlas.isZero_localHomology_of_isClosed_deformationSpace (𝒜 := 𝒜.boundaryAtlas) N
    hJB (hZ.preimage j.continuous) (by lia)

/-! ### The lower bounds of the partial virtual complexes -/

variable {k : Type u} [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

include hΓ in
/-- **The partial virtual complexes are bounded below, uniformly** (Pardon, Section 4.3, the weak
lower bound). For an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space and
coefficients in a commutative ring in which the orders of the isotropy groups are units, the
cohomology of the (relative) partial virtual complex
`R_IJ(K) = C_(d + m_B - •)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)` vanishes in every degree
`i ≤ -|I| - 2`, for every compact `K ⊆ X`. An implicit atlas without boundary is the case of empty
boundary (`TauCeti.ImplicitAtlas.toImplicitAtlasWithBoundary`). -/
theorem exactAt_partialVirtualComplex_obj [T2Space X] (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℤ} (hi : i ≤ -(I.card : ℤ) - 2) :
    ((𝒜.partialVirtualComplex k d I hJB).obj K).ExactAt i :=
  exactAt_supportPairPresheaf_comp_invariantChainsFunctor_obj ρ hΓ _ _ _ _ K fun _ _ ↦
    isZero_localHomology_of_isClosed_deformationSpace _ hJB
      (𝒜.isClosed_deformationSupport K.unop.isCompact.isClosed) (by lia)

include hΓ in
/-- **The cohomology of the partial virtual complexes is locally bounded below.** For an implicit
atlas with boundary on a Hausdorff space and coefficients in a commutative ring in which the orders
of the isotropy groups are units, the partial virtual complex `R_IJ` has cohomology vanishing in
degrees `≤ -|I| - 2` on every compact set
(`TauCeti.ImplicitAtlasWithBoundary.exactAt_partialVirtualComplex_obj`), so it is locally bounded
below. -/
theorem locallyBoundedBelow_partialVirtualComplex [T2Space X] (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) : (𝒜.partialVirtualComplex k d I hJB).LocallyBoundedBelow :=
  TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦ ⟨univ, Filter.univ_mem, -(I.card : ℤ) - 2,
    fun K _ _ hi ↦ 𝒜.exactAt_partialVirtualComplex_obj hΓ I hJB (op K) hi⟩

include hΓ in
/-- **The boundary partial complexes are bounded below, uniformly.** For an implicit atlas with
boundary on a Hausdorff space and coefficients in a commutative ring in which the orders of the
isotropy groups are units, the cohomology of the boundary partial complex
`N'_IJ(K) = C_(d + m_B - •)(∂ₓD, ∂ₓD ∖ Z_K; o_(E_B)^∨)^(Γ_B)` vanishes in every degree
`i ≤ -|I| - 1`, for every compact `K ⊆ X`: the physical boundary `∂ₓD` has one dimension less than
`D_(I,J,B)`. -/
theorem exactAt_boundaryPartialComplex_obj [T2Space X] (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℤ} (hi : i ≤ -(I.card : ℤ) - 1) :
    ((𝒜.boundaryPartialComplex k I hJB).obj K).ExactAt i :=
  exactAt_supportPairPresheaf_comp_invariantChainsFunctor_obj ρ hΓ _ _ _ _ K fun _ _ ↦
    𝒜.isZero_localHomology_boundarySupportHom _ I hJB K.unop (by lia)

include hΓ in
/-- **The absolute partial virtual complexes are bounded below, uniformly** (Pardon, Section 4.3,
the weak lower bound for the absolute complexes). For an implicit atlas with boundary on a
Hausdorff space and coefficients in a commutative ring in which the orders of the isotropy groups
are units, the cohomology of the absolute partial virtual complex, the mapping cone of the
inclusion `N'_IJ ⟶ R_IJ` of the boundary chains, vanishes in every degree `i ≤ -|I| - 2`, for
every compact `K ⊆ X`: there `R_IJ(K)` is exact in degree `i` and `N'_IJ(K)` in degree `i + 1`. -/
theorem exactAt_absolutePartialVirtualComplex_obj [T2Space X] (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℤ} (hi : i ≤ -(I.card : ℤ) - 2) :
    ((𝒜.absolutePartialVirtualComplex k I hJB).obj K).ExactAt i := by
  rw [absolutePartialVirtualComplex_obj]
  exact CochainComplex.exactAt_mappingCone _ rfl
    (𝒜.exactAt_partialVirtualComplex_obj hΓ I hJB K hi)
    (𝒜.exactAt_boundaryPartialComplex_obj hΓ I hJB K (by lia))

include hΓ in
/-- **The cohomology of the absolute partial virtual complexes is locally bounded below.** For an
implicit atlas with boundary on a Hausdorff space and coefficients in a commutative ring in which
the orders of the isotropy groups are units, the absolute partial virtual complex has cohomology
vanishing in degrees `≤ -|I| - 2` on every compact set
(`TauCeti.ImplicitAtlasWithBoundary.exactAt_absolutePartialVirtualComplex_obj`), so it is locally
bounded below. -/
theorem locallyBoundedBelow_absolutePartialVirtualComplex [T2Space X] (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.absolutePartialVirtualComplex k I hJB).LocallyBoundedBelow :=
  TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦ ⟨univ, Filter.univ_mem, -(I.card : ℤ) - 2,
    fun K _ _ hi ↦ 𝒜.exactAt_absolutePartialVirtualComplex_obj hΓ I hJB (op K) hi⟩

end TauCeti.ImplicitAtlasWithBoundary
