/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.LocalHomology
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
public import TauCeti.Topology.Sheaves.KSheaf.StalkwiseVanishing

/-!
# The uniform lower bound of the partial virtual complexes

Let `𝒜` be an implicit atlas of virtual dimension `d` on a Hausdorff space `X`, let `I` and
`J ⊆ B` be finite sets of indices, and let `k` be a commutative ring in which the orders of the
isotropy groups are units. The partial virtual complex `R_IJ`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`) is the K-presheaf of cochain complexes

`K ↦ C_(d + m_B - •)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`.

This file proves the weak lower bound in Pardon's partial purity (Pardon, Section 4.3): the
cohomology of `R_IJ(K)` vanishes in every degree `≤ -|I| - 2`, for every compact `K ⊆ X`
(`TauCeti.ImplicitAtlas.exactAt_partialVirtualComplex_obj`). The bound is uniform in `K`, so the
cohomology of `R_IJ` is locally bounded below
(`TauCeti.ImplicitAtlas.locallyBoundedBelow_partialVirtualComplex`), one of the conditions of a
pure homotopy K-sheaf (`TopCat.KPresheaf.IsPure`) and the hypothesis under which quasi-isomorphisms
of homotopy K-sheaves are detected on stalks
(`TopCat.KPresheaf.quasiIso_app_of_forall_quasiIso_app_singleton`).

The bound comes from the manifold structure of the deformation spaces alone, not from any duality
theorem. The argument has two steps.

* **Invariants.** Averaging over `Γ_B` makes the invariant chains along supports `Z_K` a retract
  of all relative chains along `Z_K` (`TauCeti.ImplicitAtlas.supportPairInvariantChainsRetract`),
  so their cohomology in degree `n - q` vanishes whenever the local homology
  `H_q(Y, Y ∖ Z_K; o_(E_B)^∨)` does
  (`TauCeti.ImplicitAtlas.exactAt_supportPairPresheaf_comp_invariantChainsFunctor_obj`).
* **Local homology along the supports.** The deformation space `D_(I,J,B)` is locally a manifold
  with corners of dimension at most `d + m_B + |I|`, and the support `Z_K` is closed in it, though
  in general not compact. So `H_q(D_(I,J,B), D_(I,J,B) ∖ Z_K)` vanishes for `q > d + m_B + |I| + 1`
  (`TauCeti.ImplicitAtlas.isZero_localHomology_of_isClosed_deformationSpace`). In cochain degree
  `i = d + m_B - q` this is `i < -|I| - 1`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.3 (partial purity) and
  Definition A.5.1 (pure homotopy K-sheaves).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Module Set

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
of all relative chains along `Z_K`. In degrees `i > n` they vanish. -/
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
    exact (IsZero.iff_id_eq_zero _).2
      (r.retract.symm.trans (by rw [hL.eq_of_src r.r 0, comp_zero]))
  rw [localChainKPresheaf_obj]
  by_cases hq : ∃ q : ℕ, n - q = i
  · obtain ⟨q, rfl⟩ := hq
    rw [HomologicalComplex.extend_exactAt_iff _ _ (j := q) (j' := n - q) rfl,
      HomologicalComplex.exactAt_iff_isZero_homology]
    exact h q rfl
  · exact HomologicalComplex.extend_exactAt _ _ _ fun q hq' ↦ hq ⟨q, hq'⟩

end SupportPairs

/-! ### The lower bound of the partial virtual complexes -/

variable {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)

include hΓ in
/-- **The partial virtual complexes are bounded below, uniformly** (Pardon, Section 4.3, the weak
lower bound). For an implicit atlas of virtual dimension `d` on a Hausdorff space and
coefficients in a commutative ring in which the orders of the isotropy groups are units, the
cohomology of the partial virtual complex
`R_IJ(K) = C_(d + m_B - •)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)` vanishes in every degree
`i ≤ -|I| - 2`, for every compact `K ⊆ X`. -/
theorem exactAt_partialVirtualComplex_obj [T2Space X] (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) {i : ℤ} (hi : i ≤ -(I.card : ℤ) - 2) :
    ((𝒜.partialVirtualComplex k d I hJB).obj K).ExactAt i :=
  exactAt_supportPairPresheaf_comp_invariantChainsFunctor_obj ρ hΓ _ _ _ _ K fun _ _ ↦
    isZero_localHomology_of_isClosed_deformationSpace _ hJB
      (𝒜.isClosed_deformationSupport K.unop.isCompact.isClosed) (by lia)

include hΓ in
/-- **The cohomology of the partial virtual complexes is locally bounded below.** For an implicit
atlas on a Hausdorff space and coefficients in a commutative ring in which the orders of the
isotropy groups are units, the partial virtual complex `R_IJ` has cohomology vanishing in degrees
`≤ -|I| - 2` on every compact set (`TauCeti.ImplicitAtlas.exactAt_partialVirtualComplex_obj`), so
it is locally bounded below. -/
theorem locallyBoundedBelow_partialVirtualComplex [T2Space X] (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) : (𝒜.partialVirtualComplex k d I hJB).LocallyBoundedBelow :=
  TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦ ⟨univ, Filter.univ_mem, -(I.card : ℤ) - 2,
    fun K _ _ hi ↦ 𝒜.exactAt_partialVirtualComplex_obj hΓ I hJB (op K) hi⟩

end TauCeti.ImplicitAtlas
