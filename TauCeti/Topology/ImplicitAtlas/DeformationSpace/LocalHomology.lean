/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Closed
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Quadrant
public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Chart

/-!
# Local homology of deformation spaces

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) of virtual
dimension `d` on `X`, and let `I ⊆ J ⊆ B` be finite sets of indices. The deformation space
`D_(I,J,B)` (`TauCeti.ImplicitAtlas.Core.deformationSpace`) is locally a topological manifold with
corners of dimension `d + m_B + |I|`, where `m_B = ∑_(α ∈ B) dim E_α`
(`TauCeti.ImplicitAtlasWithBoundary.exists_homeomorph_deformationSpace`); near the boundary `∂X_J`
the normal coordinate of the half-space is one more corner coordinate. This file proves that its
local homology along compact sets vanishes above this dimension: for every compact
`K ⊆ D_(I,J,B)`,

`Hₖ(D_(I,J,B), D_(I,J,B) ∖ K) = 0` for `k > d + m_B + |I|`

(`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_of_isCompact_deformationSpace`), with
coefficients in a module. This is Hatcher's Lemma 3.27(b) for the corner charts of `D_(I,J,B)`, an
application of `TauCeti.isZero_localHomology_of_homeomorph_quadrant` and, near the boundary, of
`TauCeti.isZero_localHomology_of_homeomorph_prod_nnreal_quadrant`.

Along closed subsets `Z ⊆ D_(I,J,B)`, compact or not, local homology vanishes two degrees above
the dimension: `Hₖ(D_(I,J,B), D_(I,J,B) ∖ Z) = 0` for `k > d + m_B + |I| + 1`
(`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_of_isClosed_deformationSpace`), by
`TauCeti.isZero_localHomology_of_isClosed`; when `d + m_B + |I|` is negative, `D_(I,J,B)` is
empty (`TauCeti.ImplicitAtlasWithBoundary.isEmpty_deformationSpace_of_neg`). For an implicit atlas
without boundary, the case of empty boundary, this is
`TauCeti.ImplicitAtlas.isZero_localHomology_of_isClosed_deformationSpace`; it applies in
particular to the boundary atlas. This is the input for bounding from below the cohomology of the
partial virtual complexes of the atlas (`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`), the
invariant relative chains of the pairs `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` placed in cochain degrees
`d + m_B - •`, whose supports `Z_K` are closed but in general not compact.

Both bounds are stated for all finite sets `I`, not only `I ⊆ J`: indices of `I` outside `J` do
not change the deformation space.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.2 (deformation spaces
  are topological manifolds with corners) and Appendix A.6.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, Lemma 3.27.
-/

public section

open CategoryTheory Limits Module Set Topology

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas (positiveIndices)

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {I J B : Finset A} {Λ : Type u} [Ring Λ] (N : ModuleCat.{u} Λ)

/-- **Local homology of deformation spaces vanishes above their dimension** (Hatcher,
Lemma 3.27(b), for the corner charts of Pardon, Section 4.2). For an implicit atlas with boundary,
finite sets of indices `I` and `J ⊆ B` and a compact subset `K` of the deformation space
`D_(I,J,B)`, the local homology `Hₖ(D_(I,J,B), D_(I,J,B) ∖ K)` with coefficients in a module
vanishes in every degree `k > n`, for any `n ≥ d + m_B + |I|`. Near the boundary `∂X_J` the normal
coordinate of the half-space model is one more corner coordinate of `D_(I,J,B)`. -/
theorem isZero_localHomology_of_isCompact_deformationSpace (hJB : J ⊆ B) {n : ℕ}
    (hn : d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + I.card ≤ n)
    {K : Set (𝒜.deformationSpace I hJB)} (hK : IsCompact K) {k : ℕ} (hk : n < k) :
    IsZero (localHomology N K k) := by
  have hI := Finset.card_le_card (Finset.inter_subset_left (s₁ := I) (s₂ := J))
  revert K
  rw [← ImplicitAtlas.Core.deformationSpace_inter_left]
  intro K hK
  refine isZero_localHomology_of_isCompact_of_forall_mem_nhds N (fun p ↦ ?_) hK hk
  rcases exists_homeomorph_deformationSpace Finset.inter_subset_right hJB p with
    ⟨m, ⟨hm, U, O, hU, hpU, hO, φ, -⟩ | ⟨hm, U, O, hU, hpU, hO, φ, -⟩⟩
  · -- Regroup the chart model `ℝ^m × (E_(B \ S) × ℝ^(I ∩ J))` as `(ℝ^m × E_(B \ S)) × ℝ^(I ∩ J)`.
    let e := Homeomorph.prodAssoc (EuclideanSpace ℝ (Fin m))
      ((α : ↥(B \ positiveIndices p.val.2.1)) → E α) (↥(I ∩ J) → ℝ)
    let ψ : U ≃ₜ ↥(e ⁻¹' O ∩ {x | ∀ i, 0 ≤ x.2 i}) := φ.trans (e.symm.subtype fun _ ↦ by
      rw [mem_inter_iff, mem_inter_iff, mem_preimage, e.apply_symm_apply]
      simp only [e, ← Homeomorph.coe_symm_toEquiv, Homeomorph.prodAssoc_toEquiv,
        Equiv.prodAssoc_symm_apply, mem_ofPred_eq])
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin m) ×
        ((α : ↥(B \ positiveIndices p.val.2.1)) → E α)) + Fintype.card ↥(I ∩ J) ≤ n := by
      rw [finrank_prod, finrank_prod, finrank_fintype_fun_eq_card] at hm
      rw [finrank_prod]
      lia
    exact ⟨U, hU.mem_nhds hpU, fun L hL hLc k hk ↦ isZero_localHomology_of_homeomorph_quadrant N
      rfl hU (hO.preimage e.continuous) ψ hLc hL (hdim.trans_lt hk)⟩
  · -- The half-line factor of the model `(ℝ^m × ℝ≥0) × E_(B \ S) × ℝ^(I ∩ J)` is one more corner
    -- coordinate.
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 +
        finrank ℝ ((α : ↥(B \ positiveIndices p.val.2.1)) → E α) + Fintype.card ↥(I ∩ J) ≤ n := by
      rw [finrank_prod, finrank_prod, finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin]
        at hm
      rw [finrank_euclideanSpace_fin]
      lia
    exact ⟨U, hU.mem_nhds hpU, fun L hL hLc k hk ↦
      isZero_localHomology_of_homeomorph_prod_nnreal_quadrant N rfl hU hO φ hLc hL
        (hdim.trans_lt hk)⟩

/-- **Local homology of deformation spaces along closed sets vanishes two degrees above their
dimension.** For an implicit atlas with boundary, finite sets of indices `I` and `J ⊆ B` and a
closed subset `Z` of the deformation space `D_(I,J,B)`, compact or not, the local homology
`Hₖ(D_(I,J,B), D_(I,J,B) ∖ Z)` with coefficients in a module vanishes in every degree
`k > d + m_B + |I| + 1`. The supports `Z_K` of the partial virtual complexes are such closed,
noncompact sets. -/
theorem isZero_localHomology_of_isClosed_deformationSpace (hJB : J ⊆ B)
    {Z : Set (𝒜.deformationSpace I hJB)} (hZ : IsClosed Z) {k : ℕ}
    (hk : d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + I.card + 1 < k) :
    IsZero (localHomology N Z k) := by
  rcases lt_or_ge (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + I.card) 0 with h | h
  · have := isEmpty_deformationSpace_of_neg (𝒜 := 𝒜) hJB h
    rw [Subsingleton.elim Z ∅]
    exact isZero_localHomology_empty N k
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    exact isZero_localHomology_of_isClosed N
      (fun _ hK _ ↦ isZero_localHomology_of_isCompact_deformationSpace N hJB hn.le hK) hZ (by lia)

end TauCeti.ImplicitAtlasWithBoundary

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {d : ℤ} {𝒜 : ImplicitAtlas Γ E ρ T act X d}
  {I J B : Finset A} {Λ : Type u} [Ring Λ] (N : ModuleCat.{u} Λ)

/-- **Local homology of deformation spaces along closed sets vanishes two degrees above their
dimension**: for a closed subset `Z` of `D_(I,J,B)`, `Hₖ(D_(I,J,B), D_(I,J,B) ∖ Z)` vanishes for
`k > d + m_B + |I| + 1`. This is the case of an implicit atlas with empty boundary of
`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_of_isClosed_deformationSpace`. -/
theorem isZero_localHomology_of_isClosed_deformationSpace (hJB : J ⊆ B)
    {Z : Set (𝒜.deformationSpace I hJB)} (hZ : IsClosed Z) {k : ℕ}
    (hk : d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + I.card + 1 < k) :
    IsZero (localHomology N Z k) := by
  have h : ∀ Z : Set (𝒜.toImplicitAtlasWithBoundary.deformationSpace I hJB), IsClosed Z →
      IsZero (localHomology N Z k) := fun _ hZ ↦
    ImplicitAtlasWithBoundary.isZero_localHomology_of_isClosed_deformationSpace N hJB hZ hk
  rw [toCore_toImplicitAtlasWithBoundary] at h
  exact h Z hZ

end TauCeti.ImplicitAtlas
