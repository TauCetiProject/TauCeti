/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Quadrant
public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Chart

/-!
# Local homology of deformation spaces

Let `𝒜` be an implicit atlas of virtual dimension `d` on `X`, and let `I ⊆ J ⊆ B` be finite sets
of indices. The deformation space `D_(I,J,B)` (`TauCeti.ImplicitAtlas.Core.deformationSpace`) is
locally a topological manifold with corners of dimension `d + m_B + |I|`, where
`m_B = ∑_(α ∈ B) dim E_α` (`TauCeti.ImplicitAtlas.exists_homeomorph_deformationSpace`). This file
proves that its local homology along compact sets vanishes above this dimension: for every compact
`K ⊆ D_(I,J,B)`,

`Hₖ(D_(I,J,B), D_(I,J,B) ∖ K) = 0` for `k > d + m_B + |I|`

(`TauCeti.ImplicitAtlas.isZero_localHomology_of_isCompact_deformationSpace`), with coefficients in
a module. This is Hatcher's Lemma 3.27(b) for the corner charts of `D_(I,J,B)`, an application of
`TauCeti.isZero_localHomology_of_homeomorph_quadrant`.

This is the input for bounding from below the cohomology of the partial virtual complexes of the
atlas (`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`), the invariant relative chains of the
pairs `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` placed in cochain degrees `d + m_B - •`, whose supports `Z_K`
are closed but not compact.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.2 (deformation spaces
  are topological manifolds with corners) and Appendix A.6.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, Lemma 3.27.
-/

public section

open CategoryTheory Limits Module Set Topology

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {d : ℤ} {𝒜 : ImplicitAtlas Γ E ρ T act X d}
  {I J B : Finset A} {Λ : Type u} [Ring Λ] (N : ModuleCat.{u} Λ)

/-- **Local homology of deformation spaces vanishes above their dimension** (Hatcher,
Lemma 3.27(b), for the corner charts of Pardon, Section 4.2). For finite sets of indices
`I ⊆ J ⊆ B` and a compact subset `K` of the deformation space `D_(I,J,B)`, the local homology
`Hₖ(D_(I,J,B), D_(I,J,B) ∖ K)` with coefficients in a module vanishes in every degree
`k > d + m_B + |I|`, the dimension of `D_(I,J,B)`. -/
theorem isZero_localHomology_of_isCompact_deformationSpace (hIJ : I ⊆ J) (hJB : J ⊆ B) {n : ℕ}
    (hn : (n : ℤ) = d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + I.card)
    {K : Set (𝒜.deformationSpace I hJB)} (hK : IsCompact K) {k : ℕ} (hk : n < k) :
    IsZero (localHomology N K k) := by
  refine isZero_localHomology_of_isCompact_of_forall_mem_nhds N (fun p ↦ ?_) hK hk
  obtain ⟨m, hm, U, O, hU, hpU, hO, φ, -⟩ := 𝒜.exists_homeomorph_deformationSpace hIJ hJB p
  -- Regroup the chart model `ℝ^m × (E_(B \ S) × ℝ^I)` as `(ℝ^m × E_(B \ S)) × ℝ^I`.
  let e := Homeomorph.prodAssoc (EuclideanSpace ℝ (Fin m))
    ((α : ↥(B \ positiveIndices p.val.2.1)) → E α) (↥I → ℝ)
  let ψ : U ≃ₜ ↥(e ⁻¹' O ∩ {x | ∀ i, 0 ≤ x.2 i}) := φ.trans (e.symm.subtype fun _ ↦ by
    rw [mem_inter_iff, mem_inter_iff, mem_preimage, e.apply_symm_apply]
    simp only [e, ← Homeomorph.coe_symm_toEquiv, Homeomorph.prodAssoc_toEquiv,
      Equiv.prodAssoc_symm_apply, mem_ofPred_eq])
  refine ⟨U, hU.mem_nhds hpU, fun L hL hLc k hk ↦
    isZero_localHomology_of_homeomorph_quadrant N ?_ hU (hO.preimage e.continuous) ψ hLc hL hk⟩
  rw [finrank_prod, finrank_prod, finrank_fintype_fun_eq_card] at hm
  rw [finrank_prod]
  omega

end TauCeti.ImplicitAtlas
