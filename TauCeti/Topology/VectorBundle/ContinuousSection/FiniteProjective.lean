/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.ContinuousSection
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Bundle
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.SerreSwan
import TauCeti.Topology.VectorBundle.ModelFiber

/-!
# The sections of a vector bundle form a finitely generated projective module

Let `E` be a real or complex vector bundle with finite-dimensional model fibre `F` over a compact
normal space `B`, for instance a compact Hausdorff space. The module
`TauCeti.ContinuousSection 𝕜 F E` of its continuous sections is a finitely generated projective
module over the ring `C(B, 𝕜)` of continuous functions.

This is the part of Swan's theorem (`TauCeti.FiniteRankAtlas.serreSwanEquivalence`) which concerns
a single bundle, read for a bundle presented by a Mathlib `VectorBundle`. The two presentations are
compared by `TauCeti.ContinuousSection.equivAtlasSection`.

## Main results

* `TauCeti.ContinuousSection.finite_of_compactSpace` and
  `TauCeti.ContinuousSection.projective_of_compactSpace`: over a compact normal base the sections of
  a finite-dimensional real or complex vector bundle form a finitely generated projective module.

## References

* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, §4.
-/

public section

open Bundle Module

namespace TauCeti.ContinuousSection

variable {𝕜 B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]

section Atlas

variable [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

variable (𝕜 F E) in
private theorem exists_equiv_atlasSection :
    ∃ A : FiniteRankAtlas 𝕜 B, Nonempty (ContinuousSection 𝕜 F E ≃ₗ[C(B, 𝕜)] A.Section) := by
  obtain ⟨_, h_ind, _, _⟩ := VectorBundle.exists_modelFiber_of_continuousLinearEquiv (E := E) F
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : F ≃L[𝕜] (Fin (finrank 𝕜 F) → 𝕜))
  exact ⟨_, ⟨(modelFiberEquiv h_ind).trans (equivAtlasSection 𝕜 (finrank 𝕜 F) E)⟩⟩

end Atlas

variable [RCLike 𝕜] [CompactSpace B] [NormalSpace B] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- Over a compact normal base the continuous sections of a finite-dimensional real or complex
vector bundle form a finitely generated module over the continuous functions. -/
instance finite_of_compactSpace : Module.Finite C(B, 𝕜) (ContinuousSection 𝕜 F E) :=
  have ⟨_, ⟨e⟩⟩ := exists_equiv_atlasSection 𝕜 F E
  .equiv e.symm

/-- Over a compact normal base the continuous sections of a finite-dimensional real or complex
vector bundle form a projective module over the continuous functions. -/
instance projective_of_compactSpace : Module.Projective C(B, 𝕜) (ContinuousSection 𝕜 F E) :=
  have ⟨_, ⟨e⟩⟩ := exists_equiv_atlasSection 𝕜 F E
  .of_equiv e.symm

end TauCeti.ContinuousSection
