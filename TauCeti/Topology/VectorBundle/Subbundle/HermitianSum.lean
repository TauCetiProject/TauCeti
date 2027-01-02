/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum
public import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Splitting a bundle into a subbundle and its orthogonal complement

Let `E` be a real or complex vector bundle with fibre inner products, and let `W` be a subbundle of
`E`, given as a family of subspaces of the fibres with continuous local frames
(`TauCeti.HasLocalSubbundleFrames`). Then `W` and `Wᗮ` are vector bundles for the subspace
topologies, and `E` is isomorphic to their orthogonal direct sum `TauCeti.HermitianSum 𝕜 W Wᗮ`.
This file packages these facts as an induction principle, which the comparisons of characteristic
classes by the splitting principle use.

## Main results

* `TauCeti.HasLocalSubbundleFrames.hermitianSum_orthogonal_induction`: to prove a statement about
  `E`, regard `W` and `Wᗮ` as vector bundles and `E` as isomorphic to `W ⊕ Wᗮ`.
-/

public section

open Bundle Module

namespace TauCeti.HasLocalSubbundleFrames

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] {n : ℕ} {W : Π x, Submodule 𝕜 (E x)}

/-- **Splitting off a subbundle.** To prove a statement about a bundle `E` of rank `n + m` with a
subbundle `W` of rank `n`, regard `W` and its orthogonal complement `Wᗮ` as vector bundles with the
fibre inner products of `E`, and `E` as isomorphic to their orthogonal direct sum by a fibrewise
linear equivalence `Φ` that is continuous on total spaces. The `Fact`s are those needed to form the
projectivizations of `W`, `Wᗮ` and `W ⊕ Wᗮ`, and so their Chern classes over `ℂ` and
Stiefel–Whitney classes over `ℝ`, the last with the same model `V` as for `E`. -/
theorem hermitianSum_orthogonal_induction (hW : HasLocalSubbundleFrames F (Fin n) W) {m : ℕ}
    (hF : finrank 𝕜 F = n + m) (V : Type*) [AddCommGroup V] [Module 𝕜 V]
    [Fact (finrank 𝕜 V = finrank 𝕜 F)] {p : Prop}
    (h : ∀ [TopologicalSpace (TotalSpace (Fin n → 𝕜) fun x ↦ W x)]
      [FiberBundle (Fin n → 𝕜) fun x ↦ W x] [VectorBundle 𝕜 (Fin n → 𝕜) fun x ↦ W x]
      [ContinuousFiberNorm (Fin n → 𝕜) fun x ↦ W x]
      [TopologicalSpace (TotalSpace (Fin m → 𝕜) fun x ↦ (W x)ᗮ)]
      [FiberBundle (Fin m → 𝕜) fun x ↦ (W x)ᗮ] [VectorBundle 𝕜 (Fin m → 𝕜) fun x ↦ (W x)ᗮ]
      [ContinuousFiberNorm (Fin m → 𝕜) fun x ↦ (W x)ᗮ]
      [Fact (finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = finrank 𝕜 (Fin n → 𝕜))]
      [Fact (finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = finrank 𝕜 (Fin m → 𝕜))]
      [Fact (finrank 𝕜 V = finrank 𝕜 ((Fin n → 𝕜) × (Fin m → 𝕜)))]
      (Φ : Π x, HermitianSum 𝕜 (fun x ↦ W x) (fun x ↦ (W x)ᗮ) x ≃L[𝕜] E x),
      (Continuous fun v : TotalSpace ((Fin n → 𝕜) × (Fin m → 𝕜))
          (HermitianSum 𝕜 (fun x ↦ W x) fun x ↦ (W x)ᗮ) ↦
        TotalSpace.mk' F v.proj (Φ v.proj v.snd)) → p) : p := by
  let := subbundleTopology F (F' := Fin n → 𝕜) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → 𝕜) W
  have hWc : HasLocalSubbundleFrames F (Fin m) fun x ↦ (W x)ᗮ := by
    simpa [hF] using hW.orthogonal
  let := subbundleTopology F (F' := Fin m → 𝕜) fun x ↦ (W x)ᗮ
  let := hWc.fiberBundle
  have := hWc.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin m → 𝕜) fun x ↦ (W x)ᗮ
  have : Fact (finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = finrank 𝕜 (Fin n → 𝕜)) := ⟨by simp⟩
  have : Fact (finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = finrank 𝕜 (Fin m → 𝕜)) := ⟨by simp⟩
  have : Fact (finrank 𝕜 V = finrank 𝕜 ((Fin n → 𝕜) × (Fin m → 𝕜))) :=
    ⟨by simp [(Fact.out : finrank 𝕜 V = finrank 𝕜 F), hF]⟩
  have (x : B) : FiniteDimensional 𝕜 (E x) := VectorBundle.finiteDimensional 𝕜 F E x
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousLinearEquiv_hermitianSum_of_isCompl
    (fun x ↦ (W x).isCompl_orthogonal)
    (isEmbedding_totalSpace_subbundle F (Fin n → 𝕜) W).continuous
    (isEmbedding_totalSpace_subbundle F (Fin m → 𝕜) fun x ↦ (W x)ᗮ).continuous
  exact h Φ hΦ

end TauCeti.HasLocalSubbundleFrames
