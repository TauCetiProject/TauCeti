/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Ideals
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Recovering a continuous map from pullback

Mathlib's `WeakDual.CharacterSpace.homeoEval` recovers a compact Hausdorff space from its
algebra of continuous scalar functions. Applied to evaluation after an algebra homomorphism,
it recovers the underlying continuous map, even when the space on which we evaluate is
noncompact. In particular a coproduct with values in functions on a square determines a
continuous binary operation.
-/

public section

open WeakDual WeakDual.CharacterSpace

/-- An algebra homomorphism out of the continuous functions on a compact Hausdorff space
is pullback along a unique continuous map. No continuity or star assumption on the
homomorphism is required. -/
theorem AlgHom.existsUnique_continuousMap {X Y 𝕜 : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] [RCLike 𝕜]
    (φ : C(X, 𝕜) →ₐ[𝕜] C(Y, 𝕜)) :
    ∃! p : C(Y, X), ∀ f, φ f = f.comp p := by
  let χ := fun y : Y ↦ equivAlgHom.symm ((ContinuousMap.evalAlgHom 𝕜 𝕜 y).comp φ)
  have hχ (y : Y) (f : C(X, 𝕜)) : χ y f = φ f y := by
    simp [χ, equivAlgHom_symm_coe]
  have hc : Continuous χ := by
    rw [continuous_induced_rng]
    refine continuous_of_continuous_eval fun f ↦ ?_
    exact (φ f).continuous.congr fun y ↦ (hχ y f).symm
  let p : C(Y, X) := (homeoEval X 𝕜).symm.toContinuousMap.comp ⟨χ, hc⟩
  have hp (y : Y) : homeoEval X 𝕜 (p y) = χ y := (homeoEval X 𝕜).apply_symm_apply _
  refine ⟨p, fun f ↦ ?_, fun q hq ↦ ?_⟩
  · ext y
    rw [ContinuousMap.comp_apply, ← homeoEval_apply (p y) f, hp, hχ]
  · ext y
    apply (homeoEval X 𝕜).injective
    rw [hp]
    exact CharacterSpace.ext fun f ↦ by simp [hχ, hq]
