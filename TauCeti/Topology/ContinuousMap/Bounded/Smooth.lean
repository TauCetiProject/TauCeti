/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Bounded.ZeroAtInfty
public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives

/-!
# Smooth bounded functions with bounded derivatives

The smooth functions with globally bounded derivatives of each order form a vector subspace
`TauCeti.smoothBoundedDerivatives` of `E → F`, and hence a vector subspace of bounded uniformly
continuous functions. Each derivative has its own bound; no common bound
across orders is required. This is the natural smooth test space for graph approximation of
diffusion generators in supremum norm, where compactly supported functions need not be dense.

The smooth compactly supported functions form a smaller subspace,
`BoundedContinuousFunction.smoothCompactlySupportedSubmodule`, contained in the former
(`smoothCompactlySupportedSubmodule_le_smoothBoundedDerivativesSubmodule`, in the
`BoundedContinuousFunction` namespace). On a noncompact space, and for nontrivial `F`, it is not
dense
(`BoundedContinuousFunction.not_dense_smoothCompactlySupportedSubmodule`), since its elements
vanish at infinity while the nonzero constants do not.
-/

public section

open scoped ContDiff

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace BoundedContinuousFunction

/-- Smooth bounded uniformly continuous functions whose derivatives of every order are bounded,
the preimage of `TauCeti.smoothBoundedDerivatives` under the coercion to functions. The bounds
may depend on the derivative order. -/
noncomputable def smoothBoundedDerivativesSubmodule :
    Submodule 𝕜 (uniformContinuousSubmodule 𝕜 E F) :=
  (TauCeti.smoothBoundedDerivatives 𝕜 E F).comap
    ({ toFun := fun f => (f.val : E → F)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : uniformContinuousSubmodule 𝕜 E F →ₗ[𝕜] E → F)

/-- Membership is smoothness together with a global bound for each derivative order. -/
@[simp]
theorem mem_smoothBoundedDerivativesSubmodule (f : uniformContinuousSubmodule 𝕜 E F) :
    f ∈ smoothBoundedDerivativesSubmodule 𝕜 E F ↔
      ContDiff 𝕜 ∞ (f.val : E → F) ∧
        ∀ m : ℕ, ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv 𝕜 m (f.val : E → F) x‖ ≤ C :=
  TauCeti.mem_smoothBoundedDerivatives 𝕜 E F

/-- Smooth compactly supported functions, as a subspace of the bounded uniformly continuous
functions. -/
noncomputable def smoothCompactlySupportedSubmodule :
    Submodule 𝕜 (uniformContinuousSubmodule 𝕜 E F) where
  carrier := {f | ContDiff 𝕜 ∞ (f.val : E → F) ∧ HasCompactSupport (f.val : E → F)}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.smul_left (f := fun _ => c)⟩

/-- Membership is smoothness together with compact support. -/
@[simp]
theorem mem_smoothCompactlySupportedSubmodule (f : uniformContinuousSubmodule 𝕜 E F) :
    f ∈ smoothCompactlySupportedSubmodule 𝕜 E F ↔
      ContDiff 𝕜 ∞ (f.val : E → F) ∧ HasCompactSupport (f.val : E → F) :=
  (Iff.rfl)

/-- A smooth compactly supported function has bounded derivatives of every order. -/
theorem smoothCompactlySupportedSubmodule_le_smoothBoundedDerivativesSubmodule :
    smoothCompactlySupportedSubmodule 𝕜 E F ≤ smoothBoundedDerivativesSubmodule 𝕜 E F := by
  intro f hf
  rw [mem_smoothCompactlySupportedSubmodule] at hf
  rw [mem_smoothBoundedDerivativesSubmodule]
  exact ⟨hf.1, fun m => (hf.1.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
    (hf.2.iteratedFDeriv m)⟩

/-- **Smooth compactly supported functions are not dense among bounded uniformly continuous
functions** on a noncompact space, when `F` has a nonzero vector: their uniform limits vanish at
infinity, while the nonzero constants do not. -/
theorem not_dense_smoothCompactlySupportedSubmodule [NoncompactSpace E] [Nontrivial F] :
    ¬ Dense (smoothCompactlySupportedSubmodule 𝕜 E F : Set (uniformContinuousSubmodule 𝕜 E F)) :=
  not_dense_of_forall_tendsto_cocompact fun _ hf =>
    ((mem_smoothCompactlySupportedSubmodule 𝕜 E F _).1 hf).2.is_zero_at_infty

end BoundedContinuousFunction
