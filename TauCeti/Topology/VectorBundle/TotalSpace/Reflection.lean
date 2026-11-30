/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic

/-!
# Total-space lifts of base involutions

A family of fibre maps indexed by their target points induces a map on the bundle
total space covering the base involution.
-/

public section

open Bundle Function

namespace TauCeti

variable {M F : Type*} {V : M → Type*} [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]

variable (F) in
/-- The total-space map of a fibrewise lift over a base involution, with the fibre maps indexed
by their target points. -/
def bundleReflectionMap (τ : M → M) (hτ : Involutive τ)
    (L : ∀ x, V (τ x) →L[ℝ] V x) (z : TotalSpace F V) : TotalSpace F V :=
  ⟨τ z.proj, L (τ z.proj) (cast (congrArg V (hτ z.proj)).symm z.snd)⟩

/-- The total-space lift applies the fibre map at the reflected base point. -/
theorem bundleReflectionMap_apply (τ : M → M) (hτ : Involutive τ)
    (L : ∀ x, V (τ x) →L[ℝ] V x) (z : TotalSpace F V) :
    bundleReflectionMap F τ hτ L z =
      ⟨τ z.proj, L (τ z.proj) (cast (congrArg V (hτ z.proj)).symm z.snd)⟩ :=
  (rfl)

@[simp]
theorem bundleReflectionMap_proj (τ : M → M) (hτ : Involutive τ)
    (L : ∀ x, V (τ x) →L[ℝ] V x) (z : TotalSpace F V) :
    (bundleReflectionMap F τ hτ L z).proj = τ z.proj :=
  (rfl)

@[simp]
theorem bundleReflectionMap_mk (τ : M → M) (hτ : Involutive τ)
    (L : ∀ x, V (τ x) →L[ℝ] V x) (x : M) (v : V (τ x)) :
    bundleReflectionMap F τ hτ L ⟨τ x, v⟩ = ⟨x, L x v⟩ := by
  have h (y : M) (hy : y = x) :
      (⟨y, L y (cast (congrArg (V ∘ τ) hy).symm v)⟩ : TotalSpace F V) = ⟨x, L x v⟩ := by
    cases hy
    rfl
  exact h _ (hτ x)

end TauCeti
