/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace

/-!
# Basic properties of the character space of a topological algebra

Every element of Mathlib's `WeakDual.characterSpace 𝕜 A` is by definition a nonzero multiplicative
functional in `WeakDual 𝕜 A`, hence takes a nonzero value at some element of `A`
(`WeakDual.CharacterSpace.exists_ne_zero`).
Such a functional pulls back along a multiplicative continuous linear map whenever the
composition takes a nonzero value (`WeakDual.CharacterSpace.exists_comp_of_apply_ne_zero`).
-/

public section

namespace WeakDual.CharacterSpace

/-- Every character in `characterSpace 𝕜 A` is nonzero at some element of `A`. -/
theorem exists_ne_zero {𝕜 A : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module 𝕜 A]
    (χ : characterSpace 𝕜 A) : ∃ a : A, χ a ≠ 0 :=
  ContinuousLinearMap.exists_ne_zero (f := toCLM χ) fun h ↦
    χ.prop.1 (WeakDual.toStrongDual.injective h)

/-- A character pulls back along a multiplicative continuous linear map whenever it
is nonzero on some point of the range. -/
theorem exists_comp_of_apply_ne_zero {𝕜 A B : Type*} [CommSemiring 𝕜]
    [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
    [NonUnitalNonAssocSemiring A] [TopologicalSpace A] [Module 𝕜 A]
    [NonUnitalNonAssocSemiring B] [TopologicalSpace B] [Module 𝕜 B]
    (φ : characterSpace 𝕜 B) (i : A →L[𝕜] B) (hmul : ∀ a b, i (a * b) = i a * i b)
    {e : A} (he : φ (i e) ≠ 0) : ∃ χ : characterSpace 𝕜 A, ∀ a, χ a = φ (i a) := by
  let χ := StrongDual.toWeakDual ((toCLM φ).comp i)
  have hχ (a : A) : χ a = φ (i a) := by
    simp only [χ, StrongDual.toWeakDual_apply, ContinuousLinearMap.comp_apply, coe_toCLM]
  refine ⟨⟨χ, ?_, ?_⟩, hχ⟩
  · intro h
    exact he ((hχ e).symm.trans (DFunLike.congr_fun h e))
  · intro a b
    simp only [hχ, hmul, map_mul]

end WeakDual.CharacterSpace
