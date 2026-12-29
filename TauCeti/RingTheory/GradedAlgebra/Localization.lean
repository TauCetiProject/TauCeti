/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.RingTheory.Localization.Defs
import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded localizations at degree-zero elements

Let `B` be the localization of a commutative semiring `A` at a submonoid `M` of degree-zero
elements, with direct sum decompositions `𝒜` of `A` and `ℬ` of `B` such that `ℬ` has graded
multiplication and `algebraMap A B` preserves homogeneous degrees. Then every homogeneous element
of `B` is, up to multiplication by the image of an element of `M`, the image of a homogeneous
element of `A` of the same degree.

## Main results

* `TauCeti.IsLocalization.exists_mem_mul_eq`: if `b ∈ ℬ k`, then
  `b * algebraMap A B m = algebraMap A B a` for some `m : M` and `a ∈ 𝒜 k`.
-/

public section

namespace TauCeti.IsLocalization

variable {ι A B σ τ : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [SetLike σ A] [SetLike τ B] [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
  [DecidableEq ι] [Add ι] [Zero ι]
  (𝒜 : ι → σ) (ℬ : ι → τ) [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
  [SetLike.GradedMul ℬ]

/-- If `B` is the localization of `A` at a submonoid `M` of degree-zero elements and
`algebraMap A B` carries each summand `𝒜 i` into `ℬ i`, then a homogeneous element `b` of `B` of
degree `k` satisfies `b * algebraMap A B m = algebraMap A B a` for some `m : M` and `a ∈ 𝒜 k`. -/
theorem exists_mem_mul_eq (M : Submonoid A) [IsLocalization M B]
    (hgrad : ∀ ⦃i : ι⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
    (hM : ∀ m ∈ M, m ∈ 𝒜 0) {k : ι} {b : B} (hb : b ∈ ℬ k) :
    ∃ a ∈ 𝒜 k, ∃ m : M, b * algebraMap A B m = algebraMap A B a := by
  by_cases hb0 : b = 0
  · exact ⟨0, zero_mem _, 1, by simp [hb0]⟩
  have h1 : (1 : B) ∈ ℬ 0 := map_one (algebraMap A B) ▸ hgrad (hM 1 M.one_mem)
  have hk0 : k + 0 = k := by
    by_contra hne
    have h0 := DirectSum.decompose_of_mem_ne ℬ (mul_one b ▸ SetLike.mul_mem_graded hb h1) hne
    rw [DirectSum.decompose_of_mem_same ℬ hb] at h0
    exact hb0 h0
  obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M b
  have hfa : algebraMap A B a ∈ ℬ k :=
    h ▸ hk0 ▸ SetLike.mul_mem_graded hb (hgrad (hM m m.property))
  refine ⟨DirectSum.decompose 𝒜 a k, (DirectSum.decompose 𝒜 a k).property, m, h.trans ?_⟩
  rw [TauCeti.DirectSum.map_decompose_restrict ℬ 𝒜 (algebraMap A B) (fun _ _ h ↦ hgrad h),
    DirectSum.decompose_of_mem_same ℬ hfa]

end TauCeti.IsLocalization
