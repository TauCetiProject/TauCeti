/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents

/-!
# Orthogonal idempotents from retractions of the regular module

Let `p i : R →ₗ[R] P i` have section `s i`, with each projection killing the images of the
other sections. Right multiplication by `s i (p i 1)` then projects the regular module onto
the image of `s i`. This realizes the `P i` as principal left ideals even when those images
do not exhaust the regular module.
-/

public section

namespace TauCeti

/-- Mutually orthogonal retractions of the regular module give orthogonal idempotents
whose principal left ideals are isomorphic to the corresponding retracts. -/
theorem orthogonalIdempotents_of_retractions {R : Type*} [Semiring R] {I : Type*}
    {P : I → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    (p : ∀ i, R →ₗ[R] P i) (s : ∀ i, P i →ₗ[R] R)
    (hid : ∀ i, p i ∘ₗ s i = LinearMap.id)
    (hzero : ∀ i j, i ≠ j → p i ∘ₗ s j = 0) :
    OrthogonalIdempotents (fun i ↦ s i (p i 1)) ∧
      ∀ i, Nonempty (P i ≃ₗ[R] (Ideal.span {s i (p i 1)} : Ideal R)) := by
  have hleft (i : I) : Function.LeftInverse (p i) (s i) :=
    fun x ↦ LinearMap.congr_fun (hid i) x
  have hmul (a : R) (i : I) : a * s i (p i 1) = s i (p i a) := by
    simpa only [LinearMap.comp_apply, smul_eq_mul, mul_one] using
      (map_smul (s i ∘ₗ p i) a (1 : R)).symm
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [IsIdempotentElem, hmul, hleft i (p i 1)]
  · have hz : p j (s i (p i 1)) = 0 :=
      LinearMap.congr_fun (hzero j i hij.symm) (p i 1)
    exact (hmul (s i (p i 1)) j).trans (by rw [hz, map_zero])
  · have hr : LinearMap.range (s i) = (Ideal.span {s i (p i 1)} : Ideal R) := by
      have hproj : s i ∘ₗ p i = LinearMap.toSpanSingleton R R (s i (p i 1)) :=
        LinearMap.ext fun a ↦ (hmul a i).symm
      rw [← LinearMap.range_comp_of_range_eq_top (s i)
        (LinearMap.range_eq_top.mpr (hleft i).surjective), hproj, LinearMap.range_toSpanSingleton,
        Ideal.submodule_span_eq]
    exact ⟨(LinearEquiv.ofLeftInverse (f := s i) (hleft i)).trans (LinearEquiv.ofEq _ _ hr)⟩

end TauCeti
