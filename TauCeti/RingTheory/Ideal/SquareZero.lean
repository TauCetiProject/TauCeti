/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Algebra.Pi
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.Operations

/-!
# Averages of algebra homomorphisms

If a finite family of algebra homomorphisms agrees modulo a square-zero ideal
and its cardinality is invertible in the base ring, its average is an algebra homomorphism
with the same reduction (`TauCeti.exists_algHom_apply_eq_smul_sum`). This is the case of
`LinearMap.exists_algHom_apply_eq` for the mean on a finite product algebra.
-/

public section

/-- Let `J` be an ideal of `C` with `J ^ 2 = 0` and let `ι` be a finite type whose cardinality has
the inverse `c` in `R`. If the algebra homomorphisms `ψ i : H → C` all agree modulo `J` with a
function `φ`, then their average is an algebra homomorphism that agrees with `φ` modulo `J`. -/
theorem TauCeti.exists_algHom_apply_eq_smul_sum {ι R C H : Type*}
    [Fintype ι] [CommSemiring R] [CommRing C]
    [Algebra R C] [Semiring H] [Algebra R H] {J : Ideal C} (hJ : J ^ 2 = ⊥) {c : R}
    (hc : c * (Fintype.card ι : R) = 1) (ψ : ι → H →ₐ[R] C) (φ : H → C)
    (hψ : ∀ i h, ψ i h - φ h ∈ J) :
    ∃ q : H →ₐ[R] C, ∀ h, q h = c • ∑ i, ψ i h ∧ q h - φ h ∈ J := by
  let r : (ι → C) →ₗ[C] C := c • ∑ i, LinearMap.proj i
  have hr (f : ι → C) : r f = c • ∑ i, f i := by simp [r]
  have hr₁ : r 1 = 1 := by
    let _ : Invertible (Fintype.card ι : R) := (IsUnit.of_mul_eq_one_right c hc).invertible
    simp only [hr, Pi.one_apply, ← invOf_eq_left_inv hc, Fintype.invOf_card_smul_sum_const]
  have hmem (h : H) : AlgHom.pi ψ h - algebraMap C (ι → C) (φ h) ∈
      J.map (algebraMap C (ι → C)) := by
    refine (Ideal.mem_map_algebraMap_iff J).mpr <| (Ideal.mem_smul_top_pi_self_iff J).mpr fun i ↦ ?_
    rw [Pi.sub_apply, AlgHom.pi_apply, Pi.algebraMap_apply, Algebra.algebraMap_self_apply]
    exact hψ i h
  obtain ⟨q, hq⟩ := r.exists_algHom_apply_eq hr₁ hJ (AlgHom.pi ψ) fun h ↦ ⟨φ h, hmem h⟩
  refine ⟨q, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [hq, hr]
    simp only [AlgHom.pi_apply]
  · rw [hq]
    exact r.apply_sub_mem_of_sub_algebraMap_mem hr₁ (hmem h)
