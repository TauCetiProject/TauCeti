/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Solving a twisted difference equation by a forward and a backward series

Let `φ` be a linear automorphism of a topological module `B` and let `c` and `d` be scalars with
`c * d = 1`. The two series `∑ j, c ^ j • φ⁻¹^[j + 1] a` and `∑ j, d ^ (j + 1) • φ^[j] b` solve the
equations `φ x = c • x + a` and `φ x = c • x - b`. Hence the difference `x` of the two sums
satisfies `φ x - c • x = a + b`. In the application, `c` is a power of a uniformizer `π` and `d`
is its inverse, so the series are `∑ π ^ (n * j) • φ ^ (-j - 1) a` and
`∑ π ^ (-n * (j + 1)) • φ ^ j b`.

## Main results

* `LinearEquiv.apply_eq_smul_add_of_hasSum_symm_iterate`: the sum `s` of the forward series
  satisfies `φ s = c • s + a`.
* `LinearEquiv.apply_eq_smul_sub_of_hasSum_iterate`: the sum `t` of the backward series
  satisfies `φ t = c • t - b`.
* `LinearEquiv.apply_sub_smul_eq_add_of_hasSum`: for both sums, `φ (s - t) - c • (s - t) = a + b`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Chapter II, proof of Proposition II.2.5.
-/

public section

namespace LinearEquiv

variable {R B : Type*} [Semiring R] [AddCommGroup B] [Module R B] [TopologicalSpace B]
  [IsTopologicalAddGroup B] [T2Space B] [ContinuousConstSMul R B]

/-- If the forward series `∑ j, c ^ j • φ⁻¹^[j + 1] a` has the sum `s`, and `φ` is continuous,
then `φ s = c • s + a`. -/
theorem apply_eq_smul_add_of_hasSum_symm_iterate (φ : B ≃ₗ[R] B) (hφ : Continuous φ) (c : R)
    {a s : B} (h : HasSum (fun j : ℕ ↦ c ^ j • (⇑φ.symm)^[j + 1] a) s) :
    φ s = c • s + a := by
  have h1 : HasSum (fun j : ℕ ↦ c ^ j • (⇑φ.symm)^[j] a) (φ s) := by
    have e : (fun j : ℕ ↦ c ^ j • (⇑φ.symm)^[j] a) =
        ⇑φ ∘ fun j : ℕ ↦ c ^ j • (⇑φ.symm)^[j + 1] a := by
      funext j
      simp only [Function.comp_apply, map_smul]
      rw [Function.iterate_succ_apply', apply_symm_apply]
    rw [e]
    exact h.map φ hφ
  have h2 : HasSum (fun j : ℕ ↦ c ^ (j + 1) • (⇑φ.symm)^[j + 1] a) (c • s) := by
    simpa only [smul_smul, ← pow_succ'] using h.const_smul c
  have h3 := (hasSum_nat_add_iff (f := fun j : ℕ ↦ c ^ j • (⇑φ.symm)^[j] a) 1).1 h2
  have h4 := h1.unique h3
  simp only [Finset.sum_range_one, pow_zero, one_smul, Function.iterate_zero_apply] at h4
  exact h4

/-- If the backward series `∑ j, d ^ (j + 1) • φ^[j] b` has the sum `t`, `c * d = 1` and `φ` is
continuous, then `φ t = c • t - b`. -/
theorem apply_eq_smul_sub_of_hasSum_iterate (φ : B ≃ₗ[R] B) (hφ : Continuous φ) {c d : R}
    (hcd : c * d = 1) {b t : B} (h : HasSum (fun j : ℕ ↦ d ^ (j + 1) • (⇑φ)^[j] b) t) :
    φ t = c • t - b := by
  have h1 : HasSum (fun j : ℕ ↦ d ^ (j + 1) • (⇑φ)^[j + 1] b) (φ t) := by
    have e : (fun j : ℕ ↦ d ^ (j + 1) • (⇑φ)^[j + 1] b) =
        ⇑φ ∘ fun j : ℕ ↦ d ^ (j + 1) • (⇑φ)^[j] b := by
      funext j
      simp only [Function.comp_apply, map_smul]
      rw [Function.iterate_succ_apply']
    rw [e]
    exact h.map φ hφ
  have h2 : HasSum (fun j : ℕ ↦ d ^ j • (⇑φ)^[j] b) (c • t) := by
    simpa only [smul_smul, pow_succ', ← mul_assoc, hcd, one_mul] using h.const_smul c
  have h3 := (hasSum_nat_add_iff (f := fun j : ℕ ↦ d ^ j • (⇑φ)^[j] b) 1).1 h1
  have h4 := h2.unique h3
  simp only [Finset.sum_range_one, pow_zero, one_smul, Function.iterate_zero_apply] at h4
  rw [h4]
  abel

/-- If `s` and `t` are the sums of the forward series `∑ j, c ^ j • φ⁻¹^[j + 1] a` and the backward
series `∑ j, d ^ (j + 1) • φ^[j] b`, `c * d = 1` and `φ` is continuous, then
`φ (s - t) - c • (s - t) = a + b`. -/
theorem apply_sub_smul_eq_add_of_hasSum (φ : B ≃ₗ[R] B) (hφ : Continuous φ) {c d : R}
    (hcd : c * d = 1) {a b s t : B}
    (hs : HasSum (fun j : ℕ ↦ c ^ j • (⇑φ.symm)^[j + 1] a) s)
    (ht : HasSum (fun j : ℕ ↦ d ^ (j + 1) • (⇑φ)^[j] b) t) :
    φ (s - t) - c • (s - t) = a + b := by
  rw [map_sub, apply_eq_smul_add_of_hasSum_symm_iterate φ hφ c hs,
    apply_eq_smul_sub_of_hasSum_iterate φ hφ hcd ht, smul_sub]
  abel

end LinearEquiv
