/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel

/-!
# The Neumann series of a continuous additive endomorphism

For a continuous additive endomorphism `N` of a Hausdorff topological additive group, if the
series `y = ∑ Nⁿ x` of iterates converges then `y - N y = x`. So `x ↦ ∑ Nⁿ x` is a right inverse
of `1 - N` wherever the series converges. This is the operator form of the geometric-series
identity `(1 - a) ∑ aⁿ = 1`, for maps that are not multiplication by an element of a ring. No
nonarchimedean hypothesis is needed; the complete nonarchimedean case, where convergence follows
from the iterates tending to zero, is
`NonarchimedeanAddGroup.tsum_iterate_sub_apply_tsum_iterate`.

The scaled forms solve a twisted difference equation. Let `φ` be a continuous linear automorphism
of a Hausdorff topological module and let `c` and `d` be scalars with `c * d = 1`. If the two
series `∑ c ^ j • φ⁻¹^[j + 1] a` and `∑ d ^ (j + 1) • φ^[j] b` converge, then their sums solve
`φ x = c • x + a` and `φ x = c • x - b`, and the difference `x` of the sums solves
`φ x - c • x = a + b`. Both identities are cases of one telescoping lemma for two continuous
additive maps.

## Main results

* `HasSum.map_eq_map_add_map_zero`: if `L (u (j + 1)) = M (u j)` for all `j` and `u` has the sum
  `s`, then `L s = M s + L (u 0)`.
* `Summable.tsum_iterate_sub_apply_tsum_iterate`: if `y = ∑ Nⁿ x` converges then `y - N y = x`.
* `LinearEquiv.apply_eq_smul_add_of_hasSum_symm_iterate`: the sum `s` of the forward series
  satisfies `φ s = c • s + a`.
* `LinearMap.apply_eq_smul_sub_of_hasSum_iterate`: the sum `t` of the backward series satisfies
  `φ t = c • t - b`, for every continuous linear endomorphism `φ`.
* `LinearEquiv.apply_sub_smul_eq_add_of_hasSum`: for both sums, `φ (s - t) - c • (s - t) = a + b`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Chapter II, proof of Proposition II.2.5.
-/

public section

/-- **Telescoping for two additive maps.** Let `L` and `M` be continuous additive maps into a
Hausdorff topological additive group, and let the series `∑ j, u j` have the sum `s`. If
`L (u (j + 1)) = M (u j)` for every `j`, then `L s = M s + L (u 0)`. -/
theorem HasSum.map_eq_map_add_map_zero {A B : Type*} [AddCommMonoid A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [T2Space B]
    {u : ℕ → A} {s : A} (h : HasSum u s) {L M : A →+ B} (hL : Continuous L) (hM : Continuous M)
    (hLM : ∀ j, L (u (j + 1)) = M (u j)) : L s = M s + L (u 0) := by
  have h1 : HasSum (fun j ↦ L (u (j + 1))) (M s) := by
    simpa only [hLM, Function.comp_def] using h.map M hM
  have h2 := (h.map L hL).unique ((hasSum_nat_add_iff (f := fun j ↦ L (u j)) 1).1 h1)
  simpa only [Finset.sum_range_one] using h2

variable {G F : Type*} [AddCommGroup G] [FunLike F G G] [AddMonoidHomClass F G G]

/-- **The Neumann series of a continuous additive endomorphism.** If the series `y = ∑ Nⁿ x` of
iterates of a continuous additive endomorphism `N` converges in a Hausdorff topological additive
group, then `y - N y = x`. For `N` multiplication by a topologically nilpotent `a` this is the
identity `(1 - a) ∑ aⁿ = 1` behind `IsTopologicallyNilpotent.isUnit_one_sub`. -/
theorem Summable.tsum_iterate_sub_apply_tsum_iterate [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {N : F} (hN : Continuous N) {x : G}
    (hs : Summable fun n ↦ N^[n] x) :
    ∑' n, N^[n] x - N (∑' n, N^[n] x) = x := by
  have key := hs.hasSum.map_eq_map_add_map_zero (L := AddMonoidHom.id G) (M := (N : G →+ G))
    continuous_id hN fun j ↦ by simp [Function.iterate_succ_apply']
  simp only [AddMonoidHom.id_apply, Function.iterate_zero_apply] at key
  exact sub_eq_iff_eq_add'.2 key

section Module

variable {R B : Type*} [Semiring R] [AddCommGroup B] [Module R B] [TopologicalSpace B]
  [IsTopologicalAddGroup B] [T2Space B] [ContinuousConstSMul R B]

/-- If the forward series `∑ j, c ^ j • φ⁻¹^[j + 1] a` has the sum `s`, and `φ` is continuous,
then `φ s = c • s + a`. -/
theorem LinearEquiv.apply_eq_smul_add_of_hasSum_symm_iterate (φ : B ≃ₗ[R] B)
    (hφ : Continuous φ) (c : R) {a s : B}
    (h : HasSum (fun j : ℕ ↦ c ^ j • (⇑φ.symm)^[j + 1] a) s) : φ s = c • s + a := by
  have key := h.map_eq_map_add_map_zero (L := φ.toLinearMap.toAddMonoidHom)
    (M := DistribSMul.toAddMonoidHom B c) hφ (continuous_const_smul c) fun j ↦ by
      simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
        DistribSMul.toAddMonoidHom_apply, map_smul, smul_smul, pow_succ']
      rw [Function.iterate_succ_apply', LinearEquiv.apply_symm_apply]
  simpa using key

/-- If the backward series `∑ j, d ^ (j + 1) • φ^[j] b` has the sum `t`, `c * d = 1` and the linear
endomorphism `φ` is continuous, then `φ t = c • t - b`. -/
theorem LinearMap.apply_eq_smul_sub_of_hasSum_iterate (φ : B →ₗ[R] B) (hφ : Continuous φ)
    {c d : R} (hcd : c * d = 1) {b t : B}
    (h : HasSum (fun j : ℕ ↦ d ^ (j + 1) • (⇑φ)^[j] b) t) : φ t = c • t - b := by
  have key := h.map_eq_map_add_map_zero (L := DistribSMul.toAddMonoidHom B c)
    (M := φ.toAddMonoidHom) (continuous_const_smul c) hφ fun j ↦ by
      simp only [LinearMap.toAddMonoidHom_coe, DistribSMul.toAddMonoidHom_apply, map_smul,
        smul_smul, pow_succ' d (j + 1), ← mul_assoc, hcd, one_mul, Function.iterate_succ_apply']
  simp only [LinearMap.toAddMonoidHom_coe, DistribSMul.toAddMonoidHom_apply, smul_smul, zero_add,
    pow_one, hcd, one_smul, Function.iterate_zero_apply] at key
  exact eq_sub_of_add_eq key.symm

/-- If `s` and `t` are the sums of the forward series `∑ j, c ^ j • φ⁻¹^[j + 1] a` and the backward
series `∑ j, d ^ (j + 1) • φ^[j] b`, `c * d = 1` and `φ` is continuous, then
`φ (s - t) - c • (s - t) = a + b`. -/
theorem LinearEquiv.apply_sub_smul_eq_add_of_hasSum (φ : B ≃ₗ[R] B) (hφ : Continuous φ) {c d : R}
    (hcd : c * d = 1) {a b s t : B}
    (hs : HasSum (fun j : ℕ ↦ c ^ j • (⇑φ.symm)^[j + 1] a) s)
    (ht : HasSum (fun j : ℕ ↦ d ^ (j + 1) • (⇑φ)^[j] b) t) :
    φ (s - t) - c • (s - t) = a + b := by
  have h1 := φ.apply_eq_smul_add_of_hasSum_symm_iterate hφ c hs
  have h2 : φ t = c • t - b := φ.toLinearMap.apply_eq_smul_sub_of_hasSum_iterate hφ hcd ht
  rw [map_sub, h1, h2, smul_sub]
  abel

end Module

end
