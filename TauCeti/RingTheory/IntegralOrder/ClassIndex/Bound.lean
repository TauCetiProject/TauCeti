/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.ClassIndex.Minkowski
import TauCeti.RingTheory.IntegralOrder.Discriminant
import TauCeti.RingTheory.IntegralOrder.NormBody.LowerBound

/-!
# The Masser–Wüstholz bound for the class index of an order

Let `O` be a full order in a division `ℚ`-algebra `D`, which is then finite-dimensional, let `b`
be a `ℤ`-basis of `O`, and write `disc O` for the regular discriminant `Algebra.regularDiscr ℤ b`,
the Gram determinant of the trace of left multiplication. The class index
`O.classIndex e` is the supremum, over the full `O`-stable lattices `M ⊆ D ^ e`, of the least
additive index of an injective image of `O ^ e` in `M`.

This file proves the class-index bound of Masser and Wüstholz,
`i_e(O) ≤ |disc O| ^ (e / 2)`:

* `TauCeti.IntegralOrder.IsOrder.classIndex_one_le_floor_sqrt`: the class index in rank one is at
  most `⌊√|disc O|⌋`;
* `TauCeti.IntegralOrder.IsOrder.classIndex_le_floor_sqrt_pow`: the class index in rank `e` is at
  most `⌊√|disc O|⌋ ^ e`;
* `TauCeti.IntegralOrder.IsOrder.exists_injective_index_le_rpow`: every full `O`-stable lattice in
  `D ^ e` contains an injective image of `O ^ e` of positive finite additive index at most
  `|disc O| ^ (e / 2)`;
* `TauCeti.IntegralOrder.IsOrder.rightClassIndex_le_floor_sqrt_pow`: the same bound for the class
  index of right modules, that is, of left modules over the opposite order.

In rank one the bound follows from Minkowski's estimate
`i_1(O) ≤ 2 ^ m * √|disc O| / p(D)`, where `m = dim_ℚ D`, and the lower bound `p(D) ≥ 2 ^ m` for
the normalized norm-body volume. The class index in rank `e` is at most the `e`-th power of the
class index in rank one. These bounds turn discriminant bounds for endomorphism orders of abelian
varieties into degree bounds for isogenies.

## References

* D. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math. IHÉS 81
  (1995), §2, Class Index Lemma, and §3, pp. 13–14.
-/

public section

open Module

namespace TauCeti.IntegralOrder.IsOrder

variable {D : Type*} [DivisionRing D] [Algebra ℚ D]
  {O : Subalgebra ℤ D} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Masser–Wüstholz class-index bound in rank one.** For a full order `O` in a rational
division algebra, every full stable lattice in `D` contains a sublattice `O * μ` of index at most
`√|disc O|`. -/
theorem classIndex_one_le_floor_sqrt (hO : IsOrder ℚ O) (b : Basis ι ℤ O) :
    O.classIndex 1 ≤ ⌊√|(Algebra.regularDiscr ℤ b : ℝ)|⌋₊ := by
  have := isOrder_iff_isFullLattice.1 hO
  have : FiniteDimensional ℚ D := Module.Finite.of_isFullLattice (A := ℚ) O.toSubmodule
  refine (hO.classIndex_one_le b).trans (Nat.cast_le.2 (Nat.floor_mono ?_))
  rw [div_le_iff₀ regularNormBodyInvariant_pos, mul_comm]
  exact mul_le_mul_of_nonneg_left two_pow_finrank_le_regularNormBodyInvariant
    (Real.sqrt_nonneg _)

/-- **Masser–Wüstholz class-index bound.** For a full order `O` in a rational division algebra,
the class index in rank `e` is at most `⌊√|disc O|⌋ ^ e`, and in particular at most
`|disc O| ^ (e / 2)`. -/
theorem classIndex_le_floor_sqrt_pow (hO : IsOrder ℚ O) (b : Basis ι ℤ O) (e : ℕ) :
    O.classIndex e ≤ (⌊√|(Algebra.regularDiscr ℤ b : ℝ)|⌋₊ : ℕ∞) ^ e :=
  (O.classIndex_le_classIndex_one_pow e).trans (by gcongr; exact hO.classIndex_one_le_floor_sqrt b)

/-- **Masser–Wüstholz class-index bound, lattice form.** Every full `O`-stable lattice `M` in
`D ^ e` contains an injective image of `O ^ e` of positive finite additive index at most
`|disc O| ^ (e / 2)`. -/
theorem exists_injective_index_le_rpow (hO : IsOrder ℚ O) (b : Basis ι ℤ O) {e : ℕ}
    (M : Submodule O (Fin e → D)) [(M.restrictScalars ℤ).IsFullLattice ℚ] :
    ∃ f : (Fin e → O) →ₗ[O] M, Function.Injective f ∧
      (LinearMap.range f).toAddSubgroup.index ≠ 0 ∧
      ((LinearMap.range f).toAddSubgroup.index : ℝ) ≤
        |(Algebra.regularDiscr ℤ b : ℝ)| ^ ((e : ℝ) / 2) := by
  set d := |(Algebra.regularDiscr ℤ b : ℝ)|
  have h := hO.classIndex_le_floor_sqrt_pow b e
  rw [← Nat.cast_pow, Subalgebra.classIndex_le_natCast_iff] at h
  obtain ⟨f, hf, hi, hle⟩ := h M inferInstance
  refine ⟨f, hf, hi, ?_⟩
  calc ((LinearMap.range f).toAddSubgroup.index : ℝ) ≤ (⌊√d⌋₊ : ℝ) ^ e := by
        rw [← Nat.cast_pow]
        exact Nat.cast_le.2 hle
    _ ≤ √d ^ e := by gcongr; exact Nat.floor_le (Real.sqrt_nonneg _)
    _ = d ^ ((e : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
        one_div_mul_eq_div]

/-- **Masser–Wüstholz class-index bound for right modules.** For a full order `O` in a rational
division algebra, the class index of right `O`-modules in rank `e` is at most `⌊√|disc O|⌋ ^ e`,
and in particular at most `|disc O| ^ (e / 2)`. -/
theorem rightClassIndex_le_floor_sqrt_pow (hO : IsOrder ℚ O) (b : Basis ι ℤ O) (e : ℕ) :
    O.rightClassIndex e ≤ (⌊√|(Algebra.regularDiscr ℤ b : ℝ)|⌋₊ : ℕ∞) ^ e := by
  have := isOrder_iff_isFullLattice.1 hO
  have : FiniteDimensional ℚ D := Module.Finite.of_isFullLattice (A := ℚ) O.toSubmodule
  rw [Subalgebra.rightClassIndex_def,
    ← hO.regularDiscr_op nondegenerate_regularTraceForm b]
  exact (isOrder_op_iff.2 hO).classIndex_le_floor_sqrt_pow _ e

end TauCeti.IntegralOrder.IsOrder
