/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Partitions.JackContentSum
public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.DirectSum.End.Basic
import TauCeti.RepresentationTheory.Symmetric.Stable.PDeriv
import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedSkew
import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Triangular
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Homogeneous

/-!
# The Laplace–Beltrami operator of the Jack functions on the ring of symmetric functions

Over a commutative ring `R` in which `2` is invertible, with `α ∈ R`, this file defines
the operator `□(α)` on the ring `Λ_R` of symmetric functions given in the power sums by

`□(α) = ½ (α ∑_{r, s ≥ 1} p_(r + s) p_r^⊥ p_s^⊥ + ∑_{r, s ≥ 1} p_r p_s p_(r + s)^⊥`
`          + (α - 1) ∑_{r ≥ 1} (r - 1) p_r p_r^⊥)`,

where `p_r^⊥ = r ∂/∂p_r` is the skewing operator `TauCeti.SymmetricFunction.skew` of `p_r`. Each
symmetric function is killed by `p_r^⊥` for all large `r`, so the sums are finite on it.

This is the stable form of Stanley's Laplace–Beltrami operator `D(α)` in `d` variables,
`TauCeti.Jack.laplaceBeltrami`. The operators `D(α)` for different `d` are not compatible with
setting a variable to zero, but on symmetric functions of degree `n` they become compatible after
`(d - 1) n` is subtracted, and the result is `□(α)`.

The first two sums are adjoint to each other for the scalar product
`⟨p_λ, p_μ⟩_α = δ_(λμ) z_λ α^ℓ(λ)`, for which `α p_r^⊥` is the adjoint of multiplication by `p_r`,
and the third is self-adjoint. So over a `ℚ`-algebra, where this scalar product is defined, `□(α)`
is self-adjoint, and its eigenvectors for two eigenvalues whose difference is regular are orthogonal
(`LinearMap.IsAdjointPair.apply_eq_zero_of_mem_genEigenspace`). Over a field this applies to any two
different eigenvalues. Over a field and for generic `α`, the Jack functions `P_λ^(α)` are the
eigenvectors of `□(α)` that are triangular in the monomial symmetric functions, and
self-adjointness is what makes them orthogonal when their eigenvalues differ.

## Main definitions

* `TauCeti.Jack.stableLaplaceBeltrami α`: the operator `□(α)` on `Λ_R`.
* `TauCeti.Jack.degreeLaplaceBeltrami α n`: the operator `□(α)` on the symmetric functions of
  degree `n`.

## Main results

* `TauCeti.Jack.stableLaplaceBeltrami_apply`: the formula for `□(α)` in the power sums.
* `TauCeti.Jack.stableLaplaceBeltrami_one`, `TauCeti.Jack.stableLaplaceBeltrami_of_stablePsum`,
  `TauCeti.Jack.stableLaplaceBeltrami_mul`: the values on `1` and on `p_n`, and the value on a
  product. Over a `ℚ`-algebra, where the `p_n` generate `Λ_R`, these together determine `□(α)`.
* `TauCeti.Jack.isSelfAdjoint_stableLaplaceBeltrami`: **`□(α)` is self-adjoint** for the
  `α`-scalar product.
* `TauCeti.Jack.specialization_stableLaplaceBeltrami`,
  `TauCeti.Jack.specialization_stableLaplaceBeltrami_of`: **in `d` variables `□(α)` is
  `D(α) - (d - 1) ∑ᵢ xᵢ ∂ᵢ`**, that is `D(α) - (d - 1) n` in degree `n`.
* `TauCeti.Jack.stableLaplaceBeltrami_map`: `□(α)` is compatible with a change of coefficients.
* `TauCeti.Jack.of_stableLaplaceBeltrami_of_apply`: `□(α)` preserves the degree.
* `TauCeti.Jack.stableLaplaceBeltrami_of_eq_smul_iff`: a symmetric function of degree `n` is an
  eigenvector of `□(α)` exactly when it is one of `D(α)` in some fixed number `d ≥ n` of variables.
* `TauCeti.Jack.exists_sum_smul_of_stableMsymm_eq_stableLaplaceBeltrami_of_stableMsymm`: **`□(α)`
  is triangular** on the monomial symmetric functions, with diagonal coefficients the `α`-content
  sums.
* `TauCeti.Jack.of_degreeLaplaceBeltrami`, `TauCeti.Jack.degreeLaplaceBeltrami_eq_smul_iff`,
  `TauCeti.Jack.stableSymmetricMap_degreeLaplaceBeltrami`: `□(α)` in degree `n`, its eigenvectors
  and its compatibility with a change of coefficients, through `□(α)` on `Λ_R`.
* `TauCeti.Jack.stableMsymmBasis_repr_degreeLaplaceBeltrami_stableMsymm_eq_zero`,
  `TauCeti.Jack.stableMsymmBasis_repr_degreeLaplaceBeltrami_stableMsymm_self`: the coordinates of
  `□(α) m_λ` in the monomial basis vanish off the partitions dominated by `λ`, and the coordinate
  at `m_λ` is the `α`-content sum.

## References

* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, §3: the operator `D(α)`, its expression in the power sums and its Jack
  eigenfunctions.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 3, Example 3 and Section 4, Examples 2 and 3: the differential operators of the Jack
  functions; Section 10: the `α`-scalar product.
-/

public section

namespace TauCeti.Jack

open MvPolynomial Finset SymmetricFunction

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-! ### The operator -/

/-- The sum defining `□(α)`, cut off at the power sums `p_r` with `r < N`. -/
private noncomputable def truncated (α : R) (N : ℕ) : Module.End R (SymmetricFunction R) :=
  ⅟(2 : R) •
    (α • ∑ r ∈ range N, ∑ s ∈ range N, LinearMap.mulLeft R (psumOrZero R (r + s)) ∘ₗ
        skew R (psumOrZero R r) ∘ₗ skew R (psumOrZero R s) +
      ∑ r ∈ range N, ∑ s ∈ range N, LinearMap.mulLeft R (psumOrZero R r * psumOrZero R s) ∘ₗ
        skew R (psumOrZero R (r + s)) +
      (α - 1) • ∑ r ∈ range N, ((r : R) - 1) •
        (LinearMap.mulLeft R (psumOrZero R r) ∘ₗ skew R (psumOrZero R r)))

private theorem truncated_apply (α : R) (N : ℕ) (x : SymmetricFunction R) :
    truncated α N x = ⅟(2 : R) •
      (α • ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
          skew R (psumOrZero R r) (skew R (psumOrZero R s) x) +
        ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R r * psumOrZero R s *
          skew R (psumOrZero R (r + s)) x +
        (α - 1) • ∑ r ∈ range N, ((r : R) - 1) •
          (psumOrZero R r * skew R (psumOrZero R r) x)) := by
  simp [truncated, LinearMap.sum_apply, mul_assoc]

/-- The truncated operators agree on `x` once every `p_r` with `p_r^⊥ x ≠ 0` is included. -/
private theorem truncated_apply_eq_of_le (α : R) {N M : ℕ} (hNM : N ≤ M) {x : SymmetricFunction R}
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0) : truncated α M x = truncated α N x := by
  have h (u : ℕ → SymmetricFunction R) (hu : ∀ r ≥ N, u r = 0) :
      ∑ r ∈ range M, u r = ∑ r ∈ range N, u r := eventually_constant_sum hu hNM
  rw [truncated_apply, truncated_apply, sum_sum_range_eq_of_eq_zero hNM,
    sum_sum_range_eq_of_eq_zero hNM, h]
  · intro r hr
    rw [hx r hr, mul_zero, smul_zero]
  · intro r s hrs
    rw [hx (r + s) (by omega), mul_zero]
  · rintro r s (hr | hs)
    · rw [← mul_apply_eq_comp, (commute_skew _ _).eq, mul_apply_eq_comp, hx r hr, map_zero,
        mul_zero]
    · rw [hx s hs, map_zero, mul_zero]

/-- **The stable Laplace–Beltrami operator of the Jack functions**: the endomorphism `□(α)` of
`Λ_R` with
`□(α) = ½ (α ∑ p_(r + s) p_r^⊥ p_s^⊥ + ∑ p_r p_s p_(r + s)^⊥ + (α - 1) ∑ (r - 1) p_r p_r^⊥)`,
the sums running over `r, s ≥ 1` (`TauCeti.Jack.stableLaplaceBeltrami_apply`). In `d` variables it
is Stanley's operator `TauCeti.Jack.laplaceBeltrami α`, less `(d - 1) n` in degree `n`
(`TauCeti.Jack.specialization_stableLaplaceBeltrami_of`). -/
noncomputable def stableLaplaceBeltrami (α : R) : Module.End R (SymmetricFunction R) :=
  DirectSum.toModule R ℕ (SymmetricFunction R) fun n =>
    truncated α (n + 1) ∘ₗ DirectSum.lof R ℕ (fun k => stableSymmetricSubmodule R k) n

private theorem stableLaplaceBeltrami_eq_truncated (α : R) {N : ℕ} {x : SymmetricFunction R}
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0) :
    stableLaplaceBeltrami α x = truncated α N x := by
  -- for some `M`, which may be taken `≥ N`, the values agree; then lower the cut-off to `N`
  obtain ⟨M, hM⟩ : ∃ M, ∀ K ≥ M, stableLaplaceBeltrami α x = truncated α K x := by
    clear hx
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, fun K _ => by simp⟩
    | of n f =>
      refine ⟨n + 1, fun K hK => ?_⟩
      rw [truncated_apply_eq_of_le α hK fun r hr => skew_psumOrZero_of_eq_zero_of_lt f hr,
        ← DirectSum.lof_eq_of R, stableLaplaceBeltrami, DirectSum.toModule_lof,
        LinearMap.comp_apply]
    | add x y hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨M', hM'⟩ := hy
      exact ⟨max M M', fun K hK => by
        rw [map_add, map_add, hM K (le_of_max_le_left hK), hM' K (le_of_max_le_right hK)]⟩
  rw [hM (max M N) (le_max_left _ _), truncated_apply_eq_of_le α (le_max_right _ _) hx]

/-- **The stable Laplace–Beltrami operator in the power sums**:
`2 □(α) x = α ∑ p_(r + s) p_r^⊥ p_s^⊥ x + ∑ p_r p_s p_(r + s)^⊥ x + (α - 1) ∑ (r - 1) p_r p_r^⊥ x`.
The sums run up to any bound `N` beyond which `p_r^⊥ x` vanishes; such a bound exists by
`TauCeti.SymmetricFunction.exists_forall_skew_psumOrZero_eq_zero`, and `N = n + 1` serves in
degree `n`. The terms with `r = 0` or `s = 0` are zero. -/
theorem stableLaplaceBeltrami_apply (α : R) {N : ℕ} {x : SymmetricFunction R}
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0) :
    stableLaplaceBeltrami α x = ⅟(2 : R) •
      (α • ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
          skew R (psumOrZero R r) (skew R (psumOrZero R s) x) +
        ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R r * psumOrZero R s *
          skew R (psumOrZero R (r + s)) x +
        (α - 1) • ∑ r ∈ range N, ((r : R) - 1) •
          (psumOrZero R r * skew R (psumOrZero R r) x)) := by
  rw [stableLaplaceBeltrami_eq_truncated α hx, truncated_apply]

omit [Invertible (2 : R)] in
/-- The products `p_r p_s` in the definition of `□(α)`, grouped by `r + s`. -/
private theorem sum_sum_psumOrZero_mul_skew {N : ℕ} {x : SymmetricFunction R}
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0) :
    ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R r * psumOrZero R s *
        skew R (psumOrZero R (r + s)) x =
      ∑ r ∈ range N, (∑ a ∈ range (r + 1), psumOrZero R a * psumOrZero R (r - a)) *
        skew R (psumOrZero R r) x := by
  rw [← sum_range_triangle N (fun a b =>
    psumOrZero R a * psumOrZero R b * skew R (psumOrZero R (a + b)) x)
    fun a b hab => by rw [hx (a + b) hab, mul_zero]]
  simp_rw [sum_mul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a ha => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 ha))]

/-! ### Values -/

/-- The stable Laplace–Beltrami operator kills `1`. -/
@[simp]
theorem stableLaplaceBeltrami_one (α : R) : stableLaplaceBeltrami α 1 = 0 := by
  rw [stableLaplaceBeltrami_apply α (N := 1) fun r hr => by
    rw [← of_stableSymmetricOne, skew_psumOrZero_of_eq_zero_of_lt _ hr]]
  simp

/-- **The value on a product**: `□(α)` is a differential operator of order two, with
`□(α) (x y) = (□(α) x) y + x (□(α) y) + α ∑_{r, s ≥ 1} p_(r + s) (p_r^⊥ x) (p_s^⊥ y)`. The sum runs
up to any bound `N` beyond which `p_r^⊥ x` and `p_r^⊥ y` vanish. -/
theorem stableLaplaceBeltrami_mul (α : R) {N : ℕ} {x y : SymmetricFunction R}
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0)
    (hy : ∀ r, N ≤ r → skew R (psumOrZero R r) y = 0) :
    stableLaplaceBeltrami α (x * y) =
      stableLaplaceBeltrami α x * y + x * stableLaplaceBeltrami α y +
        α • ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
          (skew R (psumOrZero R r) x * skew R (psumOrZero R s) y) := by
  have hxy : ∀ r, N ≤ r → skew R (psumOrZero R r) (x * y) = 0 := fun r hr => by
    rw [skew_psumOrZero_apply_mul, hx r hr, hy r hr, zero_mul, mul_zero, add_zero]
  rw [stableLaplaceBeltrami_apply α hx, stableLaplaceBeltrami_apply α hy,
    stableLaplaceBeltrami_apply α hxy]
  have h₁ : ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
      skew R (psumOrZero R r) (skew R (psumOrZero R s) (x * y)) =
      (∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
        skew R (psumOrZero R r) (skew R (psumOrZero R s) x)) * y +
      x * (∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
        skew R (psumOrZero R r) (skew R (psumOrZero R s) y)) +
      (2 : R) • ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
        (skew R (psumOrZero R r) x * skew R (psumOrZero R s) y) := by
    -- the two mixed terms have the same sum, by exchanging `r` and `s`
    have hswap : ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
        (skew R (psumOrZero R s) x * skew R (psumOrZero R r) y) =
        ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
          (skew R (psumOrZero R r) x * skew R (psumOrZero R s) y) := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [add_comm]
    rw [two_smul]
    nth_rw 1 [← hswap]
    simp only [skew_psumOrZero_apply_mul, map_add, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  have h₂ : ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R r * psumOrZero R s *
      skew R (psumOrZero R (r + s)) (x * y) =
      (∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R r * psumOrZero R s *
        skew R (psumOrZero R (r + s)) x) * y +
      x * ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R r * psumOrZero R s *
        skew R (psumOrZero R (r + s)) y := by
    simp only [skew_psumOrZero_apply_mul, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  have h₃ : ∑ r ∈ range N, ((r : R) - 1) • (psumOrZero R r * skew R (psumOrZero R r) (x * y)) =
      (∑ r ∈ range N, ((r : R) - 1) • (psumOrZero R r * skew R (psumOrZero R r) x)) * y +
      x * ∑ r ∈ range N, ((r : R) - 1) • (psumOrZero R r * skew R (psumOrZero R r) y) := by
    simp only [skew_psumOrZero_apply_mul, sum_mul, mul_sum, ← sum_add_distrib, Algebra.smul_def]
    exact sum_congr rfl fun r _ => by ring
  rw [h₁, h₂, h₃]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add, smul_smul,
    mul_right_comm _ α (2 : R), invOf_mul_self (2 : R), ← mul_assoc, one_mul]
  abel

/-- **The value on a power sum**:
`□(α) p_n = (n / 2) (∑_{r + s = n} p_r p_s + (α - 1) (n - 1) p_n)`, where `r, s ≥ 1`. -/
theorem stableLaplaceBeltrami_of_stablePsum (α : R) {n : ℕ} (hn : n ≠ 0) :
    stableLaplaceBeltrami α (DirectSum.of _ n (stablePsum R hn)) = (⅟(2 : R) * n) •
      (∑ p ∈ antidiagonal n, psumOrZero R p.1 * psumOrZero R p.2 +
        ((α - 1) * (n - 1)) • DirectSum.of _ n (stablePsum R hn)) := by
  have hN : ∀ r, n + 1 ≤ r →
      skew R (psumOrZero R r) (DirectSum.of _ n (stablePsum R hn)) = 0 := fun r hr =>
    skew_psumOrZero_of_eq_zero_of_lt (stablePsum R hn) hr
  have hconst (r : ℕ) : skew R (psumOrZero R r) (n : SymmetricFunction R) = 0 := by
    obtain rfl | hr := eq_or_ne r 0
    · simp
    · rw [← nsmul_one, map_nsmul, ← of_stableSymmetricOne,
        skew_psumOrZero_of_eq_zero_of_lt _ (Nat.pos_of_ne_zero hr), smul_zero]
  have hsecond (r s : ℕ) : skew R (psumOrZero R r)
      (skew R (psumOrZero R s) (DirectSum.of _ n (stablePsum R hn))) = 0 := by
    rw [skew_psumOrZero_apply_of_stablePsum]
    split_ifs
    · exact hconst r
    · exact map_zero _
  -- only the terms with `r = n` are left in the other two sums
  have hsingle (u : ℕ → SymmetricFunction R) : ∑ r ∈ range (n + 1),
      u r * skew R (psumOrZero R r) (DirectSum.of _ n (stablePsum R hn)) = u n * n := by
    simp
  rw [stableLaplaceBeltrami_apply α hN, sum_sum_psumOrZero_mul_skew hN,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => psumOrZero R a * psumOrZero R b]
  simp only [hsecond, mul_zero, sum_const_zero, smul_zero, zero_add, ← smul_mul_assoc, hsingle]
  rw [psumOrZero_of_ne_zero R hn]
  simp only [Algebra.smul_def, map_mul, map_sub, map_natCast, map_one]
  ring

/-! ### Self-adjointness -/

private theorem jackHallInner_truncated [Algebra ℚ R] (α : R) (N : ℕ) (x y : SymmetricFunction R) :
    jackHallInner R α (truncated α N x) y = jackHallInner R α x (truncated α N y) := by
  -- the first two sums are adjoint to each other, and each term of the third is self-adjoint
  have h₁ (r s : ℕ) (x y : SymmetricFunction R) :
      α * jackHallInner R α (psumOrZero R (r + s) *
        skew R (psumOrZero R r) (skew R (psumOrZero R s) x)) y =
      jackHallInner R α x (psumOrZero R r * psumOrZero R s * skew R (psumOrZero R (r + s)) y) := by
    rw [jackHallInner_psumOrZero_mul_left, mul_jackHallInner_skew_psumOrZero_left,
      mul_jackHallInner_skew_psumOrZero_left]
    congr 1
    ring
  have h₂ (r s : ℕ) :
      jackHallInner R α (psumOrZero R r * psumOrZero R s * skew R (psumOrZero R (r + s)) x) y =
      α * jackHallInner R α x (psumOrZero R (r + s) *
        skew R (psumOrZero R r) (skew R (psumOrZero R s) y)) := by
    rw [(isSymm_jackHallInner α).eq _ y, ← h₁, (isSymm_jackHallInner α).eq _ x]
  have h₃ (r : ℕ) : jackHallInner R α (psumOrZero R r * skew R (psumOrZero R r) x) y =
      jackHallInner R α x (psumOrZero R r * skew R (psumOrZero R r) y) := by
    rw [jackHallInner_psumOrZero_mul_left, mul_jackHallInner_skew_psumOrZero_left]
  simp only [truncated_apply, map_smul, map_add, map_sum, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum, h₁, h₂, h₃]
  ring

/-- **The stable Laplace–Beltrami operator is self-adjoint** for the `α`-scalar product:
`⟨□(α) x, y⟩_α = ⟨x, □(α) y⟩_α`. -/
theorem isSelfAdjoint_stableLaplaceBeltrami [Algebra ℚ R] (α : R) :
    (jackHallInner R α).IsSelfAdjoint (stableLaplaceBeltrami α) := by
  intro x y
  obtain ⟨N, hN⟩ := exists_forall_skew_psumOrZero_eq_zero x
  obtain ⟨M, hM⟩ := exists_forall_skew_psumOrZero_eq_zero y
  rw [stableLaplaceBeltrami_eq_truncated α (N := max N M) fun r hr => hN r (le_of_max_le_left hr),
    stableLaplaceBeltrami_eq_truncated α (N := max N M) fun r hr => hM r (le_of_max_le_right hr),
    jackHallInner_truncated]

/-! ### Comparison with the operator in finitely many variables -/

section Specialization

variable {d N : ℕ} {x : SymmetricFunction R}

omit [Invertible (2 : R)] in
/-- The second-order part of the operator in one of the `d` variables, doubled:
`Xᵢ² ∂ᵢ² F` by two applications of `∂ᵢ F = ∑_r Xᵢ^(r - 1) (p_r^⊥ x)(X)`. -/
private theorem two_nsmul_X_sq_mul_hasseDeriv
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0) (i : Fin d) :
    2 • (X i ^ 2 * hasseDeriv (Finsupp.single i 2) (specialization R d x)) =
      ∑ s ∈ range N, (((s : MvPolynomial (Fin d) R) - 1) * (X i ^ s *
          specialization R d (skew R (psumOrZero R s) x)) +
        ∑ r ∈ range N, X i ^ (r + s) *
          specialization R d (skew R (psumOrZero R r) (skew R (psumOrZero R s) x))) := by
  have hx' (s : ℕ) : ∀ r, N ≤ r → skew R (psumOrZero R r) (skew R (psumOrZero R s) x) = 0 :=
    fun r hr => by
      rw [← mul_apply_eq_comp, (commute_skew _ _).eq, mul_apply_eq_comp, hx r hr, map_zero]
  have h := factorial_smul_hasseDeriv_single i 2 (specialization R d x)
  rw [Nat.factorial_two, Function.iterate_succ_apply, Function.iterate_one,
    pderiv_specialization hx, map_sum] at h
  rw [← mul_smul_comm, h, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  obtain _ | s := s
  · simp
  have hX : X i ^ 2 * pderiv i (X i ^ s : MvPolynomial (Fin d) R) =
      (s : MvPolynomial (Fin d) R) * X i ^ (s + 1) := by
    rw [pow_two, mul_assoc, X_pow_eq_monomial, X_mul_pderiv_monomial, Finsupp.single_eq_same,
      ← X_pow_eq_monomial, nsmul_eq_mul]
    ring
  rw [Nat.add_sub_cancel, pderiv_mul, pderiv_specialization (hx' _), mul_add, mul_sum, mul_sum]
  congr 1
  · push_cast
    linear_combination specialization R d (skew R (psumOrZero R (s + 1)) x) * hX
  · refine sum_congr rfl fun r _ => ?_
    obtain _ | r := r
    · simp
    · rw [Nat.add_sub_cancel]
      ring

omit [Invertible (2 : R)] in
/-- The second-order part of the operator in `d` variables, doubled. -/
private theorem two_nsmul_sum_X_sq_mul_hasseDeriv
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0) :
    2 • ∑ i : Fin d, X i ^ 2 * hasseDeriv (Finsupp.single i 2) (specialization R d x) =
      specialization R d (∑ r ∈ range N, ((r : R) - 1) • (psumOrZero R r *
          skew R (psumOrZero R r) x) +
        ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
          skew R (psumOrZero R r) (skew R (psumOrZero R s) x)) := by
  rw [← sum_nsmul]
  simp_rw [two_nsmul_X_sq_mul_hasseDeriv hx, sum_add_distrib]
  rw [map_add, map_sum, map_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    obtain _ | r := r
    · simp
    · rw [← mul_sum, ← sum_mul, sum_X_pow_eq_specialization_psumOrZero R r.add_one_ne_zero]
      simp [Algebra.smul_def]
  · simp_rw [map_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    obtain _ | r := r
    · simp
    · rw [← sum_mul, sum_X_pow_eq_specialization_psumOrZero R (r := r + 1 + s) (by omega)]
      simp

omit [Invertible (2 : R)] in
/-- `∑_{a + b = r} (∑ᵢ Xᵢ^a) (∑ⱼ Xⱼ^b)` for `r ≥ 1`, with the two terms containing
`psum _ _ 0 = d` split off. -/
private theorem sum_range_psum_mul_psum (d : ℕ) {r : ℕ} (hr : r ≠ 0) :
    ∑ a ∈ range (r + 1), psum (Fin d) R a * psum (Fin d) R (r - a) =
      specialization R d (∑ a ∈ range (r + 1), psumOrZero R a * psumOrZero R (r - a)) +
        2 * (d : MvPolynomial (Fin d) R) * specialization R d (psumOrZero R r) := by
  have hterm (a : ℕ) : psum (Fin d) R a * psum (Fin d) R (r - a) =
      specialization R d (psumOrZero R a) * specialization R d (psumOrZero R (r - a)) +
        specialization R d (psumOrZero R a) *
          (if r - a = 0 then (d : MvPolynomial (Fin d) R) else 0) +
        (if a = 0 then (d : MvPolynomial (Fin d) R) else 0) * psum (Fin d) R (r - a) := by
    rw [psum_eq_specialization_psumOrZero_add R d a, add_mul,
      psum_eq_specialization_psumOrZero_add R d (r - a)]
    ring
  have hleft : ∑ a ∈ range (r + 1), (if a = 0 then (d : MvPolynomial (Fin d) R) else 0) *
      psum (Fin d) R (r - a) = d * psum (Fin d) R r := by
    rw [sum_eq_single_of_mem 0 (by simp) fun a _ ha => by simp [ha]]
    simp
  have hright : ∑ a ∈ range (r + 1), specialization R d (psumOrZero R a) *
      (if r - a = 0 then (d : MvPolynomial (Fin d) R) else 0) =
      d * specialization R d (psumOrZero R r) := by
    rw [sum_eq_single_of_mem r (by simp) fun a ha har => by
      rw [mem_range] at ha
      rw [ite_eq_right (by omega), mul_zero]]
    simp [mul_comm]
  simp_rw [hterm, sum_add_distrib, hleft, hright, map_sum, map_mul]
  rw [psum, sum_X_pow_eq_specialization_psumOrZero R hr]
  ring

omit [Invertible (2 : R)] in
/-- `2 ∑_{i < j} ∑_{a + b = r} Xᵢ^a Xⱼ^b = ∑_{a + b = r} p_a p_b + (2d - r - 1) p_r` in `d`
variables, for `r ≥ 1`, where `a, b ≥ 1` on the right. -/
private theorem two_nsmul_sum_sum_Ioi_sum_pow_mul_pow (d : ℕ) {r : ℕ} (hr : r ≠ 0) :
    2 • ∑ i : Fin d, ∑ j ∈ Ioi i, ∑ a ∈ range (r + 1),
        (X i ^ a * X j ^ (r - a) : MvPolynomial (Fin d) R) =
      specialization R d (∑ a ∈ range (r + 1), psumOrZero R a * psumOrZero R (r - a)) +
        (2 * (d : MvPolynomial (Fin d) R) - r - 1) * specialization R d (psumOrZero R r) := by
  have hsymm (i j : Fin d) : ∑ a ∈ range (r + 1), (X i ^ a * X j ^ (r - a) :
      MvPolynomial (Fin d) R) = ∑ a ∈ range (r + 1), X j ^ a * X i ^ (r - a) := by
    simpa using geom_sum₂_comm (X i) (X j) (r + 1)
  have hdiag (i : Fin d) : ∑ a ∈ range (r + 1), (X i ^ a * X i ^ (r - a) :
      MvPolynomial (Fin d) R) = ((r : MvPolynomial (Fin d) R) + 1) * X i ^ r := by
    simpa using geom_sum₂_self (X i) (r + 1)
  have hsq : ∑ i : Fin d, ∑ j : Fin d, ∑ a ∈ range (r + 1), (X i ^ a * X j ^ (r - a) :
      MvPolynomial (Fin d) R) =
      ∑ a ∈ range (r + 1), psum (Fin d) R a * psum (Fin d) R (r - a) := by
    simp_rw [psum, sum_mul_sum]
    rw [sum_comm (s := range (r + 1))]
    exact sum_congr rfl fun i _ => sum_comm
  rw [← sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi _ hsymm]
  simp_rw [sum_erase_eq_sub (mem_univ _), hdiag, sum_sub_distrib, hsq, ← mul_sum]
  rw [sum_X_pow_eq_specialization_psumOrZero R hr, sum_range_psum_mul_psum d hr]
  ring

omit [Invertible (2 : R)] in
/-- The first-order part of the operator in `d` variables, doubled. -/
private theorem two_nsmul_sum_sum_Ioi_demazure
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0) :
    2 • ∑ i : Fin d, ∑ j ∈ Ioi i, (if h : i = j then 0 else
        demazure R h (X i ^ 2 * pderiv i (specialization R d x))) =
      specialization R d (∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R r * psumOrZero R s *
          skew R (psumOrZero R (r + s)) x) +
        ∑ r ∈ range N, (2 * (d : MvPolynomial (Fin d) R) - r - 1) *
          specialization R d (psumOrZero R r * skew R (psumOrZero R r) x) := by
  -- the coefficient of `(p_r^⊥ x)(X)` for one pair `i < j`
  have hpair (i j : Fin d) (hij : j ∈ Ioi i) : (if h : i = j then 0 else
      demazure R h (X i ^ 2 * pderiv i (specialization R d x))) =
      ∑ r ∈ range N, specialization R d (skew R (psumOrZero R r) x) *
        ∑ a ∈ range (r + 1), (X i ^ a * X j ^ (r - a)) := by
    have h : i ≠ j := (mem_Ioi.1 hij).ne
    rw [dite_eq_right h, pderiv_specialization hx, mul_sum, map_sum]
    refine sum_congr rfl fun r _ => ?_
    obtain _ | r := r
    · simp
    rw [show (X i ^ 2 * (X i ^ (r + 1 - 1) * specialization R d (skew R (psumOrZero R (r + 1)) x)) :
      MvPolynomial (Fin d) R) =
        specialization R d (skew R (psumOrZero R (r + 1)) x) * X i ^ (r + 1 + 1) by
          rw [Nat.add_sub_cancel]; ring,
      demazure_mul_of_rename_eq h (isSymmetric_specialization _ _ _), demazure_X_left_pow,
      Nat.add_sub_cancel]
  rw [sum_congr rfl fun i _ => sum_congr rfl (hpair i),
    sum_sum_psumOrZero_mul_skew hx, map_sum, ← sum_add_distrib]
  simp_rw [sum_comm (t := range N), ← mul_sum]
  rw [smul_sum]
  refine sum_congr rfl fun r _ => ?_
  obtain rfl | hr := eq_or_ne r 0
  · simp
  · rw [← mul_smul_comm, two_nsmul_sum_sum_Ioi_sum_pow_mul_pow d hr, map_mul, map_mul]
    ring

/-- **The stable operator in `d` variables**: `(□(α) x)(X) = D(α) x(X) - (d - 1) ∑ᵢ Xᵢ ∂ᵢ x(X)`,
where `D(α)` is Stanley's operator `TauCeti.Jack.laplaceBeltrami`. -/
theorem specialization_stableLaplaceBeltrami (α : R) (d : ℕ) (x : SymmetricFunction R) :
    specialization R d (stableLaplaceBeltrami α x) =
      laplaceBeltrami α (specialization R d x) -
        ((d : R) - 1) • ∑ i, X i * pderiv i (specialization R d x) := by
  obtain ⟨N, hx⟩ := exists_forall_skew_psumOrZero_eq_zero x
  have hE : ∑ i, X i * pderiv i (specialization R d x) = ∑ r ∈ range N,
      specialization R d (psumOrZero R r * skew R (psumOrZero R r) x) := by
    simp_rw [pderiv_specialization hx, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    obtain _ | r := r
    · simp
    · simp_rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ', ← sum_mul]
      rw [sum_X_pow_eq_specialization_psumOrZero R r.add_one_ne_zero]
      simp
  have hC : ∑ r ∈ range N, (2 * (d : MvPolynomial (Fin d) R) - r - 1) *
      specialization R d (psumOrZero R r * skew R (psumOrZero R r) x) =
      2 • ((d : R) - 1) • ∑ r ∈ range N,
        specialization R d (psumOrZero R r * skew R (psumOrZero R r) x) -
      specialization R d (∑ r ∈ range N, ((r : R) - 1) • (psumOrZero R r *
          skew R (psumOrZero R r) x)) := by
    rw [map_sum, smul_sum, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [map_smul, two_nsmul]
    simp only [Algebra.smul_def, map_sub, map_natCast, map_one]
    ring
  -- twice the right-hand side is the image of the sum defining `2 □(α) x`
  rw [stableLaplaceBeltrami_apply α hx, map_smul, ← sub_eq_zero]
  suffices h : (2 : R) • (laplaceBeltrami α (specialization R d x) -
      ((d : R) - 1) • ∑ i, X i * pderiv i (specialization R d x)) = specialization R d
        (α • ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R (r + s) *
            skew R (psumOrZero R r) (skew R (psumOrZero R s) x) +
          ∑ r ∈ range N, ∑ s ∈ range N, psumOrZero R r * psumOrZero R s *
            skew R (psumOrZero R (r + s)) x +
          (α - 1) • ∑ r ∈ range N, ((r : R) - 1) •
            (psumOrZero R r * skew R (psumOrZero R r) x)) by
    rw [← h, smul_smul, invOf_mul_self, one_smul, sub_self]
  rw [ofNat_smul_eq_nsmul, smul_sub, laplaceBeltrami_apply, smul_add, smul_comm 2 α,
    two_nsmul_sum_X_sq_mul_hasseDeriv hx, two_nsmul_sum_sum_Ioi_demazure hx, hE, hC]
  simp only [map_add, map_smul]
  module

/-- The stable Laplace–Beltrami operator is compatible with a change of coefficients, which acts
on the parameter `α` as well. -/
@[simp]
theorem stableLaplaceBeltrami_map {S : Type*} [CommRing S] [Invertible (2 : S)] (f : R →+* S)
    (α : R) (x : SymmetricFunction R) :
    stableLaplaceBeltrami (f α) (SymmetricFunction.map f x) =
      SymmetricFunction.map f (stableLaplaceBeltrami α x) := by
  refine ext_specialization fun d => ?_
  simp [specialization_stableLaplaceBeltrami, pderiv_map, MvPolynomial.smul_eq_C_mul]

/-- **The stable operator in `d` variables, in degree `n`**:
`(□(α) f)(X) = D(α) f(X) - (d - 1) n f(X)`, since the Euler operator `∑ᵢ Xᵢ ∂ᵢ` is multiplication
by `n` in degree `n`. -/
theorem specialization_stableLaplaceBeltrami_of (α : R) (d : ℕ) {n : ℕ}
    (f : stableSymmetricSubmodule R n) :
    specialization R d (stableLaplaceBeltrami α (DirectSum.of _ n f)) =
      laplaceBeltrami α (specialization R d (DirectSum.of _ n f)) -
        (((d : R) - 1) * n) • specialization R d (DirectSum.of _ n f) := by
  have hf := mem_summand_iff_forall_isHomogeneous_specialization.1
    (DirectSum.of_mem_summand (R := R) n f) d
  rw [specialization_stableLaplaceBeltrami, hf.sum_X_mul_pderiv, mul_smul, Nat.cast_smul_eq_nsmul]

/-- **The stable Laplace–Beltrami operator preserves the degree**: for `f` of degree `n`, the
component of `□(α) f` in degree `n`, placed back in `Λ_R`, is `□(α) f`. -/
@[simp]
theorem of_stableLaplaceBeltrami_of_apply (α : R) {n : ℕ} (f : stableSymmetricSubmodule R n) :
    DirectSum.of (fun k => stableSymmetricSubmodule R k) n
        (stableLaplaceBeltrami α (DirectSum.of _ n f) n) =
      stableLaplaceBeltrami α (DirectSum.of _ n f) := by
  refine ext_specialization fun d => ?_
  have hf := mem_summand_iff_forall_isHomogeneous_specialization.1
    (DirectSum.of_mem_summand (R := R) n f) d
  have hD : (specialization R d
      (stableLaplaceBeltrami α (DirectSum.of _ n f))).IsHomogeneous n := by
    rw [specialization_stableLaplaceBeltrami_of, ← mem_homogeneousSubmodule]
    exact sub_mem (laplaceBeltrami_isHomogeneous α hf) (Submodule.smul_mem _ _ hf)
  rw [specialization_of, ← homogeneousComponent_specialization, homogeneousComponent_eq_self hD]

/-- **Eigenvectors of the stable operator are detected in `d ≥ n` variables**: a symmetric function
`f` of degree `n` satisfies `□(α) f = c f` exactly when `D(α) f(X) = (c + (d - 1) n) f(X)` in `d`
variables. For `d < n` the right side may hold only because `f(X)` vanishes. -/
theorem stableLaplaceBeltrami_of_eq_smul_iff (α c : R) {d n : ℕ} (hn : n ≤ d)
    (f : stableSymmetricSubmodule R n) :
    stableLaplaceBeltrami α (DirectSum.of _ n f) = c • DirectSum.of _ n f ↔
      laplaceBeltrami α (specialization R d (DirectSum.of _ n f)) =
        (c + ((d : R) - 1) * n) • specialization R d (DirectSum.of _ n f) := by
  have h : specialization R d (stableLaplaceBeltrami α (DirectSum.of _ n f)) =
      specialization R d (c • DirectSum.of _ n f) ↔
      laplaceBeltrami α (specialization R d (DirectSum.of _ n f)) =
        (c + ((d : R) - 1) * n) • specialization R d (DirectSum.of _ n f) := by
    rw [specialization_stableLaplaceBeltrami_of, map_smul, sub_eq_iff_eq_add, add_smul]
  rw [← h]
  refine ⟨congrArg _, fun he => ?_⟩
  have hc : c • DirectSum.of (fun k => stableSymmetricSubmodule R k) n f =
      DirectSum.of (fun k => stableSymmetricSubmodule R k) n (c • f) :=
    (DirectSum.of_smul ..).symm
  rw [← of_stableLaplaceBeltrami_of_apply, hc] at he ⊢
  rw [specialization_of, specialization_of] at he
  rw [stableSymmetricProj_injective hn (Subtype.ext he)]

/-- **The stable Laplace–Beltrami operator is triangular on the monomial symmetric functions**:
`□(α) m_λ = ∑_μ c_μ m_μ` with coefficients `c_μ` that vanish unless `λ` dominates `μ`, and diagonal
coefficient `c_λ = α n(λ') - n(λ)`, the `α`-content sum of `λ`. -/
theorem exists_sum_smul_of_stableMsymm_eq_stableLaplaceBeltrami_of_stableMsymm (α : R) {n : ℕ}
    (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = (YoungDiagram.ofPartition lam).jackContentSum α ∧
      ∑ μ, c μ • DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n (stableMsymm R μ) =
        stableLaplaceBeltrami α (DirectSum.of _ n (stableMsymm R lam)) := by
  classical
  obtain ⟨c, hc, hclam, h⟩ := exists_sum_smul_msymm_eq_laplaceBeltrami_msymm (N := n) α lam
  refine ⟨c - Pi.single lam (((n : R) - 1) * n), fun μ hμ ↦ ?_, by simp [hclam], ?_⟩
  · obtain rfl | hne := eq_or_ne μ lam
    · exact μ.dominates_refl
    · exact hc μ (by simpa [hne] using hμ)
  · -- Compare the two sides in `n` variables.
    rw [← of_stableLaplaceBeltrami_of_apply]
    simp only [← DirectSum.of_smul, ← map_sum]
    refine congrArg _ (stableSymmetricProj_injective le_rfl (Subtype.ext ?_))
    rw [← specialization_of n (stableLaplaceBeltrami α _ n), of_stableLaplaceBeltrami_of_apply,
      specialization_stableLaplaceBeltrami_of, specialization_of,
      coe_stableSymmetricProj_stableMsymm, ← h]
    simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply]

end Specialization

/-! ### The operator in a fixed degree -/

section Degree

variable {n : ℕ}

/-- **The stable Laplace–Beltrami operator `□(α)` on the symmetric functions of degree `n`**: the
restriction of `TauCeti.Jack.stableLaplaceBeltrami α`, which preserves the degree
(`TauCeti.Jack.of_degreeLaplaceBeltrami`). -/
noncomputable def degreeLaplaceBeltrami (α : R) (n : ℕ) :
    Module.End R (stableSymmetricSubmodule R n) :=
  DirectSum.Block.restrict R (fun k ↦ stableSymmetricSubmodule R k) n n (stableLaplaceBeltrami α)

/-- `□(α)` in degree `n` is the degree-`n` component of `□(α)` on `Λ_R`. -/
theorem degreeLaplaceBeltrami_apply (α : R) (f : stableSymmetricSubmodule R n) :
    degreeLaplaceBeltrami α n f = stableLaplaceBeltrami α (DirectSum.of _ n f) n := by
  rw [degreeLaplaceBeltrami, DirectSum.Block.restrict_apply, DirectSum.Block.inclusion_eq_lof,
    DirectSum.lof_eq_of, DirectSum.apply_eq_component R]

/-- `□(α)` in degree `n`, viewed in `Λ_R`, is `□(α)` on `Λ_R`. -/
@[simp]
theorem of_degreeLaplaceBeltrami (α : R) (f : stableSymmetricSubmodule R n) :
    DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) n (degreeLaplaceBeltrami α n f) =
      stableLaplaceBeltrami α (DirectSum.of _ n f) := by
  rw [degreeLaplaceBeltrami_apply, of_stableLaplaceBeltrami_of_apply]

/-- **The eigenvectors of `□(α)` in degree `n`** are the symmetric functions of degree `n` that are
eigenvectors of `□(α)` on `Λ_R`. -/
theorem degreeLaplaceBeltrami_eq_smul_iff {α c : R} {f : stableSymmetricSubmodule R n} :
    degreeLaplaceBeltrami α n f = c • f ↔
      stableLaplaceBeltrami α (DirectSum.of _ n f) = c • DirectSum.of _ n f := by
  rw [← of_degreeLaplaceBeltrami, ← DirectSum.of_smul, (DirectSum.of_injective n).eq_iff]

/-- `□(α)` in degree `n` is compatible with a change of coefficients, which acts on the parameter
`α` as well. -/
@[simp]
theorem stableSymmetricMap_degreeLaplaceBeltrami {S : Type*} [CommRing S] [Invertible (2 : S)]
    (φ : R →+* S) (α : R) (f : stableSymmetricSubmodule R n) :
    stableSymmetricMap φ n (degreeLaplaceBeltrami α n f) =
      degreeLaplaceBeltrami (φ α) n (stableSymmetricMap φ n f) := by
  rw [degreeLaplaceBeltrami_apply, degreeLaplaceBeltrami_apply, ← SymmetricFunction.map_apply,
    ← stableLaplaceBeltrami_map, SymmetricFunction.map_of]

private theorem exists_sum_smul_stableMsymmBasis_eq_degreeLaplaceBeltrami (α : R)
    (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = (YoungDiagram.ofPartition lam).jackContentSum α ∧
      ∑ μ, c μ • stableMsymmBasis R n μ = degreeLaplaceBeltrami α n (stableMsymm R lam) := by
  have h := exists_sum_smul_of_stableMsymm_eq_stableLaplaceBeltrami_of_stableMsymm α lam
  simpa only [← of_degreeLaplaceBeltrami, ← DirectSum.of_smul, ← map_sum,
    (DirectSum.of_injective n).eq_iff, ← stableMsymmBasis_apply] using h

/-- **The coordinates of `□(α) m_λ` vanish off the partitions dominated by `λ`.** -/
@[simp]
theorem stableMsymmBasis_repr_degreeLaplaceBeltrami_stableMsymm_eq_zero (α : R)
    {lam μ : n.Partition} (h : ¬ lam.Dominates μ) :
    (stableMsymmBasis R n).repr (degreeLaplaceBeltrami α n (stableMsymm R lam)) μ = 0 := by
  obtain ⟨c, hc, -, hsum⟩ := exists_sum_smul_stableMsymmBasis_eq_degreeLaplaceBeltrami α lam
  rw [← hsum, Module.Basis.repr_sum_self]
  exact not_imp_comm.1 (hc μ) h

/-- **The diagonal coordinate of `□(α) m_λ`** is the `α`-content sum `α n(λ') - n(λ)`. -/
@[simp]
theorem stableMsymmBasis_repr_degreeLaplaceBeltrami_stableMsymm_self (α : R)
    (lam : n.Partition) :
    (stableMsymmBasis R n).repr (degreeLaplaceBeltrami α n (stableMsymm R lam)) lam =
      (YoungDiagram.ofPartition lam).jackContentSum α := by
  obtain ⟨c, -, hclam, hsum⟩ := exists_sum_smul_stableMsymmBasis_eq_degreeLaplaceBeltrami α lam
  rw [← hsum, Module.Basis.repr_sum_self, hclam]

end Degree

end TauCeti.Jack
