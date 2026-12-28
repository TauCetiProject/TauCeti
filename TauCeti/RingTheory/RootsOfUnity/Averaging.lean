/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# Sums and averages over roots of unity

Let `η` be a primitive `q`-th root of unity in a field `K`, and consider polynomial functions
`z ↦ ∑ m ∈ s, z ^ m • c m` with coefficients in a `K`-module. Averaging over the rotations
`z ↦ η ^ t * z` keeps exactly the monomials whose exponent is divisible by `q`
(`IsPrimitiveRoot.inv_smul_sum_range_sum_pow_smul`). So a polynomial that takes the same value at
all points `η ^ t * z` is, at `z`, a polynomial in `z ^ q`
(`IsPrimitiveRoot.sum_Ioc_pow_smul_eq_of_forall_eq`).

If only `ζ ^ n = 1` is known, the powers `ζ, …, ζ ^ n` are a cyclic rotation of `1, …, ζ ^ (n - 1)`.
So a sum over them does not change (`TauCeti.sum_range_pow_succ_of_pow_eq_one`), and a sum weighted
by the exponents changes by `n` times the value at `1`
(`TauCeti.sum_range_succ_nsmul_pow_succ_of_pow_eq_one`).
-/

public section

namespace TauCeti

variable {M A : Type*} [Monoid M] [AddCommMonoid A] {ζ : M} {n : ℕ}

/-- If `ζ ^ n = 1`, the sum of the values of `f` at `ζ, …, ζ ^ n` is the sum of its values at
`1, …, ζ ^ (n - 1)`. -/
theorem sum_range_pow_succ_of_pow_eq_one (hζ : ζ ^ n = 1) (f : M → A) :
    ∑ a ∈ Finset.range n, f (ζ ^ (a + 1)) = ∑ a ∈ Finset.range n, f (ζ ^ a) := by
  have hper : Function.Periodic (fun a ↦ f (ζ ^ a)) n := fun a ↦ by simp [pow_add, hζ]
  simpa [add_comm] using Finset.sum_range_mul_eq_nsmul_of_periodic hper 1 1

/-- If `ζ ^ n = 1`, the sum of the values of `f` at `ζ, …, ζ ^ n`, weighted by the exponents, is the
corresponding sum over `1, …, ζ ^ (n - 1)` plus `n • f 1`. -/
theorem sum_range_succ_nsmul_pow_succ_of_pow_eq_one (hζ : ζ ^ n = 1) (f : M → A) :
    ∑ a ∈ Finset.range n, (a + 1) • f (ζ ^ (a + 1)) =
      ∑ a ∈ Finset.range n, a • f (ζ ^ a) + n • f 1 := by
  have h := (Finset.sum_range_succ' (fun a ↦ a • f (ζ ^ a)) n).symm.trans
    (Finset.sum_range_succ (fun a ↦ a • f (ζ ^ a)) n)
  simpa [hζ] using h

end TauCeti

namespace IsPrimitiveRoot

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {q : ℕ} {η : K}

/-- Averaging a polynomial over the rotations by the `q`-th roots of unity keeps the monomials
whose exponent is divisible by `q`. -/
theorem inv_smul_sum_range_sum_pow_smul [NeZero q] (hη : IsPrimitiveRoot η q) (s : Finset ℕ)
    (c : ℕ → W) (z : K) :
    (q : K)⁻¹ • ∑ t ∈ Finset.range q, ∑ m ∈ s, (η ^ t * z) ^ m • c m =
      ∑ m ∈ s with q ∣ m, z ^ m • c m := by
  have hq : (q : K) ≠ 0 := hη.neZero'.out
  rw [Finset.sum_comm, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [mul_pow, mul_smul, pow_right_comm η _ m]
  rw [← Finset.sum_smul, hη.sum_range_pow_pow_eq]
  split_ifs
  · exact inv_smul_smul₀ hq _
  · rw [zero_smul, smul_zero]

/-- A polynomial with exponents in `(q * k, N]` that takes the same value at all rotations
`η ^ t * z` of a point `z` is there a polynomial in `z ^ q`, with exponents in `(k, N]`. -/
theorem sum_Ioc_pow_smul_eq_of_forall_eq [NeZero q] (hη : IsPrimitiveRoot η q) (k N : ℕ)
    (c : ℕ → W) (z : K)
    (h : ∀ t < q, ∑ m ∈ Finset.Ioc (q * k) N, (η ^ t * z) ^ m • c m =
      ∑ m ∈ Finset.Ioc (q * k) N, z ^ m • c m) :
    ∑ m ∈ Finset.Ioc (q * k) N, z ^ m • c m =
      ∑ l ∈ Finset.Ioc k N, (z ^ q) ^ l • if q * l ≤ N then c (q * l) else 0 := by
  have hq : (q : K) ≠ 0 := hη.neZero'.out
  have hq' : 0 < q := Nat.pos_of_neZero q
  have havg := hη.inv_smul_sum_range_sum_pow_smul (Finset.Ioc (q * k) N) c z
  rw [Finset.sum_congr rfl fun t ht ↦ h t (Finset.mem_range.1 ht), Finset.sum_const,
    Finset.card_range, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hq] at havg
  rw [havg]
  simp only [smul_ite, smul_zero]
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (q * ·) (fun l hl ↦ ?_) (fun l _ l' _ hll ↦ ?_) (fun m hm ↦ ?_)
    fun l _ ↦ by rw [pow_mul]).symm
  · simp only [Finset.mem_filter, Finset.mem_Ioc] at hl ⊢
    exact ⟨⟨Nat.mul_lt_mul_of_pos_left hl.1.1 hq', hl.2⟩, dvd_mul_right q l⟩
  · exact Nat.eq_of_mul_eq_mul_left hq' hll
  · simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hm
    obtain ⟨⟨h1, h2⟩, l, rfl⟩ := hm
    refine ⟨l, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.lt_of_mul_lt_mul_left h1, (Nat.le_mul_of_pos_left l hq').trans h2⟩, h2⟩

end IsPrimitiveRoot
