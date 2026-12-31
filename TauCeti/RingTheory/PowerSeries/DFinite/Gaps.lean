/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.DFinite.PRecursive
public import TauCeti.RingTheory.PowerSeries.DFinite.Subalgebra
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Gaps in P-recursive sequences and D-finite series

Let `k` be a field of characteristic `0` and `K` a commutative `k`-algebra. A recurrence
`∑ i ≤ r, qᵢ(n) a(n + i) = 0` with `q_r ≠ 0` determines `a(n + r)` from the `r` terms before it as
soon as `n` is larger than every natural number that is a root of `q_r`. Hence `r` consecutive
zeros of `a` beyond that point force all later terms to vanish: a P-recursive sequence with
arbitrarily long runs of zeros is eventually zero, and a D-finite series with arbitrarily long gaps
is a polynomial.

This is a way to prove that a series is *not* D-finite. If `K` is nonzero, it applies to
`∑ⱼ X^(b ^ j)` for `b ≥ 2`, so in characteristic `0` not every series over such a `K` is D-finite.
In positive characteristic every series is D-finite, so the hypothesis on the characteristic cannot
be dropped.

## Main results

* `TauCeti.IsPRecursive.exists_forall_eq_zero`: sufficiently far out, a run of zeros of fixed
  length in a P-recursive sequence is followed by zeros only.
* `TauCeti.IsPRecursive.eventuallyEq_zero_iff`: a P-recursive sequence is eventually zero iff it
  has arbitrarily long runs of zeros.
* `PowerSeries.IsDFinite.exists_coe_eq_iff`: a D-finite series is a polynomial iff its
  coefficients have arbitrarily long runs of zeros.
* `TauCeti.not_isPRecursive_indicator_range_pow`: the indicator of the powers of `b ≥ 2`, with
  values in `K ≠ 0`, is not P-recursive.
* `PowerSeries.not_isDFinite_mk_indicator_range_pow`: for `b ≥ 2` and `K ≠ 0`, the series
  `∑ⱼ X^(b ^ j)` over `K` is not D-finite.
* `PowerSeries.dfiniteSubalgebra_eq_top_iff`: every series over `K ≠ 0` is D-finite over a field `k`
  iff `k` has positive characteristic.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, second edition, Cambridge University
  Press, 2024, §6.4, for P-recursive sequences and D-finite series.
-/

public section

open Filter Polynomial

namespace TauCeti

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- **Runs of zeros propagate.** Over a field of characteristic `0`, for every P-recursive sequence
`a` there are `r` and `N` such that `r` consecutive zeros of `a`, starting at an index `n ≥ N`,
force `a m = 0` for every `m ≥ n`. -/
theorem IsPRecursive.exists_forall_eq_zero [CharZero k] {a : ℕ → K} (ha : IsPRecursive k a) :
    ∃ r N : ℕ, ∀ n, N ≤ n → (∀ i < r, a (n + i) = 0) → ∀ m, n ≤ m → a m = 0 := by
  obtain ⟨r, q, hq, h⟩ := isPRecursive_iff.1 ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Polynomial.eventually_atTop_not_isRoot_natCast hq)
  refine ⟨r, N, fun n hn hrun m hm ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d using Nat.stepInduction r with
  | base i hi => exact hrun i hi
  | step d ih =>
    -- The recurrence at `n + d` expresses `a (n + (d + r))` through the `r` terms before it.
    have hd := h (n + d)
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add, Fin.val_last, Nat.add_assoc] at hd
    · exact (smul_eq_zero_iff_right (hN (n + d) (by omega))).1 hd
    · intro i _
      rw [Fin.val_castSucc, Nat.add_assoc, ih i i.isLt, smul_zero]

/-- Over a field of characteristic `0`, a P-recursive sequence is eventually zero exactly when it
has arbitrarily long runs of zeros. -/
theorem IsPRecursive.eventuallyEq_zero_iff [CharZero k] {a : ℕ → K} (ha : IsPRecursive k a) :
    a =ᶠ[atTop] 0 ↔ ∀ L, ∃ n, ∀ i < L, a (n + i) = 0 := by
  refine ⟨fun h L ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := eventually_atTop.1 h
    exact ⟨n, fun i _ ↦ hn (n + i) (Nat.le_add_right n i)⟩
  · obtain ⟨r, N, hrN⟩ := ha.exists_forall_eq_zero
    -- The last `r` terms of a run of `N + r` zeros start at an index at least `N`.
    obtain ⟨n, hn⟩ := h (N + r)
    refine eventually_atTop.2 ⟨n + N, hrN (n + N) (Nat.le_add_left N n) fun i hi ↦ ?_⟩
    rw [Nat.add_assoc]
    exact hn (N + i) (Nat.add_lt_add_left hi N)

/-- Over a field of characteristic `0`, a sequence with infinitely many nonzero terms and
arbitrarily long runs of zeros is not P-recursive. -/
theorem not_isPRecursive_of_infinite_support [CharZero k] {a : ℕ → K}
    (hinf : (Function.support a).Infinite) (hgap : ∀ L, ∃ n, ∀ i < L, a (n + i) = 0) :
    ¬ IsPRecursive k a := fun ha ↦
  hinf <| eventually_cofinite.1 <| Nat.cofinite_eq_atTop ▸ ha.eventuallyEq_zero_iff.2 hgap

variable (k K) in
/-- Over a field `k` of characteristic `0`, the indicator sequence of the powers of an integer
`b ≥ 2`, with values in a nonzero `k`-algebra `K`, is not P-recursive. -/
theorem not_isPRecursive_indicator_range_pow [CharZero k] [Nontrivial K] {b : ℕ} (hb : 1 < b) :
    ¬ IsPRecursive k ((Set.range (b ^ ·)).indicator (1 : ℕ → K)) := by
  refine not_isPRecursive_of_infinite_support ?_ fun L ↦ ⟨b ^ L + 1, fun i hi ↦ ?_⟩
  · simpa [Set.support_indicator, Function.support_one] using
      Set.infinite_range_of_injective (Nat.pow_right_injective hb)
  · -- There is no power of `b` strictly between `b ^ L` and `b ^ (L + 1)`.
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨j, hj⟩
    have hL : L < b ^ L := Nat.lt_pow_self hb
    have hmul : b ^ L * 2 ≤ b ^ (L + 1) := pow_succ b L ▸ Nat.mul_le_mul_left _ hb
    dsimp only at hj
    have h₁ : L < j := (Nat.pow_lt_pow_iff_right hb).1 (by omega)
    have h₂ : j < L + 1 := (Nat.pow_lt_pow_iff_right hb).1 (by omega)
    omega

end TauCeti

namespace PowerSeries

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- Over a field of characteristic `0`, a D-finite series is a polynomial exactly when its
coefficients have arbitrarily long runs of zeros. -/
theorem IsDFinite.exists_coe_eq_iff [CharZero k] {f : K⟦X⟧} (hf : IsDFinite k f) :
    (∃ p : K[X], (p : K⟦X⟧) = f) ↔ ∀ L, ∃ n, ∀ i < L, coeff (n + i) f = 0 := by
  rw [← (isDFinite_iff_isPRecursive.1 hf).eventuallyEq_zero_iff, PowerSeries.exists_coe_eq_iff]
  exact eventually_atTop.symm

variable (k K) in
/-- Over a field `k` of characteristic `0`, the series `∑ⱼ X^(b ^ j)` with coefficients in a
nonzero `k`-algebra `K` is not D-finite for any integer `b ≥ 2`. -/
theorem not_isDFinite_mk_indicator_range_pow [CharZero k] [Nontrivial K] {b : ℕ} (hb : 1 < b) :
    ¬ IsDFinite k (mk ((Set.range (b ^ ·)).indicator (1 : ℕ → K))) :=
  isDFinite_mk_iff_isPRecursive.not.2 (TauCeti.not_isPRecursive_indicator_range_pow k K hb)

/-- Every power series over a nonzero `k`-algebra `K` is D-finite over the field `k` exactly when
`k` has positive characteristic. -/
theorem dfiniteSubalgebra_eq_top_iff [Nontrivial K] :
    dfiniteSubalgebra k K = ⊤ ↔ ¬ CharZero k := by
  refine ⟨fun h _ ↦ not_isDFinite_mk_indicator_range_pow k K one_lt_two <|
    mem_dfiniteSubalgebra.1 <| h ▸ Algebra.mem_top, fun h ↦ ?_⟩
  obtain ⟨p, _, _⟩ := (CharP.exists' k).resolve_left h
  exact Algebra.eq_top_iff.2 fun f ↦ mem_dfiniteSubalgebra.2 (isDFinite_of_charP p f)

/-! ### Examples -/

section Examples

/-- The series `∑ⱼ X^(2 ^ j)` is not D-finite over `ℚ`. -/
example : mk ((Set.range (2 ^ ·)).indicator (1 : ℕ → ℚ)) ∉ dfiniteSubalgebra ℚ ℚ :=
  mem_dfiniteSubalgebra.not.2 (not_isDFinite_mk_indicator_range_pow ℚ ℚ one_lt_two)

/-- Over `ZMod 2` the indicator of the powers of `2` is P-recursive, like every sequence. -/
example : TauCeti.IsPRecursive (ZMod 2) ((Set.range (2 ^ ·)).indicator (1 : ℕ → ZMod 2)) :=
  TauCeti.isPRecursive_of_charP 2 _

end Examples

end PowerSeries
