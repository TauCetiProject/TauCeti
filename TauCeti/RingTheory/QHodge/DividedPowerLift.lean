/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.QDividedPower
public import TauCeti.RingTheory.QHodge.NaiveFiltration
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.RingTheory.Polynomial.QInteger
import TauCeti.RingTheory.PowerSeries.QInteger

/-!
# Lifting the divided power `(x ^ α) ^ p / p` to the naive `q`-Hodge filtration

Let `Q` be a `δ`-ring for a prime `p` with an element `q`, and let `π : Q → D` and `c : Q → K⟦X⟧` be
comparison data for `h = q - 1` in the sense of `TauCeti.QHodge.IsRationalComparison`, with `p`
invertible in `K`. Let `F` be a filtration of `D`, and let `x ∈ Q` and `α ≠ 1` be such that
`π x ^ α ∈ F¹` and `[p]_q` divides `φ (x ^ α)`. This is the situation of the `q`-divided power
envelope `Q` and the divided power envelope `D` of the ideal `(x ^ α)`.

Then `(π x ^ α) ^ p / p`, which has degree `p` in the divided power filtration, lifts to the `p`-th
step of the naive filtration. To construct the lift write `p = (q - 1) ^ (p - 1) a + [p]_q b` and
put

`Γ = φ x - [p]_q b δ x = x ^ p + (q - 1) ^ (p - 1) a δ x`.

The first expression shows that `[p]_q` divides `Γ ^ α`, and the second one that `Γ ^ α` lies in
the `p`-th step, because `α ≠ 1`. As `[p]_q` becomes invertible in `K⟦X⟧`, the quotient
`Γ ^ α / [p]_q` is in the `p`-th step too. It reduces to `(π x ^ α) ^ p / p`, since `[p]_q` reduces
to `p`. For `p = 2` one can take `a = -1` and `b = 1`, and the lift is
`(x ^ 2 - (q - 1) δ x) ^ α / (1 + q)`.

This is the first step of the construction of lifts of all the iterated divided powers of `x ^ α`,
which shows that the naive filtration is a `q`-deformation of the divided power filtration. For
`α = 1` there is in general no such lift.

## Main results

* `TauCeti.QHodge.IsRationalComparison.mem_naiveFiltration_ideal_of_qInteger_mul_eq`: the quotient
  `Γ ^ α / [p]_q` lies in the `p`-th step.
* `TauCeti.QHodge.IsRationalComparison.natCast_mul_apply_of_qInteger_mul_eq`: its reduction.
* `TauCeti.QHodge.IsRationalComparison.exists_mem_naiveFiltration_ideal_natCast_mul_apply_eq`: the
  existence of the lift.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 4.24,
  where a lift is given by a different formula.
* S. Meyer and F. Wagner, *q-Hodge complexes and refined TC⁻*, arXiv:2410.23115v4, §3.2,
  Paragraph 3.15 and Lemma 3.16. The element `Γ` is the element `Γ₁` of the proof of that lemma,
  which constructs lifts of all the iterated divided powers.
-/

public section

open PowerSeries

namespace TauCeti

/-- If `x ^ α ∈ F¹` and `u ∈ Fᵖ⁻¹`, then `(x ^ p + u) ^ α ∈ Fᵖ`, unless `p` or `α` is `1`. For
`α = 1` this fails in general, as `u` lies in `Fᵖ⁻¹` only. -/
theorem AlgFiltration.pow_add_pow_mem {A : Type*} [CommSemiring A] (F : AlgFiltration A)
    {p α : ℕ} (hp : p ≠ 1) (hα : α ≠ 1) {x u : A} (hx : x ^ α ∈ F.ideal 1)
    (hu : u ∈ F.ideal (p - 1)) : (x ^ p + u) ^ α ∈ F.ideal p := by
  have hxpow (k : ℕ) : (x ^ α) ^ k ∈ F.ideal k := by
    simpa using SetLike.pow_mem_graded k hx
  obtain rfl | hp₀ := eq_or_ne p 0
  · simp
  obtain rfl | hα₀ := eq_or_ne α 0
  · simpa using hxpow p
  rw [add_pow]
  refine sum_mem fun i hi ↦ Ideal.mul_mem_right _ _ ?_
  have hi : i ≤ α := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hxi : (x ^ p) ^ i ∈ F.ideal (p * i / α) := by
    have h : (x ^ p) ^ i = (x ^ α) ^ (p * i / α) * x ^ (p * i % α) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, Nat.div_add_mod]
    exact h ▸ Ideal.mul_mem_right _ _ (hxpow _)
  refine F.antitone ?_ (F.mul_mem hxi (SetLike.pow_mem_graded (α - i) hu))
  rw [smul_eq_mul]
  -- It remains to see that `p ≤ ⌊p i / α⌋ + j (p - 1)`, where `j = α - i`.
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  obtain rfl | rfl | hj : j = 0 ∨ j = 1 ∨ 2 ≤ j := by lia
  · simp [Nat.mul_div_cancel p (by lia : 0 < i)]
  · have h2 := Nat.mul_le_mul_right i (by lia : 2 ≤ p)
    have : 1 ≤ p * i / (i + 1) := (Nat.one_le_div_iff i.succ_pos).2 (by lia)
    lia
  · have := Nat.mul_le_mul_right (p - 1) hj
    lia

namespace QHodge

open DeltaRing QCrys

namespace IsRationalComparison

section Unit

variable {Q D K : Type*} [CommRing Q] [CommRing D] [CommRing K] [Algebra D K] {q : Q} {π : Q →+* D}
  {c : Q →+* K⟦X⟧}

/-- If `n` is invertible in `K`, the comparison map sends the `q`-integer `[n]_q` to a unit. -/
theorem isUnit_apply_qInteger (H : IsRationalComparison (q - 1) π c) {n : ℕ}
    (hn : IsUnit (n : K)) : IsUnit (c (qInteger q n)) := by
  have hq : c q = 1 + X := by rw [← H.map_self, map_sub, map_one, add_sub_cancel]
  rwa [map_qInteger, hq, isUnit_qInteger_one_add_X_iff]

end Unit

variable {p : ℕ} [Fact p.Prime] {Q D K : Type*} [CommRing Q] [DeltaRing p Q] [CommRing D]
  [CommRing K] [Algebra D K] {q : Q} {π : Q →+* D} {c : Q →+* K⟦X⟧}
  (H : IsRationalComparison (q - 1) π c) {F : AlgFiltration D}
include H

/-- Write `p = (q - 1) ^ (p - 1) a + [p]_q b`, and let `α ≠ 1` and `π x ^ α ∈ F¹`. If
`[p]_q y = (φ x - [p]_q b δ x) ^ α`, then `y` lies in the `p`-th step of the naive filtration. -/
theorem mem_naiveFiltration_ideal_of_qInteger_mul_eq (hp : IsUnit (p : K)) {α : ℕ}
    (hα : α ≠ 1) {x a b y : Q} (hx : π x ^ α ∈ F.ideal 1)
    (hab : (p : Q) = (q - 1) ^ (p - 1) * a + qInteger q p * b)
    (hy : qInteger q p * y = (frobenius p Q x - qInteger q p * (b * delta p x)) ^ α) :
    y ∈ (naiveFiltration F c).ideal p := by
  have hq : (q - 1) ^ (p - 1) ∈ (naiveFiltration F c).ideal (p - 1) := by
    simpa using SetLike.pow_mem_graded (p - 1) (H.self_mem_naiveFiltration_ideal_one (F := F))
  have hmem := (naiveFiltration F c).pow_add_pow_mem (Fact.out : p.Prime).ne_one hα
    (H.mem_naiveFiltration_ideal_one_of_map_mem (F := F) (x := x ^ α) (by simpa using hx))
    (Ideal.mul_mem_right (a * delta p x) _ hq)
  rw [← frobenius_sub_qInteger_mul_eq hab, ← hy, naiveFiltration_ideal, Ideal.mem_comap, map_mul,
    Ideal.unit_mul_mem_iff_mem _ (H.isUnit_apply_qInteger hp)] at hmem
  rwa [naiveFiltration_ideal, Ideal.mem_comap]

/-- Write `p = (q - 1) ^ (p - 1) a + [p]_q b`. If `[p]_q y = (φ x - [p]_q b δ x) ^ α`, then
`p π y = (π x ^ α) ^ p`. -/
theorem natCast_mul_apply_of_qInteger_mul_eq {α : ℕ} {x a b y : Q}
    (hab : (p : Q) = (q - 1) ^ (p - 1) * a + qInteger q p * b)
    (hy : qInteger q p * y = (frobenius p Q x - qInteger q p * (b * delta p x)) ^ α) :
    (p : D) * π y = (π x ^ α) ^ p := by
  have hq : π q = 1 := by rw [← sub_eq_zero, ← map_one π, ← map_sub, H.map_self_eq_zero]
  have hp : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  have h := congrArg π (hy.trans (congrArg (· ^ α) (frobenius_sub_qInteger_mul_eq hab)))
  simpa [map_qInteger, hq, hp, ← pow_mul, mul_comm p α] using h

/-- **Lifting `(x ^ α) ^ p / p`**: let `α ≠ 1`, `π x ^ α ∈ F¹`, and suppose that `[p]_q` divides
`φ (x ^ α)`. Then the `p`-th step of the naive filtration contains an element `y` with
`p π y = (π x ^ α) ^ p`. If `D` has no `p`-torsion, this determines `π y`. -/
theorem exists_mem_naiveFiltration_ideal_natCast_mul_apply_eq (hp : IsUnit (p : K)) {α : ℕ}
    (hα : α ≠ 1) {x : Q} (hx : π x ^ α ∈ F.ideal 1) (hxq : x ^ α ∈ frobeniusPreimageIdeal p q) :
    ∃ y ∈ (naiveFiltration F c).ideal p, (p : D) * π y = (π x ^ α) ^ p := by
  obtain ⟨a, b, hab⟩ := exists_natCast_eq_sub_one_pow_mul_add_qInteger_mul p q
  obtain ⟨y, hy⟩ := qInteger_dvd_frobenius_sub_pow hxq (b * delta p x)
  exact ⟨y, H.mem_naiveFiltration_ideal_of_qInteger_mul_eq hp hα hx hab hy.symm,
    H.natCast_mul_apply_of_qInteger_mul_eq hab hy.symm⟩

end IsRationalComparison

end QHodge

end TauCeti
