/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Adic closeness of roots of unity

If two roots have the same `p ^ e`-th power, then the `p ^ e`-th power of their
difference belongs to `(p)`. This includes pairs whose ratio has order dividing
`p ^ e`, and gives topological nilpotence in any adic topology whose ideal of
definition contains `p`. If `ω` solves a cyclotomic equation of order other than
one or a prime power, then `1 - ω` is a unit. Such a shift is excluded by an adic
topology with a proper ideal of definition.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), Lemma 5.1.
-/

public section

namespace TauCeti

variable {B : Type*} [CommRing B]

/-- Equality of `p ^ e`-th powers implies that the same power of the difference lies in `(p)`.
In particular this applies to two roots of unity whose ratio has `p ^ e`-th power one. -/
theorem sub_pow_prime_pow_mem_span {p e : ℕ} (hp : p.Prime) {a b : B}
    (hab : a ^ p ^ e = b ^ p ^ e) :
    (a - b) ^ p ^ e ∈ Ideal.span {(p : B)} := by
  let I : Ideal B := Ideal.span {(p : B)}
  let π := Ideal.Quotient.mk I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  -- The quotient can be zero when the image of the prime is a unit.
  by_cases h : Subsingleton (B ⧸ I)
  · exact h.elim _ _
  · let := not_subsingleton_iff_nontrivial.mp h
    have hp0 : (p : B ⧸ I) = 0 := by
      rw [← map_natCast π]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    let : Fact p.Prime := ⟨hp⟩
    let : CharP (B ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    have hπ := congrArg π hab
    simp only [map_pow] at hπ
    have hdiff : π ((a - b) ^ p ^ e) = 0 := by
      rw [map_pow, map_sub, sub_pow_char_pow, hπ, sub_self]
    exact hdiff

end TauCeti

namespace IsAdic

variable {B : Type*} [CommRing B] [TopologicalSpace B]

/-- For an adic topology whose ideal of definition contains `p`, two elements with equal
`p ^ e`-th powers have a topologically nilpotent difference. -/
theorem isTopologicallyNilpotent_sub_of_pow_prime_pow_eq {p e : ℕ}
    {I : Ideal B} (hI : IsAdic I) (hpI : (p : B) ∈ I) (hp : p.Prime) {a b : B}
    (hab : a ^ p ^ e = b ^ p ^ e) : IsTopologicallyNilpotent (a - b) := by
  have hle : Ideal.span {(p : B)} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpI)
  exact hI.isTopologicallyNilpotent_iff_mem_radical.mpr
    (Ideal.mem_radical_iff.mpr ⟨p ^ e, hle (TauCeti.sub_pow_prime_pow_mem_span hp hab)⟩)

end IsAdic

namespace Polynomial.IsRoot

variable {B : Type*} [CommRing B] {n : ℕ} {a : B}

/-- When `a` solves a cyclotomic equation of order other than one or a prime power,
`1 - a` is a unit over any commutative coefficient ring. -/
theorem isUnit_one_sub_of_cyclotomic_of_not_isPrimePow (ha : (cyclotomic n B).IsRoot a)
    (hn₁ : n ≠ 1) (hn : ¬IsPrimePow n) : IsUnit (1 - a) := by
  have he : (cyclotomic n B).eval 1 = 1 := by
    refine eval_one_cyclotomic_not_prime_pow fun hp k hk ↦ ?_
    cases k with
    | zero => exact hn₁ (by simpa using hk.symm)
    | succ k => exact hn ⟨_, k + 1, hp.prime, Nat.succ_pos _, hk⟩
  apply isUnit_of_dvd_one
  simpa only [he, ha.eq_zero, sub_zero] using sub_dvd_eval_sub 1 a (cyclotomic n B)

/-- A cyclotomic root of order other than one or a prime power cannot be translated to one
by a topologically nilpotent shift in an adic topology with proper ideal of definition. -/
theorem not_isTopologicallyNilpotent_one_sub_of_cyclotomic_of_not_isPrimePow
    [TopologicalSpace B] (ha : (cyclotomic n B).IsRoot a)
    (hn₁ : n ≠ 1) (hn : ¬IsPrimePow n) {I : Ideal B} (hI : IsAdic I) (hproper : I ≠ ⊤) :
    ¬IsTopologicallyNilpotent (1 - a) := by
  intro h
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp (hI.isTopologicallyNilpotent_iff_mem_radical.mp h)
  exact hproper (I.eq_top_of_isUnit_mem hk
    ((ha.isUnit_one_sub_of_cyclotomic_of_not_isPrimePow hn₁ hn).pow k))

end Polynomial.IsRoot
