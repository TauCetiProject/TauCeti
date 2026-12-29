/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.RootsOfUnity.PPower

/-!
# Adic closeness of roots of unity

If two roots have the same `p ^ e`-th power, then the `p ^ e`-th power of their
difference belongs to `(p)`. This includes pairs whose ratio has order dividing
`p ^ e`, and gives topological nilpotence in any adic topology whose ideal of
definition contains `p`.

The converse holds in a ring separated for an ideal `I` containing `p`. Let `a` be a unit with
`a ^ N = b ^ N` and `N ≠ 0`, and suppose that `a` and `b` are congruent modulo the radical of `I`.
Raising both to the `p`-part of `N` gives `x` and `y` with `x ^ m = y ^ m` and `m` prime to `p`.
The cofactor of `x - y` in `x ^ m - y ^ m` is congruent to the unit `m * x ^ (m - 1)`, so `x - y` is
fixed by an element of the radical, and separation gives `x = y`. Hence two roots of unity are close
exactly when their ratio has `p`-power order. If `B` has a primitive `n`-th root of unity, then a
primitive `m`-th root of unity is close to one of them exactly when `m` and `n` have the same
prime-to-`p` part.

If `ω` solves a cyclotomic equation of order other than one or a prime power, then `1 - ω` is a
unit over any coefficient ring. Such a shift is excluded by an adic topology with a proper ideal
of definition, with no separation hypothesis.

## Main results

* `TauCeti.sub_mem_radical_iff_exists_pow_prime_pow_eq`,
  `IsAdic.isTopologicallyNilpotent_sub_iff_exists_pow_prime_pow_eq`: two roots of unity are close
  exactly when they have a common `p ^ e`-th power.
* `IsPrimitiveRoot.exists_sub_mem_radical_iff_ordCompl_eq`,
  `IsAdic.exists_isTopologicallyNilpotent_sub_iff_ordCompl_eq`: in a ring with a primitive
  `n`-th root of unity, a primitive `m`-th root of unity is close to one of them exactly when `m`
  and `n` have the same prime-to-`p` part.
* `Polynomial.IsRoot.isUnit_one_sub_of_cyclotomic_of_not_isPrimePow`: `1 - ω` is a unit when `ω`
  solves a cyclotomic equation of order other than one or a prime power.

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

variable {p : ℕ} {I : Ideal B} {a b : B}

/-- If `p ∈ I`, two elements with equal `p ^ e`-th powers are congruent modulo the radical
of `I`. -/
theorem sub_mem_radical_of_pow_prime_pow_eq {e : ℕ} (hpI : (p : B) ∈ I) (hp : p.Prime)
    (hab : a ^ p ^ e = b ^ p ^ e) : a - b ∈ I.radical :=
  ⟨p ^ e, (Ideal.span_singleton_le_iff_mem I).mpr hpI (sub_pow_prime_pow_mem_span hp hab)⟩

/-- Let `B` be `I`-adically separated with `p ∈ I`, and let `a` be a unit with `a ^ N = b ^ N`,
`N ≠ 0`. If `a` and `b` are congruent modulo the radical of `I`, then their powers with exponent
the `p`-part of `N` agree, so `b / a` has `p`-power order. -/
theorem pow_ordProj_eq_of_sub_mem_radical [IsHausdorff I B] (hpI : (p : B) ∈ I) (hp : p.Prime)
    (ha : IsUnit a) {N : ℕ} (hN : N ≠ 0) (hab : a ^ N = b ^ N) (hsub : a - b ∈ I.radical) :
    a ^ ordProj[p] N = b ^ ordProj[p] N := by
  let π := Ideal.Quotient.mk I.radical
  have hπ : π a = π b := Ideal.Quotient.eq.mpr hsub
  have hp0 : (p : B ⧸ I.radical) = 0 := by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hpI)
  have hm : IsUnit ((ordCompl[p] N : ℕ) : B ⧸ I.radical) := by
    have := (Nat.coprime_ordCompl hp hN).cast (R := B ⧸ I.radical)
    rwa [hp0, isCoprime_zero_left] at this
  -- The cofactor of `x - y` in `x ^ m - y ^ m = 0` reduces to the unit `m * x ^ (m - 1)`.
  set x := a ^ ordProj[p] N
  set y := b ^ ordProj[p] N
  set S := ∑ i ∈ Finset.range (ordCompl[p] N), x ^ i * y ^ (ordCompl[p] N - 1 - i)
  have hS : S * (x - y) = 0 := by
    rw [geom_sum₂_mul, ← pow_mul, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self, hab, sub_self]
  have hSu : IsUnit (π S) := by
    have hxy : π x = π y := by simp only [x, y, map_pow, hπ]
    rw [RingHom.map_geom_sum₂, ← hxy, geom_sum₂_self]
    exact hm.mul (((ha.pow _).map π).pow _)
  obtain ⟨t, ht⟩ := hSu.exists_left_inv
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine sub_eq_zero.mp (IsHausdorff.eq_zero_of_smul_eq_self (I := I) (r := 1 - s * S) ?_ ?_)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, ht, sub_self]
  · rw [smul_eq_mul, sub_mul, one_mul, mul_assoc, hS, mul_zero, sub_zero]

/-- **Closeness of roots of unity.** Let `B` be `I`-adically separated with `p ∈ I`, and let `a`
be a unit with `a ^ N = b ^ N`, `N ≠ 0`. Then `a` and `b` are congruent modulo the radical of `I`
if and only if they have a common `p ^ e`-th power, that is, `b / a` has `p`-power order. -/
theorem sub_mem_radical_iff_exists_pow_prime_pow_eq [IsHausdorff I B] (hpI : (p : B) ∈ I)
    (hp : p.Prime) (ha : IsUnit a) {N : ℕ} (hN : N ≠ 0) (hab : a ^ N = b ^ N) :
    a - b ∈ I.radical ↔ ∃ e, a ^ p ^ e = b ^ p ^ e :=
  ⟨fun h ↦ ⟨_, pow_ordProj_eq_of_sub_mem_radical hpI hp ha hN hab h⟩,
    fun ⟨_, h⟩ ↦ sub_mem_radical_of_pow_prime_pow_eq hpI hp h⟩

/-- Primitive roots of unity that are congruent modulo the radical of `I` have orders with the
same prime-to-`p` part, if `B` is `I`-adically separated and `p ∈ I`. -/
theorem _root_.IsPrimitiveRoot.ordCompl_eq_of_sub_mem_radical [IsHausdorff I B] {m n : ℕ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hpI : (p : B) ∈ I) (hp : p.Prime) (hsub : a - b ∈ I.radical) :
    ordCompl[p] m = ordCompl[p] n := by
  refine ha.ordCompl_eq_of_pow_prime_pow_eq hb hp
    (pow_ordProj_eq_of_sub_mem_radical hpI hp (ha.isUnit hm) (mul_ne_zero hm hn) ?_ hsub)
  rw [pow_mul, ha.pow_eq_one, one_pow, pow_mul', hb.pow_eq_one, one_pow]

/-- **Matching prime-to-`p` parts.** Let `B` be an `I`-adically separated ring with `p ∈ I` that
has a primitive `n`-th root of unity, and let `a` be a primitive `m`-th root of unity in `B`. Some
primitive `n`-th root of unity is congruent to `a` modulo the radical of `I` if and only if `m` and
`n` have the same prime-to-`p` part. -/
theorem _root_.IsPrimitiveRoot.exists_sub_mem_radical_iff_ordCompl_eq [IsHausdorff I B]
    {m n : ℕ} (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hpI : (p : B) ∈ I) (hp : p.Prime) :
    (∃ a' : B, IsPrimitiveRoot a' n ∧ a - a' ∈ I.radical) ↔ ordCompl[p] m = ordCompl[p] n := by
  refine ⟨fun ⟨_, ha', h⟩ ↦ ha.ordCompl_eq_of_sub_mem_radical ha' hm hn hpI hp h, fun h ↦ ?_⟩
  obtain ⟨a', ha', _, he⟩ := ha.exists_pow_prime_pow_eq_of_ordCompl_eq hb h
  exact ⟨a', ha', sub_mem_radical_of_pow_prime_pow_eq hpI hp he⟩

end TauCeti

namespace IsAdic

variable {B : Type*} [CommRing B] [TopologicalSpace B]

/-- For an adic topology whose ideal of definition contains `p`, two elements with equal
`p ^ e`-th powers have a topologically nilpotent difference. -/
theorem isTopologicallyNilpotent_sub_of_pow_prime_pow_eq {p e : ℕ}
    {I : Ideal B} (hI : IsAdic I) (hpI : (p : B) ∈ I) (hp : p.Prime) {a b : B}
    (hab : a ^ p ^ e = b ^ p ^ e) : IsTopologicallyNilpotent (a - b) :=
  hI.isTopologicallyNilpotent_iff_mem_radical.mpr
    (TauCeti.sub_mem_radical_of_pow_prime_pow_eq hpI hp hab)

/-- **Closeness of roots of unity**, topological form. In a Hausdorff adic topology whose ideal of
definition contains `p`, let `a` be a unit with `a ^ N = b ^ N`, `N ≠ 0`. Then `a - b` is
topologically nilpotent if and only if `a` and `b` have a common `p ^ e`-th power. -/
theorem isTopologicallyNilpotent_sub_iff_exists_pow_prime_pow_eq [T2Space B] {p : ℕ}
    {I : Ideal B} (hI : IsAdic I) (hpI : (p : B) ∈ I) (hp : p.Prime) {a b : B} (ha : IsUnit a)
    {N : ℕ} (hN : N ≠ 0) (hab : a ^ N = b ^ N) :
    IsTopologicallyNilpotent (a - b) ↔ ∃ e, a ^ p ^ e = b ^ p ^ e := by
  have := hI.isHausdorff_iff.mpr ‹_›
  rw [hI.isTopologicallyNilpotent_iff_mem_radical,
    TauCeti.sub_mem_radical_iff_exists_pow_prime_pow_eq hpI hp ha hN hab]

/-- **Matching prime-to-`p` parts**, topological form. Let `B` be a ring with a primitive `n`-th
root of unity and a Hausdorff adic topology whose ideal of definition contains `p`, and let `a` be a
primitive `m`-th root of unity in `B`. Some primitive `n`-th root of unity differs from `a` by a
topologically nilpotent element if and only if `m` and `n` have the same prime-to-`p` part. -/
theorem exists_isTopologicallyNilpotent_sub_iff_ordCompl_eq [T2Space B] {p m n : ℕ}
    {I : Ideal B} (hI : IsAdic I) (hpI : (p : B) ∈ I) (hp : p.Prime) {a b : B}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (hm : m ≠ 0) (hn : n ≠ 0) :
    (∃ a' : B, IsPrimitiveRoot a' n ∧ IsTopologicallyNilpotent (a - a')) ↔
      ordCompl[p] m = ordCompl[p] n := by
  have := hI.isHausdorff_iff.mpr ‹_›
  simp only [hI.isTopologicallyNilpotent_iff_mem_radical,
    ha.exists_sub_mem_radical_iff_ordCompl_eq hb hm hn hpI hp]

end IsAdic

namespace Polynomial.IsRoot

variable {B : Type*} [CommRing B] {n : ℕ} {a : B}

/-- When `a` solves a cyclotomic equation of order other than one or a prime power,
`1 - a` is a unit over any commutative coefficient ring. -/
theorem isUnit_one_sub_of_cyclotomic_of_not_isPrimePow (ha : (cyclotomic n B).IsRoot a)
    (hn₁ : n ≠ 1) (hn : ¬IsPrimePow n) : IsUnit (1 - a) := by
  have he : (cyclotomic n B).eval 1 = 1 :=
    eval_one_cyclotomic_of_not_isPrimePow hn₁ hn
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
