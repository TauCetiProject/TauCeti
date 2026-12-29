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
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.RootsOfUnity.PPower

/-!
# Adic closeness of roots of unity

If two roots have the same `p ^ e`-th power, then the `p ^ e`-th power of their
difference belongs to `(p)`. This includes pairs whose ratio has order dividing
`p ^ e`, and gives topological nilpotence in any linear topology, for instance an
adic one, for which `p` is topologically nilpotent.

The converse holds in a ring separated for an ideal `I` whose Jacobson radical contains `p`. Let `a`
be a unit with `a ^ N = b ^ N` and `N ≠ 0`, and suppose that `a` and `b` are congruent modulo the
Jacobson radical of `I`. Raising both to the `p`-part of `N` gives `x` and `y` with `x ^ m = y ^ m`
and `m` prime to `p`. Modulo each power of `I` the difference `x - y` lies in the Jacobson radical
while `m` and `x` are units, so `x ^ m = y ^ m` forces `x` and `y` to be congruent, and separation
gives `x = y`. The same argument applies to the open ideals of a linear topology in which points are
closed. Hence, if `p` lies in the radical of `I`, two roots of unity are congruent modulo that
radical exactly when their ratio has `p`-power order. If `B` has a primitive `n`-th root of unity,
then a primitive `m`-th root of unity is close to one of them exactly when `m` and `n` have the same
prime-to-`p` part.

If `ω` solves a cyclotomic equation of order other than one or a prime power, then `1 - ω` is a
unit over any coefficient ring. Such a shift is excluded by an adic topology with a proper ideal
of definition, with no separation hypothesis.

## Main results

* `TauCeti.pow_ordProj_eq_of_sub_mem_jacobson`: two roots of unity that are congruent modulo the
  Jacobson radical of `I` have the same power with exponent the `p`-part of a common order.
* `TauCeti.sub_mem_radical_iff_exists_pow_prime_pow_eq`,
  `IsTopologicallyNilpotent.sub_iff_exists_pow_prime_pow_eq`: two roots of unity are close exactly
  when they have a common `p ^ e`-th power.
* `IsPrimitiveRoot.exists_sub_mem_radical_iff_ordCompl_eq`,
  `IsPrimitiveRoot.exists_isTopologicallyNilpotent_sub_iff_ordCompl_eq`: in a ring with a primitive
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

/-- If `p` lies in the radical of `I`, two elements with equal `p ^ e`-th powers are congruent
modulo the radical of `I`. -/
theorem sub_mem_radical_of_pow_prime_pow_eq {e : ℕ} (hpI : (p : B) ∈ I.radical) (hp : p.Prime)
    (hab : a ^ p ^ e = b ^ p ^ e) : a - b ∈ I.radical :=
  Ideal.mem_radical_of_pow_mem <|
    (Ideal.span_singleton_le_iff_mem _).mpr hpI (sub_pow_prime_pow_mem_span hp hab)

/-- Let `p ∈ I.jacobson`, and let `a` be a unit with `a ^ N = b ^ N`, `N ≠ 0`. If `a` and `b` are
congruent modulo the Jacobson radical of `I`, then their powers with exponent the `p`-part of `N`
are congruent modulo `I` itself. -/
theorem pow_ordProj_sub_pow_ordProj_mem (hpI : (p : B) ∈ I.jacobson) (hp : p.Prime) (ha : IsUnit a)
    {N : ℕ} (hN : N ≠ 0) (hab : a ^ N = b ^ N) (hsub : a - b ∈ I.jacobson) :
    a ^ ordProj[p] N - b ^ ordProj[p] N ∈ I := by
  let π := Ideal.Quotient.mk I
  have hJ {z : B} (hz : z ∈ I.jacobson) : π z ∈ Ring.jacobson (B ⧸ I) := by
    rwa [← Ideal.jacobson_bot, ← Ideal.mem_comap,
      Ideal.comap_jacobson_of_surjective Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
  have hm : IsUnit ((ordCompl[p] N : ℕ) : B ⧸ I) :=
    Ring.isUnit_natCast_of_coprime_of_mem_jacobson (by simpa using hJ hpI)
      (Nat.coprime_ordCompl hp hN)
  have hxy : π (b ^ ordProj[p] N) - π (a ^ ordProj[p] N) ∈ Ring.jacobson (B ⧸ I) := by
    rw [← map_sub]
    exact hJ (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow b a _) (sub_mem_comm_iff.mp hsub))
  have h := (Ideal.pow_sub_pow_mem_iff_of_sub_mem_jacobson ⊥ hm hxy ((ha.pow _).map π)).mp <| by
    simp only [← map_pow, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self, hab, sub_self, zero_mem]
  exact Ideal.Quotient.eq.mp (sub_eq_zero.mp ((Submodule.mem_bot _).mp h)).symm

/-- Let `B` be `I`-adically separated with `p ∈ I.jacobson`, and let `a` be a unit with
`a ^ N = b ^ N`, `N ≠ 0`. If `a` and `b` are congruent modulo the Jacobson radical of `I`, then
their powers with exponent the `p`-part of `N` agree, so `b / a` has `p`-power order. -/
theorem pow_ordProj_eq_of_sub_mem_jacobson [IsHausdorff I B] (hpI : (p : B) ∈ I.jacobson)
    (hp : p.Prime) (ha : IsUnit a) {N : ℕ} (hN : N ≠ 0) (hab : a ^ N = b ^ N)
    (hsub : a - b ∈ I.jacobson) : a ^ ordProj[p] N = b ^ ordProj[p] N := by
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- The ideals `I` and `I ^ n` have the same radical, hence the same Jacobson radical.
  rw [← Ideal.jacobson_radical_eq_jacobson, ← Ideal.radical_pow I hn,
    Ideal.jacobson_radical_eq_jacobson] at hpI hsub
  exact pow_ordProj_sub_pow_ordProj_mem hpI hp ha hN hab hsub

/-- **Closeness of roots of unity.** Let `B` be `I`-adically separated with `p ∈ I.radical`, and
let `a` be a unit with `a ^ N = b ^ N`, `N ≠ 0`. Then `a` and `b` are congruent modulo the
radical of `I` if and only if they have a common `p ^ e`-th power, that is, `b / a` has `p`-power
order. -/
theorem sub_mem_radical_iff_exists_pow_prime_pow_eq [IsHausdorff I B] (hpI : (p : B) ∈ I.radical)
    (hp : p.Prime) (ha : IsUnit a) {N : ℕ} (hN : N ≠ 0) (hab : a ^ N = b ^ N) :
    a - b ∈ I.radical ↔ ∃ e, a ^ p ^ e = b ^ p ^ e :=
  ⟨fun h ↦ ⟨_, pow_ordProj_eq_of_sub_mem_jacobson (Ideal.radical_le_jacobson hpI) hp ha hN hab
      (Ideal.radical_le_jacobson h)⟩,
    fun ⟨_, h⟩ ↦ sub_mem_radical_of_pow_prime_pow_eq hpI hp h⟩

/-- Primitive roots of unity that are congruent modulo the Jacobson radical of `I` have orders with
the same prime-to-`p` part, if `B` is `I`-adically separated and `p ∈ I.jacobson`. -/
theorem _root_.IsPrimitiveRoot.ordCompl_eq_of_sub_mem_jacobson [IsHausdorff I B] {m n : ℕ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hpI : (p : B) ∈ I.jacobson) (hp : p.Prime) (hsub : a - b ∈ I.jacobson) :
    ordCompl[p] m = ordCompl[p] n := by
  refine ha.ordCompl_eq_of_pow_prime_pow_eq hb hp
    (pow_ordProj_eq_of_sub_mem_jacobson hpI hp (ha.isUnit hm) (mul_ne_zero hm hn) ?_ hsub)
  rw [pow_mul, ha.pow_eq_one, one_pow, pow_mul', hb.pow_eq_one, one_pow]

/-- **Matching prime-to-`p` parts.** Let `B` be an `I`-adically separated ring with
`p ∈ I.radical` that has a primitive `n`-th root of unity, and let `a` be a primitive `m`-th root of
unity in `B`. Some primitive `n`-th root of unity is congruent to `a` modulo the radical of `I` if
and only if `m` and `n` have the same prime-to-`p` part. -/
theorem _root_.IsPrimitiveRoot.exists_sub_mem_radical_iff_ordCompl_eq [IsHausdorff I B]
    {m n : ℕ} (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hpI : (p : B) ∈ I.radical) (hp : p.Prime) :
    (∃ a' : B, IsPrimitiveRoot a' n ∧ a - a' ∈ I.radical) ↔ ordCompl[p] m = ordCompl[p] n := by
  refine ⟨fun ⟨_, ha', h⟩ ↦ ha.ordCompl_eq_of_sub_mem_jacobson ha' hm hn
    (Ideal.radical_le_jacobson hpI) hp (Ideal.radical_le_jacobson h), fun h ↦ ?_⟩
  obtain ⟨a', ha', _, he⟩ := ha.exists_pow_prime_pow_eq_of_ordCompl_eq hb h
  exact ⟨a', ha', sub_mem_radical_of_pow_prime_pow_eq hpI hp he⟩

end TauCeti

section LinearTopology

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsLinearTopology B B] {p : ℕ} {a b : B}

/-- In a linearly topologized ring in which `p` is topologically nilpotent, two elements with equal
`p ^ e`-th powers have a topologically nilpotent difference. -/
theorem IsTopologicallyNilpotent.sub_of_pow_prime_pow_eq {e : ℕ}
    (hpn : IsTopologicallyNilpotent (p : B)) (hp : p.Prime) (hab : a ^ p ^ e = b ^ p ^ e) :
    IsTopologicallyNilpotent (a - b) := by
  refine IsLinearTopology.hasBasis_ideal.tendsto_right_iff.mpr fun J hJ ↦ ?_
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp <| TauCeti.sub_mem_radical_of_pow_prime_pow_eq
    (Ideal.mem_radical_iff.mpr (hpn.exists_pow_mem_of_mem_nhds hJ)) hp hab
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact J.pow_mem_of_pow_mem hk hn

/-- **Closeness of roots of unity**, topological form. In a linearly topologized `T₁` ring in which
`p` is topologically nilpotent, let `a` be a unit with `a ^ N = b ^ N`, `N ≠ 0`. Then `a - b` is
topologically nilpotent if and only if `a` and `b` have a common `p ^ e`-th power. -/
theorem IsTopologicallyNilpotent.sub_iff_exists_pow_prime_pow_eq [T1Space B]
    (hpn : IsTopologicallyNilpotent (p : B)) (hp : p.Prime) (ha : IsUnit a) {N : ℕ} (hN : N ≠ 0)
    (hab : a ^ N = b ^ N) :
    IsTopologicallyNilpotent (a - b) ↔ ∃ e, a ^ p ^ e = b ^ p ^ e := by
  refine ⟨fun h ↦ ⟨N.factorization p, ?_⟩,
    fun ⟨_, h⟩ ↦ hpn.sub_of_pow_prime_pow_eq hp h⟩
  rw [← sub_eq_zero, ← Set.mem_singleton_iff, ← ker_nhds, IsLinearTopology.hasBasis_ideal.ker,
    Set.mem_iInter₂]
  have hrad {J : Ideal B} (hJ : (J : Set B) ∈ nhds 0) {z : B} (hz : IsTopologicallyNilpotent z) :
      z ∈ J.jacobson :=
    Ideal.radical_le_jacobson (Ideal.mem_radical_iff.mpr (hz.exists_pow_mem_of_mem_nhds hJ))
  exact fun J hJ ↦ TauCeti.pow_ordProj_sub_pow_ordProj_mem (hrad hJ hpn) hp ha hN hab (hrad hJ h)

/-- **Matching prime-to-`p` parts**, topological form. Let `B` be a linearly topologized `T₁` ring
with a primitive `n`-th root of unity, in which `p` is topologically nilpotent, and let `a` be a
primitive `m`-th root of unity in `B`. Some primitive `n`-th root of unity differs from `a` by a
topologically nilpotent element if and only if `m` and `n` have the same prime-to-`p` part. -/
theorem IsPrimitiveRoot.exists_isTopologicallyNilpotent_sub_iff_ordCompl_eq [T1Space B] {m n : ℕ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hpn : IsTopologicallyNilpotent (p : B)) (hp : p.Prime) :
    (∃ a' : B, IsPrimitiveRoot a' n ∧ IsTopologicallyNilpotent (a - a')) ↔
      ordCompl[p] m = ordCompl[p] n := by
  refine ⟨fun ⟨a', ha', h⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, he⟩ := (hpn.sub_iff_exists_pow_prime_pow_eq hp (ha.isUnit hm) (mul_ne_zero hm hn)
      (by rw [pow_mul, ha.pow_eq_one, one_pow, pow_mul', ha'.pow_eq_one, one_pow])).mp h
    exact ha.ordCompl_eq_of_pow_prime_pow_eq ha' hp he
  · obtain ⟨a', ha', _, he⟩ := ha.exists_pow_prime_pow_eq_of_ordCompl_eq hb h
    exact ⟨a', ha', hpn.sub_of_pow_prime_pow_eq hp he⟩

end LinearTopology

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
