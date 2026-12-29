/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup

import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport

/-!
# Selmer classes from the values of a polynomial

Let `R` be a Dedekind domain with fraction field `K`, let `f ∈ K[X]`, and let `a ∈ K` be a root of
`f` whose multiplicity is prime to `n`. If `x ≠ a` is an `S`-integer and `f(x)` is a constant `b`
times an `n`-th power, then `x - a` is an `n`-th power up to finitely many primes that do not
depend on `x`: its class lies in the Selmer group `K(T, n)` for a finite set `T` of primes depending
only on `S`, `f`, `a` and `b`.

Indeed, write `f = (X - a) ^ m * q` with `q(a) ≠ 0`. At a prime `v` outside `T` that divides
`x - a`, the values `q(x)` and `q(a)` agree modulo `v`, so `q(x)` is a unit and the order of `f(x)`
at `v` is `m` times the order of `x - a`. As `m` is prime to `n`, the latter is divisible by `n`.

Over a number field the Selmer group is finite, so `x - a` lies in finitely many classes modulo
`n`-th powers. This is the descent step for the equations `b y ^ n = f(x)`.

## Main results

* `IsDedekindDomain.exists_finset_forall_mk_mem_selmerGroup`: the class of `x - a` lies in
  `K(T, n)`.
-/

public section

open Polynomial WithZero

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The value at a `v`-integral point of a polynomial with `v`-integral coefficients is
`v`-integral. -/
private theorem valuation_eval_le_one {v : HeightOneSpectrum R} {p : K[X]} {x : K}
    (hp : ∀ i, v.valuation K (p.coeff i) ≤ 1) (hx : v.valuation K x ≤ 1) :
    v.valuation K (p.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ ↦ ?_
  rw [map_mul, map_pow]
  exact mul_le_one (hp i) (pow_le_one hx i)

/-- The local step: if `b y ^ n = (x - a) ^ m * (c + (x - a) * s(x))` with `m` prime to `n`, where
`x`, `a` and the coefficients of `s` are integral at `v`, and `c` and `b` (if nonzero) are units at
`v`, then the order of `x - a` at `v` is divisible by `n`. -/
private theorem dvd_log_valuation_sub {v : HeightOneSpectrum R} {s : K[X]} {a b c x y : K}
    {m n : ℕ} (hmn : m.Coprime n) (hxa : x - a ≠ 0)
    (h : b * y ^ n = (x - a) ^ m * (c + (x - a) * s.eval x))
    (hx : v.valuation K x ≤ 1) (ha : v.valuation K a ≤ 1)
    (hs : ∀ i, v.valuation K (s.coeff i) ≤ 1) (hb : b ≠ 0 → v.valuation K b = 1)
    (hc : v.valuation K c = 1) : (n : ℤ) ∣ log (v.valuation K (x - a)) := by
  rcases ((v.valuation K).map_sub_le hx ha).eq_or_lt with h1 | hlt
  · simp [h1]
  -- If `v` divides `x - a`, then the cofactor is a unit at `v`.
  have hq : v.valuation K (c + (x - a) * s.eval x) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, hc]
    rw [hc, map_mul]
    exact mul_lt_one_of_lt_of_le hlt (valuation_eval_le_one hs hx)
  have hb0 : b ≠ 0 := by
    rintro rfl
    have hq0 : c + (x - a) * s.eval x ≠ 0 := fun h0 ↦ by simp [h0] at hq
    exact mul_ne_zero (pow_ne_zero m hxa) hq0 (by rw [← h, zero_mul])
  have hval := congrArg (fun z ↦ log (v.valuation K z)) h
  simp only [map_mul, map_pow, hb hb0, hq, one_mul, mul_one, log_pow, nsmul_eq_mul] at hval
  exact (Nat.isCoprime_iff_coprime.mpr hmn.symm).dvd_of_dvd_mul_left ⟨_, hval.symm⟩

/-- **Descent at a root of a polynomial.** Let `a` be a root of `f ∈ K[X]` whose multiplicity is
prime to `n`, and `S` a finite set of primes. There is a finite set `T` of primes such that for
every `S`-integer `x ≠ a` for which `f(x)` is `b` times an `n`-th power, the class of `x - a` modulo
`n`-th powers lies in the Selmer group `K(T, n)`. -/
theorem exists_finset_forall_mk_mem_selmerGroup (S : Finset (HeightOneSpectrum R))
    {f : K[X]} {a : K} {n : ℕ} (hn : (f.rootMultiplicity a).Coprime n) (b : K) :
    ∃ T : Finset (HeightOneSpectrum R),
      ∀ x ∈ (S : Set (HeightOneSpectrum R)).integer K, ∀ y : K, b * y ^ n = f.eval x →
        ∀ u : Kˣ, (u : K) = x - a →
          (u : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
            selmerGroup (R := R) (S := (T : Set (HeightOneSpectrum R))) (n := n) := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · -- Here `n = 1`, and every class modulo first powers is trivial.
    obtain rfl : n = 1 := by simpa using hn
    exact ⟨S, fun x _ y _ u _ ↦ mk_mem_selmerGroup_iff.mpr fun v _ ↦ by simp⟩
  -- Write `f = (X - a) ^ m * q` and `q = q(a) + (X - a) * s`.
  set m := f.rootMultiplicity a
  set q := f /ₘ (X - C a) ^ m
  set s := q /ₘ (X - C a)
  have hfs (x : K) : f.eval x = (x - a) ^ m * (q.eval a + (x - a) * s.eval x) := by
    have hq : q.eval x = q.eval a + (x - a) * s.eval x := by
      conv_lhs => rw [← modByMonic_add_div q (X - C a)]
      simp [s, modByMonic_X_sub_C_eq_C_eval]
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq f a]
    simp [q, m, ← hq]
  have hqa : q.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hf
  -- Outside `T`, `a` and the coefficients of `s` are integral, and `b` and `q(a)` are units.
  obtain ⟨T₀, hT₀⟩ := Finset.exists_finset_forall_subset_integer (R := R) (insert a s.coeffs)
  have hbf : {v : HeightOneSpectrum R | b ≠ 0 ∧ v.valuation K b ≠ 1}.Finite := by
    by_cases hb : b = 0
    · simp [hb]
    · simpa [hb] using HeightOneSpectrum.finite_setOfPred_valuation_ne_one (R := R) hb
  have hqf := HeightOneSpectrum.finite_setOfPred_valuation_ne_one (R := R) hqa
  refine ⟨S ∪ T₀ ∪ hbf.toFinset ∪ hqf.toFinset, fun x hx y hxy u hu ↦ ?_⟩
  rw [mk_mem_selmerGroup_iff]
  intro v hv
  simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union, not_or,
    Set.mem_ofPred_eq, ne_eq, not_and, not_not, Finset.mem_coe] at hv
  obtain ⟨⟨⟨hvS, hvT⟩, hvb⟩, hvq⟩ := hv
  have hint := hT₀ T₀ subset_rfl
  rw [hu]
  refine dvd_log_valuation_sub hn (hu ▸ u.ne_zero) (hxy.trans (hfs x)) (hx v hvS)
    (hint (Finset.mem_insert_self _ _) v hvT) (fun i ↦ ?_) hvb hvq
  by_cases hi : s.coeff i = 0
  · simp [hi]
  · exact hint (Finset.mem_insert_of_mem (coeff_mem_coeffs hi)) v hvT

end IsDedekindDomain
