/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.FiniteEtaleSplit.Root
public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Huber.Henselian.IsHenselian
import TauCeti.RingTheory.Huber.UnitGroup
import TauCeti.Topology.Algebra.Ring.Subring

/-!
# A pseudouniformizer whose p-th power divides p

In a complete Hausdorff Tate ring without nonsplit finite étale covers, suppose that an integer
`p > 1` is topologically nilpotent. Following Scholze, *Étale cohomology of diamonds*, §15,
proof of Lemma 15.3, we solve `X^(p^n) = ϖ₀ (1 + X)` for a pseudouniformizer `ϖ₀`.
Choosing `n ≥ 1` with `ϖ₀ ∣ p^n` in `R°` and `p * n < p^n` ensures that the quotient by the p-th
power of the new pseudouniformizer is topologically nilpotent,
as in Berkeley Lecture 10, Lemma 10.1.6.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Lemma 15.3.
* P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Lemma 10.1.6.
* The root equation is a specialization of `TauCeti.Huber.exists_pow_sub_mul_eq`.
-/

public section

namespace TauCeti.Huber

variable {R : Type*} [CommRing R]

/-- Let `w` be a pseudouniformizer in `R°` of a henselian nonarchimedean ring `R`.
If `n ≥ 1`, `w ∣ p^n` in `R°` and `p * n < p^n`, then every solution `x ∈ R°` of
`x^(p^n) = w * (1 + x)` is a pseudouniformizer. The factor `1 + x` is a unit
of the power-bounded subring and the quotient of `p` by `x^p` is topologically nilpotent. -/
theorem isPseudoUniformizer_of_pow_eq_mul_one_add
    [TopologicalSpace R] [NonarchimedeanRing R] [IsHenselian R]
    {p n : ℕ} (hn0 : n ≠ 0) (hpn : p * n < p ^ n) {w x : powerBoundedSubring R}
    (hw : IsPseudoUniformizer (w : R)) (hdiv : w ∣ (p : powerBoundedSubring R) ^ n)
    (hx : x ^ (p ^ n) = w * (1 + x)) :
    IsPseudoUniformizer (x : R) ∧ IsUnit (1 + x) ∧
      ∃ y : powerBoundedSubring R, (p : powerBoundedSubring R) = x ^ p * y ∧
        IsTopologicallyNilpotent (y : R) := by
  have hd : p ^ n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hpn).ne'
  have ht : IsTopologicallyNilpotent (x : R) := by
    apply (isTopologicallyNilpotent_pow_iff hd).mp
    rw [← Subring.coe_pow, hx, Subring.coe_mul, mul_comm]
    exact (mem_powerBoundedSubring.mp (1 + x).property).isTopologicallyNilpotent_mul
      hw.isTopologicallyNilpotent
  have hu := ht.isUnit_one_add_powerBoundedSubring
  have hunit : IsUnit (x : R) := by
    apply (isUnit_pow_iff hd).mp
    rw [← Subring.coe_pow, hx, Subring.coe_mul]
    exact hw.isUnit.mul (hu.map (powerBoundedSubring R).subtype)
  refine ⟨isPseudoUniformizer_iff.mpr ⟨hunit, ht⟩, hu, ?_⟩
  -- Divide in the ambient ring first. The exponent gap makes the quotient nilpotent
  -- in the topological sense, so it belongs to the power-bounded subring.
  have hdvd : x ^ (p ^ n) ∣ (p : powerBoundedSubring R) ^ n := by
    rw [hx]
    exact hu.mul_right_dvd.mpr hdiv
  obtain ⟨a, ha⟩ := hdvd
  obtain ⟨y, hy⟩ := (hunit.pow p).dvd (a := (p : R))
  have he : y ^ n = (a : R) * (x : R) ^ (p ^ n - p * n) := by
    apply (hunit.pow (p * n)).mul_left_cancel
    calc
      _ = (p : R) ^ n := by rw [pow_mul, ← mul_pow, ← hy]
      _ = ((x ^ (p ^ n) * a : powerBoundedSubring R) : R) := by
        rw [← ha, Subring.coe_pow, Subring.coe_natCast]
      _ = _ := by
        rw [Subring.coe_mul, Subring.coe_pow, mul_left_comm ((x : R) ^ (p * n)),
          ← pow_add, Nat.add_sub_of_le hpn.le, mul_comm]
  have hnil : IsTopologicallyNilpotent y := by
    apply (isTopologicallyNilpotent_pow_iff hn0).mp
    rw [he]
    exact (mem_powerBoundedSubring.mp a.property).isTopologicallyNilpotent_mul
      (ht.pow (Nat.sub_ne_zero_of_lt hpn))
  refine ⟨⟨y, mem_powerBoundedSubring.mpr (.of_isTopologicallyNilpotent hnil)⟩, ?_, hnil⟩
  apply Subtype.ext
  rw [Subring.coe_natCast, Subring.coe_mul, Subring.coe_pow]
  exact hy

variable [UniformSpace R] [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]

/-- A complete Hausdorff Tate ring with no nonsplit finite étale covers admits a
pseudouniformizer whose p-th power divides the topologically nilpotent integer `p > 1` in
the power-bounded subring, with topologically nilpotent quotient. -/
theorem exists_isPseudoUniformizer_pow_dvd_natCast [IsTopologicalRing R] [IsTateRing R]
    [IsFiniteEtaleSplit R] {p : ℕ} (hp : 1 < p)
    (ht : IsTopologicallyNilpotent (p : R)) :
    ∃ x y : powerBoundedSubring R, IsPseudoUniformizer (x : R) ∧
      (p : powerBoundedSubring R) = x ^ p * y ∧ IsTopologicallyNilpotent (y : R) := by
  obtain ⟨u, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  let w : powerBoundedSubring R :=
    ⟨u, mem_powerBoundedSubring.mpr (.of_isTopologicallyNilpotent hu.isTopologicallyNilpotent)⟩
  obtain ⟨m, hm⟩ := (powerBoundedSubring R).exists_dvd_pow_of_isTopologicallyNilpotent
    (isOpen_powerBoundedSubring R) (a := w) (b := p) hu.isUnit (by rwa [Subring.coe_natCast])
  let n := max (m + 1) 4
  have hn : 4 ≤ n := le_max_right _ _
  have hm' : m + 1 ≤ n := le_max_left _ _
  -- Leave one factor of p in the quotient to obtain topological nilpotence.
  obtain ⟨a, ha⟩ := hm.trans (pow_dvd_pow _ (show m ≤ n - 1 by omega))
  have he : (p : powerBoundedSubring R) ^ n = w * (a * p) := by
    rw [← mul_assoc, ← ha, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hy : IsTopologicallyNilpotent ((a : R) * (p : R)) :=
    (mem_powerBoundedSubring.mp a.property).isTopologicallyNilpotent_mul ht
  have hd : 1 < p ^ n := one_lt_pow₀ hp (by omega)
  have he' : ((p ^ n : ℕ) : R) = (w : R) * ((a : R) * (p : R)) := by
    simpa only [Nat.cast_pow, Subring.coe_pow, Subring.coe_natCast, Subring.coe_mul] using
      congrArg (fun z : powerBoundedSubring R => (z : R)) he
  obtain ⟨x, hx⟩ := exists_pow_sub_mul_eq hd w w hu.isUnit hy he'
  have hx' : x ^ (p ^ n) = w * (1 + x) := by
    rw [mul_add, mul_one]
    exact sub_eq_iff_eq_add.mp hx
  have hlt : n < p ^ (n - 1) := by
    have h : n - 2 < 2 ^ (n - 2) := Nat.lt_two_pow_self
    -- Express the exponent as a successor to use the lower bound for the previous power.
    rw [show n - 1 = n - 2 + 1 by omega, pow_succ]
    have hp2 : 2 ≤ p := hp
    have h' := Nat.pow_le_pow_left hp2 (n - 2)
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul h' hp2)
  have hpn : p * n < p ^ n := by
    calc
      _ < p * p ^ (n - 1) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  obtain ⟨hxu, _, y, hy⟩ :=
    isPseudoUniformizer_of_pow_eq_mul_one_add (by omega) hpn hu ⟨_, he⟩ hx'
  exact ⟨x, y, hxu, hy⟩

end TauCeti.Huber

