/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.KrullDimension.LocalRing
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Associated elements and principal ideals in local rings

Unlike in general rings with zero divisors (e.g. `x` and `x * z` in `k[x, z] ⧸ (x * (1 - z ^ 2))`),
mutual divisibility in any local ring characterizes `Associated` with no domain or commutativity
hypothesis (`associated_of_dvd_dvd`, `associated_iff_dvd_dvd`), and in a commutative local ring two
elements generate the same principal ideal iff associated (`span_singleton_eq_span_singleton`).
Thus invariants defined from a generator of a principal ideal of a local ring (such as its maximal
ideal) are independent of the generator once invariant under unit multiples. Sufficiently close
adic approximations also give associated elements when the ideal of approximation lies in the
radical of the principal ideal.
-/

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

section Ring

variable {R : Type*} [Ring R] [IsLocalRing R]

/-- In a local ring, two elements that divide each other on the right are associated, with no
domain or commutativity hypothesis. -/
theorem associated_of_dvd_dvd {a b : R} (hab : a ∣ b) (hba : b ∣ a) : Associated a b := by
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := hab, hba
  by_cases hc : IsUnit c
  · exact ⟨hc.unit, rfl⟩
  · have hu := (isUnit_or_isUnit_one_sub_self (c * d)).resolve_left
      fun h ↦ hc (isUnit_of_mul_isUnit_left h)
    obtain rfl : a = 0 :=
      hu.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, ← mul_assoc, ← hd, sub_self])
    rw [zero_mul]

/-- In a local ring, two elements are associated if and only if each divides the other. -/
theorem associated_iff_dvd_dvd {a b : R} : Associated a b ↔ a ∣ b ∧ b ∣ a :=
  ⟨fun h ↦ ⟨h.dvd, h.symm.dvd⟩, fun ⟨hab, hba⟩ ↦ associated_of_dvd_dvd hab hba⟩

end Ring

/-- In a commutative local ring, two elements generate the same principal ideal if and only if
they are associated. -/
theorem span_singleton_eq_span_singleton {R : Type*} [CommRing R] [IsLocalRing R] {a b : R} :
    Ideal.span {a} = Ideal.span {b} ↔ Associated a b := by
  rw [le_antisymm_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, and_comm, ← associated_iff_dvd_dvd]

/-- In a commutative local ring, if a finitely generated ideal `I` is contained in the radical of
`(a)` and in the maximal ideal, then sufficiently high `I`-adic perturbations of `a` are
associated to `a`. Generalizes `exists_unit_of_sub_mem` from GromovWitten,
`GromovWitten/Algebra/SemilocalMoving.lean` (Apache 2.0), the local input to approximation of
rational sections needed for first Chern class descent. -/
theorem exists_pow_associated_of_le_radical_span_singleton {R : Type*} [CommRing R]
    [IsLocalRing R] (I : Ideal R) (hfg : I.FG) (hI : I ≤ maximalIdeal R) (a : R)
    (ha : I ≤ (Ideal.span {a}).radical) :
    ∃ n : ℕ, ∀ c : R, c - a ∈ I ^ n → Associated a c := by
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ha hfg
  refine ⟨n + 1, fun c hc ↦ ?_⟩
  have hpow : I ^ (n + 1) ≤ Ideal.span {a} * I := by
    rw [pow_succ]
    exact Ideal.mul_mono_left hn
  obtain ⟨z, hz, hza⟩ := Ideal.mem_span_singleton_mul.mp (hpow hc)
  have hneg : -z ∈ nonunits R := (maximalIdeal R).neg_mem (hI hz)
  have hunit : IsUnit (1 + z) := by
    simpa using isUnit_one_sub_self_of_mem_nonunits (-z) hneg
  refine ⟨hunit.unit, ?_⟩
  rw [hunit.unit_spec, mul_add, mul_one, hza]
  abel

/-- In a local domain of dimension at most one with finitely generated maximal ideal, sufficiently
high maximal-ideal adic approximations to a nonzero element are associates of that element. -/
theorem exists_pow_maximalIdeal_associated_of_ringKrullDim_le_one {R : Type*} [CommRing R]
    [IsLocalRing R] [IsDomain R] (hdim : ringKrullDim R ≤ 1)
    (hfg : (maximalIdeal R).FG) (a : R) (ha : a ≠ 0) :
    ∃ n : ℕ, ∀ c : R, c - a ∈ maximalIdeal R ^ n → Associated a c := by
  apply exists_pow_associated_of_le_radical_span_singleton _ hfg le_rfl
  by_cases ham : a ∈ maximalIdeal R
  · rw [TauCeti.radical_span_singleton_eq_maximalIdeal_of_ringKrullDim_le_one hdim ham ha]
  · have hu : IsUnit a := not_not.mp ham
    rw [Ideal.span_singleton_eq_top.mpr hu, Ideal.radical_top]
    exact le_top

end TauCeti.IsLocalRing
