/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.Strict
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Data.Nat.GCD
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuationSubring.ValueGroupMap

/-!
# Valuations and strictly henselian rings

Let `A` be a strictly henselian valuation subring of a field `K`, and `m` a natural number
invertible in `A`. Every element of `K` of value `1` is an `m`-th power, and the same holds in an
algebraic extension `L / K`, since the prolongation of `A` to `L` is again strictly henselian.

Suppose moreover that the value group of `A` is generated up to torsion by the value of some
`ϖ ∈ Kˣ`, as it is for a discrete valuation ring and a uniformizer `ϖ`. Then a compatible system of
`m`-power roots of `ϖ` in `L` makes every element of `L` an `m`-th power.

Now let `R` be any strictly henselian local ring. Its units have `n`-th roots for all `n` prime to
the residue characteristic, so every valuation with values in `ℤᵐ⁰` on an `R`-algebra is trivial on
the units of `R`, and hence at most `1` on `R`.

## Main results

* `ValuationSubring.isStrictlyHenselianLocalRing_of_comap_eq`: the prolongation of a strictly
  henselian valuation subring to an algebraic extension is strictly henselian.
* `ValuationSubring.exists_pow_eq_of_valuation_eq_one`: elements of value `1` are `n`-th powers, for
  `n` invertible.
* `ValuationSubring.exists_pow_eq_of_forall_pow_succ_eq`: all elements of `L` are `m`-th powers if
  `L` contains a compatible system of `m`-power roots of `ϖ`.
* `Valuation.map_algebraMap_eq_one_of_isUnit`, `Valuation.map_algebraMap_le_one`: a valuation with
  values in `ℤᵐ⁰` is `1` on the units of a strictly henselian local ring `R`, and at most `1` on
  `R`.
* `Valuation.irreducible_of_map_algebraMap_eq_exp_neg_one`: if `R` is moreover a discrete valuation
  ring, the elements at which such a valuation is `exp (-1)` are uniformizers.
* `Valuation.integers_of_map_algebraMap_eq_exp_neg_one`: if `R` is a discrete valuation ring and the
  algebra is its fraction field, then `R` is the ring of integers of such a valuation.

## References

* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §5.2–5.3.
-/

public section

open TauCeti

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The prolongation of a strictly henselian valuation subring to an algebraic extension is strictly
henselian. -/
theorem isStrictlyHenselianLocalRing_of_comap_eq {B : ValuationSubring L} {A : ValuationSubring K}
    [IsStrictlyHenselianLocalRing A] [Algebra.IsAlgebraic K L]
    (hB : B.comap (algebraMap K L) = A) : IsStrictlyHenselianLocalRing B :=
  -- `B` and `integralClosure A L` are the subtypes of their underlying subrings, which are equal.
  (RingEquiv.subringCongr (toSubring_eq_integralClosure_of_comap_eq
    hB)).symm.isStrictlyHenselianLocalRing (R := integralClosure A L)

/-- In a strictly henselian valuation subring in which `n` is invertible, every element of value `1`
is an `n`-th power. -/
theorem exists_pow_eq_of_valuation_eq_one {B : ValuationSubring L}
    [IsStrictlyHenselianLocalRing B] {n : ℕ} (hn : IsUnit (n : B)) {x : L}
    (hx : B.valuation x = 1) : ∃ y, y ^ n = x := by
  obtain ⟨y, hy⟩ := IsStrictlyHenselianLocalRing.exists_pow_eq hn
    (u := ⟨x, (B.valuation_le_one_iff x).1 hx.le⟩) ((B.valuation_eq_one_iff _).2 hx)
  exact ⟨y, congrArg Subtype.val hy⟩

/-- **Roots over the tame tower.** Let `A` be a strictly henselian valuation subring of `K` in which
`m` is invertible, and `ϖ ∈ Kˣ` an element whose value generates the value group of `A` up to
torsion. If an algebraic extension `L` of `K` contains a compatible system `α₀ = ϖ`,
`αₙ₊₁ ^ m = αₙ` of `m`-power roots of `ϖ`, then every element of `L` is an `m`-th power. -/
theorem exists_pow_eq_of_forall_pow_succ_eq {m : ℕ} {A : ValuationSubring K}
    [IsStrictlyHenselianLocalRing A] [Algebra.IsAlgebraic K L] (hm : IsUnit (m : A))
    {ϖ : Kˣ} (h : ∀ x : K, x ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ ∃ k : ℤ,
      A.valuation x ^ n = A.valuation ϖ ^ k)
    {α : ℕ → L} (hα0 : α 0 = algebraMap K L ϖ) (hα : ∀ n, α (n + 1) ^ m = α n) (x : L) :
    ∃ y, y ^ m = x := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, zero_pow hm0⟩
  obtain ⟨B, hB⟩ := A.exists_comap_eq (algebraMap K L)
  have := isStrictlyHenselianLocalRing_of_comap_eq hB
  have hmB (n : ℕ) : IsUnit ((m ^ n : ℕ) : B) := by
    have := (hm.map ((algebraMap K L).restrict A B fun _ hx ↦ hB.ge hx)).pow n
    simpa using this
  have hϖ : algebraMap K L ϖ ≠ 0 := by simp
  have hα' (n : ℕ) : α n ^ m ^ n = algebraMap K L ϖ := by
    induction n with
    | zero => simp [hα0]
    | succ n ih => rw [pow_succ', pow_mul, hα, ih]
  -- a power `x ^ (d * e)` is a unit times a power of `ϖ`, with `d ∣ m ^ N` and `e` prime to `m`
  obtain ⟨N, hN, k, hk⟩ := exists_valuation_pow_eq_zpow_of_comap_eq hB h hx
  obtain ⟨d, e, hde, ⟨c, hc⟩, he⟩ := Nat.exists_eq_mul_dvd_pow_coprime hN m
  obtain ⟨u, hu⟩ := exists_pow_eq_of_valuation_eq_one (hmB (N + 1))
    (x := (x ^ N / algebraMap K L ϖ ^ k) ^ c) (by simp [hk, hϖ])
  -- so `x ^ e` and the `m`-th power of `t = u * α (N + 1) ^ (k * c)` have the same `m ^ N`-th power
  let t : L := u * α (N + 1) ^ (k * c)
  have ht : (t ^ m) ^ m ^ N = (x ^ e) ^ m ^ N := by
    calc (t ^ m) ^ m ^ N = u ^ m ^ (N + 1) * (α (N + 1) ^ m ^ (N + 1)) ^ (k * c) := by
          rw [← pow_mul, ← pow_succ', mul_pow, ← zpow_natCast (α (N + 1) ^ (k * c)), zpow_comm,
            zpow_natCast]
      _ = x ^ (N * c) := by
          rw [hu, hα', zpow_mul, zpow_natCast, ← mul_pow,
            div_mul_cancel₀ _ (zpow_ne_zero _ hϖ), pow_mul]
      _ = (x ^ e) ^ m ^ N := by
          rw [← pow_mul, hc]
          congr 1
          conv_lhs => rw [hde]
          ring
  have ht0 : t ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ hm0)] at ht
    exact pow_ne_zero _ (pow_ne_zero _ hx) ht.symm
  -- hence they differ by a root of unity, which has value `1` and is an `m`-th power
  have hroot : B.valuation (x ^ e / t ^ m) = 1 :=
    B.valuation.map_eq_one_of_pow_eq_one (pow_ne_zero N hm0) (by
      rw [div_pow, ht, div_self (pow_ne_zero _ (pow_ne_zero _ hx))])
  obtain ⟨z, hz⟩ := exists_pow_eq_of_valuation_eq_one (by simpa using hmB 1) hroot
  have hxe : x ^ e = (z * t) ^ m := by rw [mul_pow, hz, div_mul_cancel₀ _ ht0]
  obtain ⟨y, hy, -⟩ := ((Commute.all _ _).pow_eq_pow_iff_of_coprime he).1 hxe
  exact ⟨y, hy.symm⟩

end ValuationSubring

namespace Valuation

open IsLocalRing
open scoped WithZero

variable {R A : Type*} [CommRing R] [IsStrictlyHenselianLocalRing R] [CommRing A] [Algebra R A]
  (v : Valuation A ℤᵐ⁰)

/-- **Integer-valued valuations are trivial on units.** Let `R` be a strictly henselian local ring.
Every valuation with values in `ℤᵐ⁰` on an `R`-algebra takes the value `1` at the units of `R`: a
unit of `R` has `n`-th roots for infinitely many `n`. -/
theorem map_algebraMap_eq_one_of_isUnit {x : R} (hx : IsUnit x) : v (algebraMap R A x) = 1 := by
  refine TauCeti.eq_one_of_forall_exists_le_pow_eq
    ⟨WithZero.exp (-1), lt_one_iff_le_exp_neg_one.2 le_rfl, fun _ ↦ lt_one_iff_le_exp_neg_one.1⟩
    ((hx.map (algebraMap R A)).map v).ne_zero fun n ↦ ?_
  -- `q * n + 1` is invertible in `R` for the exponential characteristic `q` of the residue field
  obtain ⟨q, hq⟩ := ExpChar.exists (ResidueField R)
  have hn : IsUnit ((q * n + 1 : ℕ) : R) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    cases hq with
    | zero => exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    | prime _ => simp
  obtain ⟨y, rfl⟩ := IsStrictlyHenselianLocalRing.exists_pow_eq hn hx
  exact ⟨_, (Nat.le_mul_of_pos_left n (expChar_pos (ResidueField R) q)).trans (Nat.le_succ _),
    v (algebraMap R A y), by simp⟩

/-- Every valuation with values in `ℤᵐ⁰` on an algebra over a strictly henselian local ring `R` is
at most `1` on `R`. -/
theorem map_algebraMap_le_one (x : R) : v (algebraMap R A x) ≤ 1 := by
  rcases isUnit_or_isUnit_one_sub_self x with hx | hx
  · exact (v.map_algebraMap_eq_one_of_isUnit hx).le
  · -- `x = 1 - (1 - x)` is a difference of units
    have h := v.map_sub (algebraMap R A 1) (algebraMap R A (1 - x))
    rwa [← _root_.map_sub, sub_sub_cancel, v.map_algebraMap_eq_one_of_isUnit isUnit_one,
      v.map_algebraMap_eq_one_of_isUnit hx, max_self] at h

variable {v} in
/-- Let `R` be a strictly henselian discrete valuation ring. If a valuation with values in `ℤᵐ⁰` on
an `R`-algebra takes the value `exp (-1)` at an element `π` of `R`, then `π` is a uniformizer: the
value is not a proper power. -/
theorem irreducible_of_map_algebraMap_eq_exp_neg_one [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : v (algebraMap R A π) = WithZero.exp (-1)) : Irreducible π := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ₀ : π ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ₀ hϖ
  have h : (m : ℤ) * (v (algebraMap R A ϖ)).log = -1 := by
    simpa [v.map_algebraMap_eq_one_of_isUnit u.isUnit] using congrArg WithZero.log hπ
  have hm : m = 1 := by simpa using isUnit_of_dvd_one ((dvd_neg (α := ℤ)).1 ⟨_, h.symm⟩)
  rw [hm, pow_one]
  exact (irreducible_units_mul u).2 hϖ

/-- Let `R` be a strictly henselian discrete valuation ring with fraction field `K`. If a valuation
of `K` with values in `ℤᵐ⁰` takes the value `exp (-1)` at an element of `R`, then `R` is its ring of
integers. -/
theorem integers_of_map_algebraMap_eq_exp_neg_one [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : Valuation K ℤᵐ⁰} {π : R}
    (hπ : v (algebraMap R K π) = WithZero.exp (-1)) : v.Integers R := by
  have h : (IsDiscreteValuationRing.maximalIdeal R).valuation K = v :=
    eq_valuation_of_forall_mem_asIdeal_iff (v.surjective_of_map_eq_exp_neg_one hπ) fun r ↦ by
      rw [IsDiscreteValuationRing.asIdeal_maximalIdeal]
      refine ⟨fun hr ↦ ?_, fun hr hu ↦ hr.ne (v.map_algebraMap_eq_one_of_isUnit hu)⟩
      rw [(irreducible_of_map_algebraMap_eq_exp_neg_one hπ).maximalIdeal_eq,
        Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      rw [map_mul, map_mul, hπ]
      exact mul_lt_one_of_lt_of_le (WithZero.exp_lt_one_iff.2 (by simp)) (v.map_algebraMap_le_one c)
  exact h ▸ IsDiscreteValuationRing.integers_valuation_maximalIdeal K

end Valuation
