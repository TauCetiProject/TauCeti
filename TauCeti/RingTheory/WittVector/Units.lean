/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.Localization.Away.Basic

import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.Defs

/-!
# The Teichmüller splitting and units of Witt vectors

A Teichmüller representative `[a]` and a Verschiebung `V x` have disjoint supports, so `[a] + V x`
has Witt coordinates `a, x₀, x₁, …`, and every Witt vector is `[x₀] + V (x₁, x₂, …)`
(`WittVector.eq_teichmuller_add_verschiebung_shift`). Expanding a product of two such sums with
the projection formula gives the first Witt coordinate of a product,
`(x y)₁ = x₀ ^ p y₁ + y₀ ^ p x₁ + p x₁ y₁` (`WittVector.mul_coeff_one`), which in characteristic `p`
is `x₀ ^ p y₁ + y₀ ^ p x₁` (`WittVector.mul_coeff_one_charP`); hence
`(x ^ (n + 1))₁ = (n + 1) x₀ ^ (p n) x₁` (`WittVector.pow_succ_coeff_one_charP`) and `(x ^ p)₁ = 0`
(`WittVector.pow_p_coeff_one_charP`).

Over a ring of characteristic `p`, `x` is a unit exactly when its zeroth Witt coordinate `x₀` is a
unit of `R` (`WittVector.isUnit_iff_isUnit_coeff_zero`); the inverse is Mathlib's
`WittVector.mkUnit`. Mathlib states the criterion only over a field
(`WittVector.isUnit_of_coeff_zero_ne_zero`). In characteristic `p` the Verschiebung of `F u` is
`p u`, so a sum `[a] + p u` has Witt coordinates `a` in degree `0` and `u_n ^ p` in degree `n + 1`
(`WittVector.teichmuller_add_p_mul_coeff_succ`).

Consequently `p` lies in the Jacobson radical of `𝕎 R` (`WittVector.p_mem_jacobson`). Since
`x * p = V (F x)` has Witt coordinates `0, x₀ ^ p, x₁ ^ p, …`, `p` is a nonzerodivisor of `𝕎 R`
exactly when `R` is reduced (`WittVector.p_mem_nonZeroDivisors_iff_isReduced`). Over a perfect
ring, where `p ^ n 𝕎 R` consists of the Witt vectors whose first `n` coordinates vanish, `x` is
`p ^ n` times a unit exactly when `x₀ = ⋯ = x_{n-1} = 0` and `xₙ` is a unit
(`WittVector.associated_p_pow_iff`), and `p` is a prime element exactly when `R` is a domain,
since `𝕎 R ⧸ (p) ≅ R` (`WittVector.prime_p_iff_isDomain`).

## Main results

* `WittVector.teichmuller_add_verschiebung_coeff_zero`,
  `WittVector.teichmuller_add_verschiebung_coeff_succ`: the Witt coordinates of `[a] + V x`.
* `WittVector.eq_teichmuller_add_verschiebung_shift`: every Witt vector `x` is
  `[x₀] + V (x.shift 1)`.
* `WittVector.verschiebung_shift_one_of_coeff_zero`: if `x₀ = 0`, then `x = V (x.shift 1)`.
* `WittVector.add_verschiebung_coeff_one`: the first Witt coordinate of `y + V z` is `y₁ + z₀`.
* `WittVector.sub_coeff_zero`: the zeroth Witt coordinate of `x - y` is `x₀ - y₀`.
* `WittVector.iterate_verschiebung_coeff_self`: the `n`-th Witt coordinate of `Vⁿ x` is `x₀`.
* `WittVector.ghostComponent_one`: the first ghost component is `x₀ ^ p + p * x₁`.
* `WittVector.ghostComponent_iterate_verschiebung`: the ghost components of `V^j x` are `0` below
  position `j` and `p ^ j` times those of `x`, shifted by `j`, from position `j` on.
* `WittVector.natCast_dvd_ghostComponent_sub_coeff_zero_pow`: the `n`-th ghost component of `x`
  is `x₀ ^ (p ^ n)` modulo `p`.
* `WittVector.coeff_frobenius_zero`, `WittVector.mul_coeff_one`: the zeroth Witt coordinate of
  `F x` and the first Witt coordinate of `x y`.
* `WittVector.mul_coeff_one_charP`: in characteristic `p`, `(x y)₁ = x₀ ^ p y₁ + y₀ ^ p x₁`.
* `WittVector.pow_succ_coeff_one_charP`, `WittVector.pow_p_coeff_one_charP`: in characteristic `p`,
  `(x ^ (n + 1))₁ = (n + 1) x₀ ^ (p n) x₁` and `(x ^ p)₁ = 0`.
* `WittVector.teichmuller_add_p_mul_coeff_zero`, `WittVector.teichmuller_add_p_mul_coeff_succ`:
  the Witt coordinates of `[a] + p u` in characteristic `p`.
* `WittVector.isUnit_iff_isUnit_coeff_zero`: in characteristic `p`, `x` is a unit iff `x₀` is.
* `WittVector.isLocalHom_constantCoeff`, `WittVector.isLocalRing`: in characteristic `p`, the map
  `x ↦ x₀` is a local homomorphism, and `𝕎 R` is a local ring if `R` is.
* `WittVector.exists_dvd_p_pow_of_isNilpotent_coeff`: in characteristic `p`, a Witt vector whose
  first coordinates are nilpotent and whose next one is a unit divides a power of `p`. So it becomes
  a unit in `𝕎 R[1/p]` (`WittVector.isUnit_algebraMap_away_of_isNilpotent_coeff`).
* `WittVector.map_constantCoeff_eq_top_iff`: in characteristic `p`, an ideal of `𝕎 R` is the unit
  ideal iff its image in `R` is.
* `WittVector.eq_top_iff_forall_perfectField`: for `p = 0` in `R`, an ideal of `𝕎 R` is the unit
  ideal iff its image in `R` is not killed by any map to a perfect field of characteristic `p`.
* `WittVector.isUnit_natCast_iff`: in characteristic `p`, a natural number `n` is a unit of `𝕎 R`
  iff `p ∤ n`.
* `WittVector.isUnit_teichmuller_sub`: in characteristic `p`, `[a] - [b]` is a unit of `𝕎 R` iff
  `a - b` is a unit of `R`.
* `RingHom.injective_comp_teichmuller`: for a field `k` of characteristic `p`, `x ↦ φ [x]` is
  injective for every ring homomorphism `φ` from `𝕎 k` to a nontrivial ring.
* `WittVector.ker_constantCoeff_le_jacobson`: in characteristic `p`, the Witt vectors with `x₀ = 0`
  lie in the Jacobson radical of `𝕎 R`.
* `WittVector.mem_jacobson_iff_coeff_zero_mem_jacobson`: in characteristic `p`, `x` lies in the
  Jacobson radical of `𝕎 R` iff `x₀` lies in that of `R`.
* `WittVector.p_mem_jacobson`: in characteristic `p`, `p` lies in the Jacobson radical of `𝕎 R`.
* `WittVector.p_mem_nonZeroDivisors_iff_isReduced`: in characteristic `p`, `p` is a nonzerodivisor
  of `𝕎 R` iff `R` is reduced.
* `WittVector.p_mem_nonZeroDivisors_of_isReduced`: if `R` is any reduced ring, possibly the zero
  ring, then `p` is a nonzerodivisor of `𝕎 R`.
* `WittVector.isSMulRegular_p_of_isReduced`: if `R` is reduced and `𝕎 R` is an algebra over
  `S`, then the element `p` of `S` is `𝕎 R`-regular.
* `WittVector.faithfulSMul_away_p`, `WittVector.faithfulSMul_away_p_of_perfectRing`: `𝕎 R` embeds
  in `𝕎 R[1/p]` if `R` is reduced, in particular if `R` is perfect for `p`.
* `WittVector.associated_p_pow_iff`: over a perfect ring, `x` is `p ^ n` times a unit iff
  `x₀ = ⋯ = x_{n-1} = 0` and `xₙ` is a unit.
* `WittVector.map_mem_span_p_pow_iff`: for a ring map `f` to a perfect ring with `p = 0`, `W(f) x`
  is divisible by `p ^ n` exactly when `f` kills the first `n` Witt coordinates of `x`.
* `Localization.Away.exists_ideal_awayNatCastMap_mem_span_singleton_zpow_iff`: divisibility of an
  element of `𝕎 A[1/p]` by a power of `p` is a closed condition on `Spec A`, as tested by perfect
  rings.
* `RingHom.injective_of_not_isNilpotent_natCast`: for a perfect field `k` of characteristic `p`,
  any ring homomorphism `φ : 𝕎 k →+* K` is injective when `(p : K)` is not nilpotent.
* `WittVector.prime_p_iff_isDomain`: over a perfect ring, `p` is a prime element of `𝕎 R` iff `R`
  is a domain.

## References

* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Example 6.1.6.

## Provenance

* `RingHom.injective_of_not_isNilpotent_natCast` is adapted and generalized from
  `New.Lift.wittToQpBar_injective` in `grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean` of
  `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
* `WittVector.isUnit_teichmuller_sub` is adapted and generalized from
  `New.Lift.isUnit_teichmuller_sub` in `grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean`
  of the same `grh-lean` commit.
-/

public section

namespace WittVector

universe u

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- The zeroth Witt coordinate of `x - y` is `x₀ - y₀`. -/
theorem sub_coeff_zero (x y : 𝕎 R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (constantCoeff (p := p) (R := R)) x y

/-- The `n`-th Witt coordinate of `Vⁿ x` is the zeroth Witt coordinate of `x`. -/
@[simp]
theorem iterate_verschiebung_coeff_self (x : 𝕎 R) (n : ℕ) :
    (verschiebung^[n] x).coeff n = x.coeff 0 := by
  simpa using iterate_verschiebung_coeff x n 0

/-- The zeroth Witt coordinate of `[a] + V x` is `a`. -/
@[simp]
theorem teichmuller_add_verschiebung_coeff_zero (a : R) (x : 𝕎 R) :
    (teichmuller p a + verschiebung x).coeff 0 = a := by
  rw [add_coeff_zero, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]

/-- The `(n + 1)`-st Witt coordinate of `[a] + V x` is the `n`-th Witt coordinate of `x`: the
Teichmüller representative and the Verschiebung have disjoint supports. -/
@[simp]
theorem teichmuller_add_verschiebung_coeff_succ (a : R) (x : 𝕎 R) (n : ℕ) :
    (teichmuller p a + verschiebung x).coeff (n + 1) = x.coeff n := by
  rw [coeff_add_of_disjoint, teichmuller_coeff_pos p a _ n.succ_pos, verschiebung_coeff_succ,
    zero_add]
  rintro (_ | k)
  · exact .inr (verschiebung_coeff_zero x)
  · exact .inl (teichmuller_coeff_pos p a _ k.succ_pos)

/-- Every Witt vector `x` is `[x₀] + V (x.shift 1)`, where `x.shift 1` has Witt coordinates
`x₁, x₂, …`. -/
theorem eq_teichmuller_add_verschiebung_shift (x : 𝕎 R) :
    x = teichmuller p (x.coeff 0) + verschiebung (x.shift 1) := by
  ext (_ | n)
  · rw [teichmuller_add_verschiebung_coeff_zero]
  · rw [teichmuller_add_verschiebung_coeff_succ, shift_coeff, add_comm]

/-- A Witt vector `x` with vanishing zeroth Witt coordinate is `V (x.shift 1)`. -/
theorem verschiebung_shift_one_of_coeff_zero {x : 𝕎 R} (h : x.coeff 0 = 0) :
    verschiebung (x.shift 1) = x :=
  (eq_iterate_verschiebung (n := 1) fun _ hi ↦ by rwa [Nat.lt_one_iff.1 hi]).symm

/-- The first Witt coordinate of `y + V z` is `y₁ + z₀`. -/
theorem add_verschiebung_coeff_one (y z : 𝕎 R) :
    (y + verschiebung z).coeff 1 = y.coeff 1 + z.coeff 0 := by
  conv_lhs => rw [eq_teichmuller_add_verschiebung_shift y]
  rw [add_assoc, ← map_add, teichmuller_add_verschiebung_coeff_succ, add_coeff_zero, shift_coeff]

/-- The first ghost component of a Witt vector is `x₀ ^ p + p * x₁`. -/
theorem ghostComponent_one (x : 𝕎 R) :
    ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
  simp [ghostComponent_apply, add_comm]

/-- The ghost components of an iterated Verschiebung: `V^j x` has ghost component `p ^ j` times the
`(m - j)`th ghost component of `x` in positions `m ≥ j`, and `0` below. -/
theorem ghostComponent_iterate_verschiebung (x : 𝕎 R) (j m : ℕ) :
    ghostComponent m (verschiebung^[j] x) =
      if j ≤ m then (p : R) ^ j * ghostComponent (m - j) x else 0 := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases m with
    | zero => simp [ghostComponent_zero_verschiebung]
    | succ m =>
      rw [ghostComponent_verschiebung, ih]
      split_ifs with hjm hjm' hjm'
      · rw [pow_succ', mul_assoc, Nat.add_sub_add_right]
      · omega
      · omega
      · rw [mul_zero]

/-- The `n`-th ghost component of a Witt vector `x` is `x₀ ^ (p ^ n)` modulo `p`. -/
theorem natCast_dvd_ghostComponent_sub_coeff_zero_pow (n : ℕ) (x : 𝕎 R) :
    (p : R) ∣ ghostComponent n x - x.coeff 0 ^ p ^ n := by
  rw [ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ', pow_zero, one_mul,
    Nat.sub_zero, add_sub_cancel_right]
  exact Finset.dvd_sum fun i _ ↦ (dvd_pow_self _ i.succ_ne_zero).mul_right _

/-- The zeroth Witt coordinate of `F x` is `x₀ ^ p + p x₁`, the first ghost component of `x`. -/
theorem coeff_frobenius_zero (x : 𝕎 R) :
    (frobenius x).coeff 0 = x.coeff 0 ^ p + p * x.coeff 1 := by
  rw [← ghostComponent_one, ← ghostComponent_frobenius]
  simp [ghostComponent_apply]

/-- The first Witt coordinate of a product: `(x y)₁ = x₀ ^ p y₁ + y₀ ^ p x₁ + p x₁ y₁`. -/
theorem mul_coeff_one (x y : 𝕎 R) :
    (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1 := by
  have ha := eq_teichmuller_add_verschiebung_shift x
  have hb := eq_teichmuller_add_verschiebung_shift y
  generalize x.shift 1 = a at ha
  generalize y.shift 1 = b at hb
  have h : x * y = teichmuller p (x.coeff 0 * y.coeff 0) +
      verschiebung (b * frobenius (teichmuller p (x.coeff 0)) +
        a * frobenius (teichmuller p (y.coeff 0)) + a * (b * (p : 𝕎 R))) := by
    rw [map_add, map_add, verschiebung_mul_frobenius, verschiebung_mul_frobenius,
      ← frobenius_verschiebung, verschiebung_mul_frobenius, map_mul]
    linear_combination y * ha + (teichmuller p (x.coeff 0) + verschiebung a) * hb
  have hx : x.coeff 1 = a.coeff 0 := by rw [ha, teichmuller_add_verschiebung_coeff_succ]
  have hy : y.coeff 1 = b.coeff 0 := by rw [hb, teichmuller_add_verschiebung_coeff_succ]
  rw [h, teichmuller_add_verschiebung_coeff_succ, hx, hy, ← constantCoeff_apply]
  simp only [map_add, map_mul, map_natCast, constantCoeff_apply, coeff_frobenius_zero,
    teichmuller_coeff_zero, teichmuller_coeff_pos p _ 1 one_pos, mul_zero, add_zero]
  ring

section CharP

variable [CharP R p]

/-- In characteristic `p`, the zeroth Witt coordinate of `[a] + p u` is `a`. -/
@[simp]
theorem teichmuller_add_p_mul_coeff_zero (a : R) (u : 𝕎 R) :
    (teichmuller p a + p * u).coeff 0 = a := by
  rw [mul_comm, ← verschiebung_frobenius, teichmuller_add_verschiebung_coeff_zero]

/-- In characteristic `p`, the `(n + 1)`-st Witt coordinate of `[a] + p u` is `u_n ^ p`. -/
@[simp]
theorem teichmuller_add_p_mul_coeff_succ (a : R) (u : 𝕎 R) (n : ℕ) :
    (teichmuller p a + p * u).coeff (n + 1) = u.coeff n ^ p := by
  rw [mul_comm, ← verschiebung_frobenius, teichmuller_add_verschiebung_coeff_succ,
    coeff_frobenius_charP]

/-- In characteristic `p`, the first Witt coordinate of a product is
`(x y)₁ = x₀ ^ p y₁ + y₀ ^ p x₁`. -/
theorem mul_coeff_one_charP (x y : 𝕎 R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  simp [mul_coeff_one]

/-- In characteristic `p`, the first Witt coordinate of `x ^ (n + 1)` is
`(n + 1) x₀ ^ (p n) x₁`. -/
theorem pow_succ_coeff_one_charP (x : 𝕎 R) (n : ℕ) :
    (x ^ (n + 1)).coeff 1 = (n + 1 : ℕ) * x.coeff 0 ^ (p * n) * x.coeff 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_coeff_one_charP, ih, ← constantCoeff_apply, map_pow, constantCoeff_apply]
    push_cast
    ring

/-- In characteristic `p`, the first Witt coordinate of `x ^ p` vanishes. -/
@[simp]
theorem pow_p_coeff_one_charP (x : 𝕎 R) : (x ^ p).coeff 1 = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr hp.out.pos
  simpa [← hn] using pow_succ_coeff_one_charP x n

/-- **Units of Witt vectors in characteristic `p`.** Over a ring `R` of characteristic `p`, a
Witt vector is a unit exactly when its zeroth Witt coordinate is a unit of `R`. -/
theorem isUnit_iff_isUnit_coeff_zero {x : 𝕎 R} : IsUnit x ↔ IsUnit (x.coeff 0) :=
  ⟨fun h ↦ by simpa using h.map (constantCoeff (p := p) (R := R)),
    fun ⟨_, ha⟩ ↦ (mkUnit ha.symm).isUnit⟩

/-- In characteristic `p`, the zeroth Witt coordinate `𝕎 R → R` is a local homomorphism. -/
instance isLocalHom_constantCoeff : IsLocalHom (constantCoeff : 𝕎 R →+* R) :=
  ⟨fun _ h ↦ isUnit_iff_isUnit_coeff_zero.mpr h⟩

/-- In characteristic `p`, the ring of Witt vectors of a local ring is local. For a perfect field
it is even a discrete valuation ring, by Mathlib's `WittVector.isDiscreteValuationRing`. -/
instance isLocalRing [IsLocalRing R] : IsLocalRing (𝕎 R) :=
  (constantCoeff : 𝕎 R →+* R).domain_isLocalRing

/-- Let `R` be a ring of characteristic `p`. A Witt vector `x` over `R` whose coordinates `x_i`, for
`i < n`, are nilpotent and whose coordinate `x_n` is a unit divides a power of `p`. -/
theorem exists_dvd_p_pow_of_isNilpotent_coeff {x : 𝕎 R} {n : ℕ}
    (hx : ∀ i < n, IsNilpotent (x.coeff i)) (hxn : IsUnit (x.coeff n)) :
    ∃ N : ℕ, x ∣ (p : 𝕎 R) ^ N := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ i < n, x.coeff i ^ k = 0 := by
    choose! e he using hx
    exact ⟨∑ i ∈ Finset.range n, e i, fun i hi ↦ pow_eq_zero_of_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)) (he i hi)⟩
  -- For `j = n + k` the vector `F ^ j x` is `p ^ n` times a unit `z`, with inverse `w`. It follows
  -- that `x * V ^ j w = p ^ (n + j)`.
  set z := (frobenius^[k] x).shift n
  have hz : verschiebung^[n] z = frobenius^[k] x :=
    .symm <| eq_iterate_verschiebung fun i hi ↦ by
      rw [iterate_frobenius_coeff]
      exact pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le (hk i hi)
  obtain ⟨w, hw⟩ : ∃ w, z * w = 1 := (isUnit_iff_isUnit_coeff_zero.mpr (by
    rw [shift_coeff, iterate_frobenius_coeff, add_zero]
    exact hxn.pow _)).exists_right_inv
  have hF : frobenius^[n + k] x = z * (p : 𝕎 R) ^ n := by
    rw [Function.iterate_add_apply, ← hz, ← verschiebung_frobenius_comm.iterate_iterate,
      iterate_verschiebung_iterate_frobenius]
  have hpn : frobenius^[n + k] ((p : 𝕎 R) ^ n) = (p : 𝕎 R) ^ n := by
    simp [← RingHom.coe_pow]
  refine ⟨n + (n + k), .intro (verschiebung^[n + k] w) ?_⟩
  rw [mul_comm, iterate_verschiebung_mul_left, hF, ← mul_assoc, mul_comm w, hw,
    one_mul, ← hpn, iterate_verschiebung_iterate_frobenius, pow_add _ n (n + k)]

/-- Let `R` be a ring of characteristic `p`. A Witt vector `x` over `R` whose coordinates `x_i`, for
`i < n`, are nilpotent and whose coordinate `x_n` is a unit becomes a unit in every localization of
`𝕎 R` away from `p`. -/
theorem isUnit_algebraMap_away_of_isNilpotent_coeff (L : Type*) [CommSemiring L] [Algebra (𝕎 R) L]
    [IsLocalization.Away (p : 𝕎 R) L] {x : 𝕎 R} {n : ℕ}
    (hx : ∀ i < n, IsNilpotent (x.coeff i)) (hxn : IsUnit (x.coeff n)) :
    IsUnit (algebraMap (𝕎 R) L x) := by
  obtain ⟨N, hN⟩ := exists_dvd_p_pow_of_isNilpotent_coeff hx hxn
  refine isUnit_of_dvd_unit (map_dvd (algebraMap (𝕎 R) L) hN) ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit _).pow _

/-- Over a ring `R` of characteristic `p`, an ideal of `𝕎 R` is the unit ideal exactly when the
zeroth Witt coordinates of its elements form the unit ideal of `R`. -/
theorem map_constantCoeff_eq_top_iff {I : Ideal (𝕎 R)} :
    I.map (constantCoeff : 𝕎 R →+* R) = ⊤ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Ideal.map_top]⟩
  obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective _ (constantCoeff_surjective p)).1
    (h ▸ Submodule.mem_top (x := (1 : R)))
  refine Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_isUnit_coeff_zero.2 ?_)
  rw [← constantCoeff_apply, hx1]
  exact isUnit_one

/-- In characteristic `p`, a natural number is a unit of `𝕎 R` exactly when `p` does not divide
it. -/
theorem isUnit_natCast_iff {n : ℕ} : IsUnit (n : 𝕎 R) ↔ ¬p ∣ n := by
  rw [isUnit_iff_isUnit_coeff_zero, ← constantCoeff_apply, map_natCast,
    CharP.isUnit_natCast_iff hp.out]

/-- Over a ring of characteristic `p`, `[a] - [b]` is a unit of `𝕎 R` iff `a - b` is a unit. -/
theorem isUnit_teichmuller_sub {a b : R} :
    IsUnit (teichmuller p a - teichmuller p b) ↔ IsUnit (a - b) := by
  rw [isUnit_iff_isUnit_coeff_zero, sub_coeff_zero, teichmuller_coeff_zero, teichmuller_coeff_zero]

/-- **Teichmüller representatives stay distinct under every ring homomorphism** from the Witt
vectors of a field of characteristic `p` to a nontrivial ring: for `x ≠ y` the difference
`[x] - [y]` has zeroth Witt coordinate `x - y ≠ 0`, so it is a unit. -/
theorem _root_.RingHom.injective_comp_teichmuller {k K : Type*} [Field k] [CharP k p] [Ring K]
    [Nontrivial K] (φ : 𝕎 k →+* K) : Function.Injective (φ ∘ teichmuller p) := fun x y h ↦ by
  by_contra hxy
  have hu : IsUnit (teichmuller p x - teichmuller p y) :=
    isUnit_teichmuller_sub.mpr (sub_ne_zero.mpr hxy).isUnit
  -- `h` is this equation, stated with `Function.comp`
  have h' : φ (teichmuller p x) = φ (teichmuller p y) := h
  simpa [sub_eq_zero.mpr h'] using hu.map φ

/-- In characteristic `p`, the Witt vectors with vanishing zeroth Witt coordinate lie in the
Jacobson radical of `𝕎 R`. -/
theorem ker_constantCoeff_le_jacobson :
    RingHom.ker (constantCoeff (p := p) (R := R)) ≤ Ring.jacobson (𝕎 R) := fun x hx ↦
  Ring.mem_jacobson_iff.mpr fun y ↦ isUnit_iff_isUnit_coeff_zero.mpr <| by
    simp [← constantCoeff_apply, RingHom.mem_ker.mp hx]

/-- In characteristic `p`, a Witt vector lies in the Jacobson radical of `𝕎 R` exactly when its
zeroth Witt coordinate lies in the Jacobson radical of `R`. -/
theorem mem_jacobson_iff_coeff_zero_mem_jacobson {x : 𝕎 R} :
    x ∈ Ring.jacobson (𝕎 R) ↔ x.coeff 0 ∈ Ring.jacobson R := by
  rw [← TauCeti.Ring.comap_jacobson_of_ker_le (constantCoeff_surjective p)
    ker_constantCoeff_le_jacobson, Ideal.mem_comap, constantCoeff_apply]

/-- In characteristic `p`, `p` lies in the Jacobson radical of `𝕎 R`. -/
theorem p_mem_jacobson : (p : 𝕎 R) ∈ Ring.jacobson (𝕎 R) :=
  ker_constantCoeff_le_jacobson <| RingHom.mem_ker.mpr <| by
    rw [map_natCast, CharP.cast_eq_zero]

/-- In characteristic `p`, `p` is a nonzerodivisor of `𝕎 R` exactly when `R` is reduced: `x * p`
is `V (F x)`, whose Witt coordinates are `0, x₀ ^ p, x₁ ^ p, …`, so `x * p = 0` exactly when every
`xₙ ^ p` vanishes. Over a perfect ring, which is reduced, `p` is a nonzerodivisor also by
`WittVector.p_mem_nonZeroDivisors`, from Mathlib's `WittVector.eq_zero_of_p_mul_eq_zero`. -/
theorem p_mem_nonZeroDivisors_iff_isReduced :
    (p : 𝕎 R) ∈ nonZeroDivisors (𝕎 R) ↔ IsReduced R := by
  rw [isReduced_iff_pow_one_lt p hp.out.one_lt, mem_nonZeroDivisors_iff_right]
  refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ ?_⟩
  · -- `[a] * p` has Witt coordinates `0, a ^ p, 0, 0, …`
    have h0 : teichmuller p a * p = 0 := by
      ext (_ | _ | n)
      · rw [mul_charP_coeff_zero, zero_coeff]
      · rw [mul_charP_coeff_succ, teichmuller_coeff_zero, ha, zero_coeff]
      · rw [mul_charP_coeff_succ, teichmuller_coeff_pos p a _ n.succ_pos,
          zero_pow hp.out.ne_zero, zero_coeff]
    simpa using congrArg (coeff · 0) (h _ h0)
  · ext n
    -- the `(n + 1)`-st Witt coordinate of `x * p` is `xₙ ^ p`
    have hn := congrArg (coeff · (n + 1)) hx
    simp only [mul_charP_coeff_succ, zero_coeff] at hn
    rw [zero_coeff]
    exact h _ hn

/-- Over a perfect ring of characteristic `p`, a Witt vector is `p ^ n` times a unit exactly when
its first `n` Witt coordinates vanish and its `n`-th Witt coordinate is a unit. -/
theorem associated_p_pow_iff [PerfectRing R p] {x : 𝕎 R} {n : ℕ} :
    Associated ((p : 𝕎 R) ^ n) x ↔ (∀ m < n, x.coeff m = 0) ∧ IsUnit (x.coeff n) := by
  have hcoeff (y : 𝕎 R) : ((p : 𝕎 R) ^ n * y).coeff n = y.coeff 0 ^ p ^ n := by
    simpa [mul_comm] using mul_pow_charP_coeff_succ (p := p) y (m := 0) (n := n)
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [mul_comm, mul_pow_charP_coeff_zero _ hm]
    · rw [hcoeff]
      exact (isUnit_iff_isUnit_coeff_zero.mp u.isUnit).pow _
  · rintro ⟨h0, hn⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp
      ((mem_span_p_pow_iff_le_coeff_eq_zero x n).mpr h0)
    rw [hcoeff, isUnit_pow_iff (pow_ne_zero _ hp.out.ne_zero), ← isUnit_iff_isUnit_coeff_zero]
      at hn
    exact associated_mul_unit_right ((p : 𝕎 R) ^ n) y hn

/-- Over a perfect field `k` of characteristic `p`, any ring homomorphism `φ : 𝕎 k →+* K` into a
semiring where `(p : K)` is not nilpotent is injective. -/
theorem _root_.RingHom.injective_of_not_isNilpotent_natCast {k K : Type*} [Field k] [CharP k p]
    [PerfectRing k p] [Semiring K] (φ : 𝕎 k →+* K) (hp : ¬IsNilpotent (p : K)) :
    Function.Injective φ :=
  TauCeti.IsDiscreteValuationRing.injective_of_not_isNilpotent_map φ
    (WittVector.irreducible p) (by simpa [map_natCast] using hp)

/-- If `p ≠ 0` in a reduced algebra `A` over `𝕎 k`, for a perfect field `k` of characteristic `p`,
then `𝕎 k → A` is injective. -/
theorem faithfulSMul_of_natCast_ne_zero {k A : Type*} [Field k] [CharP k p] [PerfectRing k p]
    [CommSemiring A] [IsReduced A] [Algebra (𝕎 k) A] (hp : (p : A) ≠ 0) :
    FaithfulSMul (𝕎 k) A :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (RingHom.injective_of_not_isNilpotent_natCast _ (isNilpotent_iff_eq_zero.not.mpr hp))

/-- Over a perfect ring of characteristic `p`, `p` is a prime element of `𝕎 R` exactly when `R` is
a domain: the quotient `𝕎 R ⧸ (p)` is `R` (`WittVector.quotientPEquiv`). -/
theorem prime_p_iff_isDomain [PerfectRing R p] : Prime (p : 𝕎 R) ↔ IsDomain R := by
  have := CharP.nontrivial_of_char_ne_one (R := R) hp.out.ne_one
  rw [← Ideal.span_singleton_prime (p_ne_zero p R), ← Ideal.Quotient.isDomain_iff_prime]
  exact quotientPEquiv.toMulEquiv.isDomain_iff

end CharP

/-- For a ring `R` with `p = 0`, an ideal of `𝕎 R` is the unit ideal exactly when no map from `R` to
a perfect field of characteristic `p` kills the zeroth Witt coordinates of all its elements. -/
theorem eq_top_iff_forall_perfectField {R : Type u} [CommRing R] (hR : (p : R) = 0)
    {I : Ideal (𝕎 R)} :
    I = ⊤ ↔ ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : R →+* K),
      ¬ I.map (constantCoeff (p := p)) ≤ RingHom.ker φ := by
  rw [← Ideal.eq_top_iff_forall_perfectField hR]
  rcases subsingleton_or_nontrivial R with _ | _
  · exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hR
    exact map_constantCoeff_eq_top_iff.symm

/-- For a ring map `f : R → S` to a perfect ring with `p = 0`, the image `W(f) x` of a Witt vector
is divisible by `p ^ n` exactly when `f` kills the first `n` coordinates of `x`. -/
theorem map_mem_span_p_pow_iff {S : Type*} [CommRing S] [PerfectRing S p] (hS : (p : S) = 0)
    (f : R →+* S) (x : 𝕎 R) (n : ℕ) :
    map f x ∈ Ideal.span {(p ^ n : 𝕎 S)} ↔ ∀ i < n, x.coeff i ∈ RingHom.ker f := by
  rcases subsingleton_or_nontrivial S with hs | hs
  · simp [RingHom.mem_ker, Subsingleton.elim (map f x) 0, Subsingleton.elim _ (0 : S)]
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hS
    simp [mem_span_p_pow_iff_le_coeff_eq_zero, map_coeff, RingHom.mem_ker]

/-- If `R` is reduced, then `p` is a nonzerodivisor of `𝕎 R`. No hypothesis on `p` in `R` is needed,
and `R` may be the zero ring. -/
theorem p_mem_nonZeroDivisors_of_isReduced [IsReduced R] :
    (p : 𝕎 R) ∈ nonZeroDivisors (𝕎 R) := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ ext fun n ↦ ?_
  rw [zero_coeff]
  refine (nilpotent_iff_mem_prime.2 fun q hq ↦ ?_).eq_zero
  -- It is enough that the image `y` of `x` in the Witt vectors of the residue field at `q` is zero.
  -- There `p` is either zero, which is the case of `p_mem_nonZeroDivisors_iff_isReduced`, or
  -- invertible, when the ghost map is bijective.
  set y := map (p := p) (algebraMap R q.ResidueField) x with hy
  have hyp : y * p = 0 := by rw [hy, ← map_natCast (map (algebraMap R _)), ← map_mul, hx, map_zero]
  suffices y = 0 by
    rw [← q.ker_algebraMap_residueField, RingHom.mem_ker, ← map_coeff, ← hy, this, zero_coeff]
  by_cases h : (p : q.ResidueField) = 0
  · have : CharP q.ResidueField p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h
    exact mem_nonZeroDivisors_iff_right.mp (p_mem_nonZeroDivisors_iff_isReduced.mpr inferInstance)
      y hyp
  · let := invertibleOfNonzero h
    refine (_root_.map_eq_zero_iff ghostMap (ghostMap.bijective_of_invertible p _).injective).mp ?_
    have hg := congrArg ghostMap hyp
    rw [map_mul, map_natCast, map_zero] at hg
    exact funext fun m ↦ (mul_eq_zero.mp (congrFun hg m)).resolve_right h

/-- If `R` is reduced, possibly the zero ring, then `p` is `𝕎 R`-regular as an element of any
commutative semiring `S` over which `𝕎 R` is an algebra. -/
theorem isSMulRegular_p_of_isReduced [IsReduced R] (S : Type*) [CommSemiring S]
    [Algebra S (𝕎 R)] : IsSMulRegular (𝕎 R) (p : S) := by
  rw [← isSMulRegular_algebraMap_iff (𝕎 R), map_natCast,
    TauCeti.isSMulRegular_iff_mem_nonZeroDivisors]
  exact p_mem_nonZeroDivisors_of_isReduced

/-- For a reduced ring `R`, `𝕎 R` embeds in `𝕎 R[1/p]`. -/
instance faithfulSMul_away_p [IsReduced R] :
    FaithfulSMul (𝕎 R) (Localization.Away (p : 𝕎 R)) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr <|
    IsLocalization.injective (M := Submonoid.powers (p : 𝕎 R)) _ <|
      Submonoid.powers_le.mpr p_mem_nonZeroDivisors_of_isReduced

/-- For a ring `R` that is perfect for `p`, `𝕎 R` embeds in `𝕎 R[1/p]`. -/
scoped instance faithfulSMul_away_p_of_perfectRing [PerfectRing R p] :
    FaithfulSMul (𝕎 R) (Localization.Away (p : 𝕎 R)) :=
  have := TauCeti.isReduced_of_perfectRing R p
  faithfulSMul_away_p

/-- **Divisibility by a power of `p` is a closed condition.** For `d ∈ W(A)[1/p]` and an integer `m`
there is an ideal `I` of `A` such that a ring map `f : A → A'` to a perfect ring with `p = 0`
carries `d` into `p ^ m W(A')` exactly when it kills `I`. -/
theorem _root_.Localization.Away.exists_ideal_awayNatCastMap_mem_span_singleton_zpow_iff
    {A : Type*} [CommRing A] (d : Localization.Away (p : 𝕎 A)) (m : ℤ) :
    ∃ I : Ideal A, ∀ {A' : Type*} [CommRing A'] [PerfectRing A' p] (_ : (p : A') = 0)
      (f : A →+* A') (hξ : IsUnit (algebraMap (𝕎 A') (Localization.Away (p : 𝕎 A')) p)),
      Localization.awayNatCastMap p (map f) d ∈
        Submodule.span (𝕎 A') {((hξ.unit ^ m : (Localization.Away (p : 𝕎 A'))ˣ) :
          Localization.Away (p : 𝕎 A'))} ↔ I ≤ RingHom.ker f := by
  -- Write `d = x / p ^ k`; the condition is that `p ^ (m + k)` divides `W(f) x`.
  obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (p : 𝕎 A)) d
  refine ⟨Ideal.span {a | ∃ i < (m + k).toNat, x.coeff i = a}, fun {A'} _ _ hA' f hξ ↦ ?_⟩
  have hx' : Localization.awayNatCastMap p (map f) d * (hξ.unit ^ (k : ℤ) :
      (Localization.Away (p : 𝕎 A'))ˣ) = algebraMap _ _ (map f x) := by
    rw [← Localization.awayNatCastMap_algebraMap, ← hx, map_mul,
      Localization.awayNatCastMap_algebraMap]
    simp
  rw [Ideal.span_le, Submodule.mem_span_singleton]
  trans ∀ i < (m + k).toNat, x.coeff i ∈ RingHom.ker f
  · rw [← map_mem_span_p_pow_iff hA', Ideal.mem_span_singleton,
      ← (FaithfulSMul.algebraMap_injective (𝕎 A') _).val_inv_zpow_mul_algebraMap_mem_range_iff
        hξ.unit_spec.symm, RingHom.mem_range]
    refine exists_congr fun r ↦ ?_
    have hr : ((hξ.unit ^ (m + k) : (Localization.Away (p : 𝕎 A'))ˣ) :
        Localization.Away (p : 𝕎 A')) * algebraMap _ _ r =
          r • ((hξ.unit ^ m : (Localization.Away (p : 𝕎 A'))ˣ) : Localization.Away (p : 𝕎 A')) *
            (hξ.unit ^ (k : ℤ) : (Localization.Away (p : 𝕎 A'))ˣ) := by
      rw [_root_.zpow_add, Units.val_mul, Algebra.smul_def]
      ring
    rw [← hx', Units.eq_inv_mul_iff_mul_eq, hr, Units.mul_left_inj]
  · exact ⟨by rintro h _ ⟨i, hi, rfl⟩; exact h i hi, fun h i hi ↦ h ⟨i, hi, rfl⟩⟩

end WittVector
