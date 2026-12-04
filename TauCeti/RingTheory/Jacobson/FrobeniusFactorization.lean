/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Jacobson.LiftingTheExponent

/-!
# Iterated Frobenius factorizations of `x ^ n - 1`

Multiplicative telescoping and Jacobson-radical unit factorizations for `x ^ n - 1` in a
commutative ring with an endomorphism `φ` satisfying `φ x = x ^ p`, `φ τ = x - 1`, and
`Associated (x - 1) (τ * e)`:

- **Telescoping** (`TauCeti.associated_iterate_mul_prod`,
  `TauCeti.associated_pow_pow_sub_one_mul_prod`): for a monoid endomorphism `φ` with `φ τ = μ` and
  `Associated μ (τ * e)`, `φ^[a] μ` is associated to `τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e`;
  in a commutative ring with `φ x = x ^ p`, this gives the factorization of `x ^ p ^ a - 1`.
- **General exponents** (`TauCeti.associated_pow_sub_one_mul_prod_of_isUnit_geom_sum`,
  `TauCeti.associated_pow_sub_one_mul_prod_of_mem_jacobson`,
  `TauCeti.associated_pow_sub_one_mul_prod_of_not_isUnit`): factoring out the geometric sum for
  `n.divMaxPow p` at `x ^ p ^ padicValNat p n` extends the factorization to arbitrary `n`
  whenever the geometric sum is a unit, e.g. when `x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R`
  (or is a non-unit in a local ring) and `(n.divMaxPow p : R)` is a unit.
- **Congruence divisibility** (`TauCeti.exists_mem_ideal_dvd_mul_pow_add`,
  `TauCeti.exists_mul_pow_add_mul_eq_mul`): if `d ∣ τ * ∏ b ∈ Finset.range (v + 1), f b` and
  `f (b + 1) - c ∈ I` (respectively `z ∣ f (b + 1) - c`) for `b < v`, then there exists `r ∈ I`
  such that `d ∣ τ * f 0 * (c ^ v + r)` (respectively `α, β` with
  `τ * f 0 * (c ^ v + β * z) = α * d`). The corollaries
  `TauCeti.exists_mem_ideal_pow_sub_one_dvd_mul_pow_add` and
  `TauCeti.exists_mul_pow_add_mul_eq_mul_pow_sub_one` specialize `d = x ^ n - 1` and
  `f b = φ^[b] e` under the Jacobson-radical and unit hypotheses above.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean`
  (`New.Lift.Chart.associated_teichmuller_pow_p_pow_sub_one`,
  `New.Lift.Chart.associated_teichmuller_pow_sub_one`,
  `New.Lift.Chart.exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one`).
-/

public section

namespace TauCeti

/-- Iterated multiplicative telescoping: if an endomorphism `φ` of a commutative monoid sends
`τ` to `μ` and `μ` is associated to `τ * e`, then `φ^[a] μ` is associated to
`τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e` for every `a : ℕ`. -/
theorem associated_iterate_mul_prod {R : Type*} [CommMonoid R] (φ : R →* R) {μ τ e : R}
    (hφτ : φ τ = μ) (hassoc : Associated μ (τ * e)) (a : ℕ) :
    Associated (φ^[a] μ) (τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e) := by
  have hstep (b : ℕ) : Associated (φ^[b] μ) (φ^[b] τ * φ^[b] e) := by
    let ψ : Monoid.End R := φ
    have h := hassoc.map (ψ ^ b)
    rw [map_mul, Monoid.End.coe_pow] at h
    exact h
  induction a with
  | zero => simpa using hassoc
  | succ a ih =>
    refine (hstep (a + 1)).trans ?_
    rw [Finset.prod_range_succ, ← mul_assoc, Function.iterate_succ_apply, hφτ]
    exact ih.mul_right _

section CommRing

variable {R : Type*} [CommRing R]

/-- If `φ` is a ring endomorphism of a commutative ring `R` with `φ x = x ^ p`, `φ τ = x - 1`,
and `Associated (x - 1) (τ * e)`, then `x ^ p ^ a - 1` is associated to
`τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e` for every `a : ℕ`. -/
theorem associated_pow_pow_sub_one_mul_prod (φ : R →+* R) {p : ℕ} {x τ e : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e)) (a : ℕ) :
    Associated (x ^ p ^ a - 1) (τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e) := by
  have hiter : ∀ k : ℕ, φ^[k] (x - 1) = x ^ p ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sub, map_pow, map_one, hφx, ← pow_mul,
        ← pow_succ']
  rw [← hiter a]
  exact associated_iterate_mul_prod φ.toMonoidHom hφτ hassoc a

/-- General-exponent factorization: under `φ x = x ^ p`, `φ τ = x - 1`, and
`Associated (x - 1) (τ * e)`, if the geometric sum for `n.divMaxPow p` at `x ^ p ^ padicValNat p n`
is a unit, then `x ^ n - 1` is associated to
`τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e`. -/
theorem associated_pow_sub_one_mul_prod_of_isUnit_geom_sum (φ : R →+* R) {p n : ℕ} {x τ e : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hunit : IsUnit (∑ i ∈ Finset.range (n.divMaxPow p), (x ^ p ^ padicValNat p n) ^ i)) :
    Associated (x ^ n - 1) (τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e) := by
  refine Associated.trans ?_
    (associated_pow_pow_sub_one_mul_prod φ hφx hφτ hassoc (padicValNat p n))
  have hpow : x ^ n = (x ^ p ^ padicValNat p n) ^ n.divMaxPow p := by
    rw [← pow_mul, mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
  rw [hpow, ← mul_geom_sum]
  exact associated_mul_unit_left _ _ hunit

/-- Jacobson-radical form of `associated_pow_sub_one_mul_prod_of_isUnit_geom_sum`: if
`x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R` and `(n.divMaxPow p : R)` is a unit, then
`x ^ n - 1` is associated to `τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e`. -/
theorem associated_pow_sub_one_mul_prod_of_mem_jacobson (φ : R →+* R) {p n : ℕ} {x τ e : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hx : x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R)
    (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    Associated (x ^ n - 1) (τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e) :=
  associated_pow_sub_one_mul_prod_of_isUnit_geom_sum φ hφx hφτ hassoc
    (isUnit_geom_sum_of_sub_one_mem_jacobson hx hm)

/-- Local-ring form of `associated_pow_sub_one_mul_prod_of_mem_jacobson`: in a local ring `R`,
it suffices that `x ^ p ^ padicValNat p n - 1` is not a unit and `(n.divMaxPow p : R)` is a
unit. -/
theorem associated_pow_sub_one_mul_prod_of_not_isUnit [IsLocalRing R] (φ : R →+* R) {p n : ℕ}
    {x τ e : R} (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hx : ¬IsUnit (x ^ p ^ padicValNat p n - 1)) (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    Associated (x ^ n - 1) (τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e) :=
  associated_pow_sub_one_mul_prod_of_mem_jacobson φ hφx hφτ hassoc
    (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]) hm

/-- Ideal-congruence divisibility from a factored product: if `d` divides
`τ * ∏ b ∈ Finset.range (v + 1), f b` and `f (b + 1) - c ∈ I` for all `b < v`, then there exists
`r ∈ I` such that `d ∣ τ * f 0 * (c ^ v + r)`. -/
theorem exists_mem_ideal_dvd_mul_pow_add {d τ c : R} {f : ℕ → R} {v : ℕ} {I : Ideal R}
    (hdvd : d ∣ τ * ∏ b ∈ Finset.range (v + 1), f b) (hcong : ∀ b < v, f (b + 1) - c ∈ I) :
    ∃ r ∈ I, d ∣ τ * f 0 * (c ^ v + r) := by
  refine ⟨(∏ b ∈ Finset.range v, f (b + 1)) - c ^ v, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod, map_pow]
    have hprod : ∏ b ∈ Finset.range v, Ideal.Quotient.mk I (f (b + 1)) =
        ∏ _b ∈ Finset.range v, Ideal.Quotient.mk I c :=
      Finset.prod_congr rfl fun b hb ↦ sub_eq_zero.mp <| by
        simpa only [map_sub] using
          Ideal.Quotient.eq_zero_iff_mem.mpr (hcong b (Finset.mem_range.mp hb))
    rw [hprod, Finset.prod_const, Finset.card_range, sub_self]
  · rw [add_sub_cancel, mul_assoc, mul_comm (f 0), ← Finset.prod_range_succ']
    exact hdvd

/-- Principal-divisor form of `exists_mem_ideal_dvd_mul_pow_add`: if `d` divides
`τ * ∏ b ∈ Finset.range (v + 1), f b` and `z ∣ f (b + 1) - c` for all `b < v`, then there exist
`α β : R` such that `τ * f 0 * (c ^ v + β * z) = α * d`. -/
theorem exists_mul_pow_add_mul_eq_mul {d τ c z : R} {f : ℕ → R} {v : ℕ}
    (hdvd : d ∣ τ * ∏ b ∈ Finset.range (v + 1), f b) (hcong : ∀ b < v, z ∣ f (b + 1) - c) :
    ∃ α β : R, τ * f 0 * (c ^ v + β * z) = α * d := by
  obtain ⟨r, hr, α, hα⟩ := exists_mem_ideal_dvd_mul_pow_add (I := Ideal.span {z}) hdvd fun b hb ↦
    Ideal.mem_span_singleton.mpr (hcong b hb)
  obtain ⟨β, rfl⟩ := Ideal.mem_span_singleton.mp hr
  exact ⟨α, β, by linear_combination hα⟩

/-- Combined Jacobson factorization and ideal-congruence divisibility: under `φ x = x ^ p`,
`φ τ = x - 1`, `Associated (x - 1) (τ * e)`, `x ^ p ^ v - 1 ∈ Ring.jacobson R`,
`IsUnit (n.divMaxPow p : R)`, and `φ^[b + 1] e - c ∈ I` for `b < v` (`v = padicValNat p n`),
there exists `r ∈ I` with `x ^ n - 1 ∣ τ * e * (c ^ v + r)`. -/
theorem exists_mem_ideal_pow_sub_one_dvd_mul_pow_add (φ : R →+* R) {p n : ℕ} {x τ e c : R}
    {I : Ideal R} (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hx : x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R) (hm : IsUnit ((n.divMaxPow p : ℕ) : R))
    (hcong : ∀ b < padicValNat p n, φ^[b + 1] e - c ∈ I) :
    ∃ r ∈ I, x ^ n - 1 ∣ τ * e * (c ^ padicValNat p n + r) :=
  exists_mem_ideal_dvd_mul_pow_add (f := fun b ↦ φ^[b] e)
    (associated_pow_sub_one_mul_prod_of_mem_jacobson φ hφx hφτ hassoc hx hm).dvd hcong

/-- Combined Jacobson factorization and principal-divisor congruence: under `φ x = x ^ p`,
`φ τ = x - 1`, `Associated (x - 1) (τ * e)`, `x ^ p ^ v - 1 ∈ Ring.jacobson R`,
`IsUnit (n.divMaxPow p : R)`, and `z ∣ φ^[b + 1] e - c` for `b < v` (`v = padicValNat p n`),
there exist `α β : R` with `τ * e * (c ^ v + β * z) = α * (x ^ n - 1)`. -/
theorem exists_mul_pow_add_mul_eq_mul_pow_sub_one (φ : R →+* R) {p n : ℕ} {x τ e c z : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hx : x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R) (hm : IsUnit ((n.divMaxPow p : ℕ) : R))
    (hcong : ∀ b < padicValNat p n, z ∣ φ^[b + 1] e - c) :
    ∃ α β : R, τ * e * (c ^ padicValNat p n + β * z) = α * (x ^ n - 1) :=
  exists_mul_pow_add_mul_eq_mul (f := fun b ↦ φ^[b] e)
    (associated_pow_sub_one_mul_prod_of_mem_jacobson φ hφx hφτ hassoc hx hm).dvd hcong

end CommRing

end TauCeti
