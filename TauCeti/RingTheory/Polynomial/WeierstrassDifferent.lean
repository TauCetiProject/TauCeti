/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Different bounds from abstract Weierstrass division

Let `S` be a commutative `Λ`-algebra with elements `z, E : S` admitting **Weierstrass division** of
degree `e`: every `s : S` has a unique polynomial remainder `r ∈ Λ[X]_e` (of degree `< e`) with
`E ∣ s - aeval z r`.

## Main results

* `TauCeti.monic_X_pow_sub_of_mem_degreeLT`, `TauCeti.natDegree_X_pow_sub_le_of_mem_degreeLT`,
  `TauCeti.derivative_X_sub_of_mem_degreeLT_one`, `TauCeti.dvd_aeval_X_pow_sub_iff`: basic
  properties of the polynomial `X ^ e - r` for `r ∈ Λ[X]_e`.
* `TauCeti.exists_eq_smul_of_dvd_sub_mul`, `TauCeti.exists_eq_smul_of_map_dvd_aeval`: divisibility
  descent for polynomials of degree `< e` modulo `E` and along a ring homomorphism `θ : S →+* O`.
* `TauCeti.dvd_natCast_of_dvd_aeval_derivative_sub_mul`: for any `r ∈ Λ[X]_e`, if `(z, E)` admits
  Weierstrass division of degree `e`, then any `c : Λ` dividing `aeval z (X ^ e - r).derivative`
  modulo `E` divides `(e : Λ)` in `Λ`.
* `TauCeti.map_aeval_derivative_X_pow_sub_dvd`,
  `TauCeti.map_aeval_derivative_X_pow_sub_dvd_pow`: over a pre-valuation ring `O`, any `c : Λ`
  with `¬ c ∣ (e : Λ)` satisfying the lifting condition gives
  `θ (aeval z (X ^ e - r).derivative) ∣ θ (algebraMap Λ S c)`, specializing to
  `θ (aeval z (X ^ e - r).derivative) ∣ (p : O) ^ (if e = 1 then 0 else padicValNat p e + 1)`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean`
(`New.Lift.KummerChart.exists_eq_smul_of_dvd_theta` and
`New.Lift.KummerChart.exists_derivative_dvd_p_pow`).
-/

public section

namespace TauCeti

open Polynomial

section Polynomial

variable {Λ : Type*} [Ring Λ] {e : ℕ}

/-- Subtracting a polynomial `r ∈ Λ[X]_e` from `X ^ e` yields a monic polynomial. -/
theorem monic_X_pow_sub_of_mem_degreeLT {r : Λ[X]} (hr : r ∈ Λ[X]_e) :
    (X ^ e - r).Monic := by
  rcases subsingleton_or_nontrivial Λ with _ | _
  · exact Subsingleton.elim _ _
  · exact (monic_X_pow e).sub_of_left (by simpa [degree_X_pow] using mem_degreeLT.mp hr)

/-- Subtracting a polynomial `r ∈ Λ[X]_e` from `X ^ e` yields a polynomial of `natDegree ≤ e`. -/
theorem natDegree_X_pow_sub_le_of_mem_degreeLT {r : Λ[X]} (hr : r ∈ Λ[X]_e) :
    (X ^ e - r).natDegree ≤ e := by
  simpa using natDegree_sub_le_of_le (natDegree_X_pow_le e)
    (natDegree_le_of_degree_le (mem_degreeLT.mp hr).le)

/-- For a polynomial `r` of degree `< 1`, the derivative of `X - r` is `1`. -/
theorem derivative_X_sub_of_mem_degreeLT_one {r : Λ[X]} (hr : r ∈ Λ[X]_1) :
    (X - r).derivative = 1 := by
  have hderiv : r.derivative = 0 := by
    ext i
    have hcoeff : r.coeff (i + 1) = 0 :=
      coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (mem_degreeLT.mp hr) (by exact_mod_cast Nat.succ_pos i))
    simp [coeff_derivative, hcoeff]
  simp [hderiv]

end Polynomial

section Weierstrass

variable {Λ S : Type*} [CommRing Λ] [CommRing S] [Algebra Λ S] {e : ℕ} {z E : S}

/-- Divisibility of `aeval z (X ^ e - r)` by `E` is equivalent to divisibility of
`z ^ e - aeval z r` by `E`. -/
theorem dvd_aeval_X_pow_sub_iff {r : Λ[X]} :
    E ∣ aeval z (X ^ e - r) ↔ E ∣ z ^ e - aeval z r := by
  simp [map_sub, map_pow]

/-- If `(z, E)` admits Weierstrass division of degree `e`, and a polynomial `Q` of degree `< e`
satisfies `E ∣ aeval z Q - algebraMap Λ S c * x` for some `c : Λ` and `x : S`, then `Q = c • Q'`
for a polynomial `Q'` of degree `< e`. -/
theorem exists_eq_smul_of_dvd_sub_mul
    (hdiv : ∀ s : S, ∃! r : Λ[X]_e, E ∣ s - aeval z r.val)
    {c : Λ} {Q : Λ[X]} (hQ : Q ∈ Λ[X]_e) {x : S}
    (hx : E ∣ aeval z Q - algebraMap Λ S c * x) :
    ∃ Q' : Λ[X], Q' ∈ Λ[X]_e ∧ Q = c • Q' := by
  obtain ⟨r, hr, -⟩ := hdiv x
  obtain ⟨r₀, -, huniq⟩ := hdiv (algebraMap Λ S c * x)
  have hleft : ⟨Q, hQ⟩ = r₀ := huniq ⟨Q, hQ⟩ (dvd_sub_comm.mp hx)
  have hmul : E ∣ algebraMap Λ S c * x - aeval z (c • r : Λ[X]_e).val := by
    simpa [mul_sub, Algebra.smul_def] using hr.mul_left (algebraMap Λ S c)
  have hright : c • r = r₀ := huniq (c • r) hmul
  exact ⟨r.val, r.property, congrArg Subtype.val (hleft.trans hright.symm)⟩

/-- If `θ : S →+* O` lifts divisibility by `θ (algebraMap Λ S c)` modulo `E` and `(z, E)` admits
Weierstrass division of degree `e`, then `θ (algebraMap Λ S c) ∣ θ (aeval z Q)` for `Q ∈ Λ[X]_e`
forces `Q = c • Q'` for some `Q' ∈ Λ[X]_e`. -/
theorem exists_eq_smul_of_map_dvd_aeval {O : Type*} [Semiring O] (θ : S →+* O)
    (hdiv : ∀ s : S, ∃! r : Λ[X]_e, E ∣ s - aeval z r.val) {c : Λ}
    (hlift : ∀ s : S, θ (algebraMap Λ S c) ∣ θ s → ∃ x : S, E ∣ s - algebraMap Λ S c * x)
    {Q : Λ[X]} (hQ : Q ∈ Λ[X]_e) (hdvd : θ (algebraMap Λ S c) ∣ θ (aeval z Q)) :
    ∃ Q' : Λ[X], Q' ∈ Λ[X]_e ∧ Q = c • Q' := by
  obtain ⟨x, hx⟩ := hlift (aeval z Q) hdvd
  exact exists_eq_smul_of_dvd_sub_mul hdiv hQ hx

/-- If `(z, E)` admits Weierstrass division of degree `e` and `r ∈ Λ[X]_e`, then any `c : Λ`
dividing `aeval z (X ^ e - r).derivative` modulo `E` divides `(e : Λ)` in `Λ`. -/
theorem dvd_natCast_of_dvd_aeval_derivative_sub_mul
    (hdiv : ∀ s : S, ∃! r : Λ[X]_e, E ∣ s - aeval z r.val)
    {r : Λ[X]} (hr : r ∈ Λ[X]_e) {c : Λ} {x : S}
    (hx : E ∣ aeval z (X ^ e - r).derivative - algebraMap Λ S c * x) :
    c ∣ (e : Λ) := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  have hr_deg : ∀ i, e ≤ i → r.coeff i = 0 := fun i hi ↦
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp hr) (by exact_mod_cast hi))
  have hP'_deg : (X ^ e - r).derivative ∈ Λ[X]_e := by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    intro i hi
    simp [coeff_derivative, coeff_X_pow, hr_deg (i + 1) (by omega),
      Nat.ne_of_gt (Nat.lt_succ_of_le hi)]
  obtain ⟨Q', -, hQ'⟩ := exists_eq_smul_of_dvd_sub_mul hdiv hP'_deg hx
  have htop : (X ^ e - r).derivative.coeff (e - 1) = (e : Λ) := by
    have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he
    simp [coeff_derivative, coeff_X_pow, Nat.sub_add_cancel he1, hr_deg e le_rfl,
      Nat.cast_sub he1]
  exact ⟨Q'.coeff (e - 1), by simp [← htop, hQ']⟩

end Weierstrass

section PreValuationRing

variable {Λ S O : Type*} [CommRing Λ] [CommRing S] [Algebra Λ S] [Semiring O]
  [PreValuationRing O] {e : ℕ} {z E : S}

/-- Over a pre-valuation ring `O`, if `(z, E)` admits Weierstrass division of degree `e`,
`r ∈ Λ[X]_e`, and `θ : S →+* O` lifts divisibility by `θ (algebraMap Λ S c)` modulo `E` for an
element `c : Λ` not dividing `(e : Λ)`, then
`θ (aeval z (X ^ e - r).derivative) ∣ θ (algebraMap Λ S c)`. -/
theorem map_aeval_derivative_X_pow_sub_dvd (θ : S →+* O)
    (hdiv : ∀ s : S, ∃! r : Λ[X]_e, E ∣ s - aeval z r.val)
    {r : Λ[X]} (hr : r ∈ Λ[X]_e) {c : Λ}
    (hlift : ∀ s : S, θ (algebraMap Λ S c) ∣ θ s → ∃ x : S, E ∣ s - algebraMap Λ S c * x)
    (hc : ¬ c ∣ (e : Λ)) :
    θ (aeval z (X ^ e - r).derivative) ∣ θ (algebraMap Λ S c) := by
  refine (ValuationRing.dvd_total _ _).resolve_right fun h ↦ ?_
  obtain ⟨x, hx⟩ := hlift (aeval z (X ^ e - r).derivative) h
  exact hc (dvd_natCast_of_dvd_aeval_derivative_sub_mul hdiv hr hx)

/-- Prime-power different bound for `X ^ e - r` (`r ∈ Λ[X]_e`) over a pre-valuation ring `O`: if
for `e ≠ 1`, `θ : S →+* O` lifts divisibility by `(p : O) ^ (padicValNat p e + 1)` modulo `E` and
`((p ^ (padicValNat p e + 1) : ℕ) : Λ)` does not divide `(e : Λ)`, then
`θ (aeval z (X ^ e - r).derivative) ∣ (p : O) ^ (if e = 1 then 0 else padicValNat p e + 1)`. -/
theorem map_aeval_derivative_X_pow_sub_dvd_pow (θ : S →+* O)
    (hdiv : ∀ s : S, ∃! r : Λ[X]_e, E ∣ s - aeval z r.val)
    {r : Λ[X]} (hr : r ∈ Λ[X]_e) (p : ℕ)
    (hlift : e ≠ 1 → ∀ s : S, (p : O) ^ (padicValNat p e + 1) ∣ θ s →
      ∃ x : S, E ∣ s - (p : S) ^ (padicValNat p e + 1) * x)
    (hndvd : e ≠ 1 → ¬ ((p ^ (padicValNat p e + 1) : ℕ) : Λ) ∣ (e : Λ)) :
    θ (aeval z (X ^ e - r).derivative) ∣
      (p : O) ^ (if e = 1 then 0 else padicValNat p e + 1) := by
  by_cases h1 : e = 1
  · subst h1
    simp [derivative_X_sub_of_mem_degreeLT_one hr]
  · simpa [h1] using map_aeval_derivative_X_pow_sub_dvd θ hdiv hr
      (c := ((p ^ (padicValNat p e + 1) : ℕ) : Λ))
      (by simpa using hlift h1) (hndvd h1)

end PreValuationRing

end TauCeti
