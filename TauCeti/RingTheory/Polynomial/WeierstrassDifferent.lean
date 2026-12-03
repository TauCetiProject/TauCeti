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

* `TauCeti.exists_eq_smul_of_dvd_sub_mul`, `TauCeti.exists_eq_smul_of_map_dvd_aeval`: divisibility
  descent for polynomials of degree `< e` modulo `E` and along a ring homomorphism `θ : S →+* O`.
* `TauCeti.exists_monic_dvd_and_not_dvd_derivative`: `P = X ^ e - R` (with `R ∈ Λ[X]_e` the
  remainder of `z ^ e` modulo `E`) is monic of degree `≤ e`, satisfies `E ∣ aeval z P`, has
  `P.derivative = 1` when `e = 1`, and any `c : Λ` dividing `aeval z P.derivative` modulo `E`
  divides `(e : Λ)` in `Λ`.
* `TauCeti.exists_monic_dvd_and_map_derivative_dvd`,
  `TauCeti.exists_monic_dvd_and_map_derivative_dvd_pow`: over a valuation ring `O`, any `c : Λ`
  with `¬ c ∣ (e : Λ)` satisfying the lifting condition gives
  `θ (aeval z P.derivative) ∣ θ (algebraMap Λ S c)`, specializing to
  `θ (aeval z P.derivative) ∣ (p : O) ^ (if e = 1 then 0 else padicValNat p e + 1)`.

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

section Weierstrass

variable {Λ S : Type*} [CommRing Λ] [CommRing S] [Algebra Λ S] {e : ℕ} {z E : S}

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
theorem exists_eq_smul_of_map_dvd_aeval {O : Type*} [CommRing O] (θ : S →+* O)
    (hdiv : ∀ s : S, ∃! r : Λ[X]_e, E ∣ s - aeval z r.val) {c : Λ}
    (hlift : ∀ s : S, θ (algebraMap Λ S c) ∣ θ s → ∃ x : S, E ∣ s - algebraMap Λ S c * x)
    {Q : Λ[X]} (hQ : Q ∈ Λ[X]_e) (hdvd : θ (algebraMap Λ S c) ∣ θ (aeval z Q)) :
    ∃ Q' : Λ[X], Q' ∈ Λ[X]_e ∧ Q = c • Q' := by
  obtain ⟨x, hx⟩ := hlift (aeval z Q) hdvd
  exact exists_eq_smul_of_dvd_sub_mul hdiv hQ hx

/-- For a Weierstrass pair `(z, E)` of degree `e`, subtracting the Weierstrass remainder of
`z ^ e` from `X ^ e` produces a monic polynomial `P` of degree `≤ e` such that `E ∣ aeval z P`,
`P.derivative = 1` when `e = 1`, and any `c : Λ` dividing `aeval z P.derivative` modulo `E`
divides `(e : Λ)` in `Λ`. -/
theorem exists_monic_dvd_and_not_dvd_derivative
    (hdiv : ∀ s : S, ∃! r : Λ[X]_e, E ∣ s - aeval z r.val) :
    ∃ P : Λ[X], P.Monic ∧ P.natDegree ≤ e ∧ E ∣ aeval z P ∧
      (e = 1 → P.derivative = 1) ∧
      ∀ (c : Λ) (x : S), E ∣ aeval z P.derivative - algebraMap Λ S c * x → c ∣ (e : Λ) := by
  obtain ⟨r, hr, -⟩ := hdiv (z ^ e)
  have hr_deg : ∀ i, e ≤ i → r.val.coeff i = 0 := fun i hi ↦
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp r.property) (by exact_mod_cast hi))
  refine ⟨X ^ e - r.val, ?_, ?_, ?_, ?_, ?_⟩
  · rcases subsingleton_or_nontrivial Λ with _ | _
    · exact Subsingleton.elim _ _
    · exact (monic_X_pow e).sub_of_left (by simpa [degree_X_pow] using mem_degreeLT.mp r.property)
  · simpa using natDegree_sub_le_of_le (natDegree_X_pow_le e)
      (natDegree_le_of_degree_le (mem_degreeLT.mp r.property).le)
  · simpa [map_sub, map_pow] using hr
  · intro he1
    have hderiv : r.val.derivative = 0 := by
      ext i
      simp [coeff_derivative, hr_deg (i + 1) (by omega)]
    simp [he1, hderiv]
  · intro c x hx
    rcases eq_or_ne e 0 with rfl | he
    · simp
    have hP'_deg : (X ^ e - r.val).derivative ∈ Λ[X]_e := by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro i hi
      simp [coeff_derivative, coeff_X_pow, hr_deg (i + 1) (by omega),
        Nat.ne_of_gt (Nat.lt_succ_of_le hi)]
    obtain ⟨Q', -, hQ'⟩ := exists_eq_smul_of_dvd_sub_mul hdiv hP'_deg hx
    have htop : (X ^ e - r.val).derivative.coeff (e - 1) = (e : Λ) := by
      have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he
      simp [coeff_derivative, coeff_X_pow, Nat.sub_add_cancel he1, hr_deg e le_rfl,
        Nat.cast_sub he1]
    exact ⟨Q'.coeff (e - 1), by simp [← htop, hQ']⟩

end Weierstrass

section ValuationRing

variable {Λ S O : Type*} [CommRing Λ] [CommRing S] [Algebra Λ S] [CommRing O] [IsDomain O]
  [ValuationRing O] {e : ℕ} {z E : S}

/-- Over a valuation ring `O`, if `(z, E)` admits Weierstrass division of degree `e` and
`θ : S →+* O` lifts divisibility by `θ (algebraMap Λ S c)` modulo `E` for an element `c : Λ` not
dividing `(e : Λ)`, then there is a monic polynomial `P` of degree `≤ e` with `E ∣ aeval z P` and
`θ (aeval z P.derivative) ∣ θ (algebraMap Λ S c)`. -/
theorem exists_monic_dvd_and_map_derivative_dvd (θ : S →+* O)
    (hdiv : ∀ s : S, ∃! r : Λ[X]_e, E ∣ s - aeval z r.val) {c : Λ}
    (hlift : ∀ s : S, θ (algebraMap Λ S c) ∣ θ s → ∃ x : S, E ∣ s - algebraMap Λ S c * x)
    (hc : ¬ c ∣ (e : Λ)) :
    ∃ P : Λ[X], P.Monic ∧ P.natDegree ≤ e ∧ E ∣ aeval z P ∧
      θ (aeval z P.derivative) ∣ θ (algebraMap Λ S c) := by
  obtain ⟨P, hmon, hdeg, hdvd, -, hnot⟩ := exists_monic_dvd_and_not_dvd_derivative hdiv
  refine ⟨P, hmon, hdeg, hdvd, (ValuationRing.dvd_total _ _).resolve_right fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := hlift (aeval z P.derivative) h
  exact hc (hnot c x hx)

/-- Prime-power different bound for a Weierstrass pair `(z, E)` of degree `e` over a valuation
ring `O`: if for `e ≠ 1`, `θ : S →+* O` lifts divisibility by `(p : O) ^ (padicValNat p e + 1)`
modulo `E` and `((p ^ (padicValNat p e + 1) : ℕ) : Λ)` does not divide `(e : Λ)`, then there is a
monic polynomial `P` of degree `≤ e` with `E ∣ aeval z P` and
`θ (aeval z P.derivative) ∣ (p : O) ^ (if e = 1 then 0 else padicValNat p e + 1)`. -/
theorem exists_monic_dvd_and_map_derivative_dvd_pow (θ : S →+* O)
    (hdiv : ∀ s : S, ∃! r : Λ[X]_e, E ∣ s - aeval z r.val) (p : ℕ)
    (hlift : e ≠ 1 → ∀ s : S, (p : O) ^ (padicValNat p e + 1) ∣ θ s →
      ∃ x : S, E ∣ s - (p : S) ^ (padicValNat p e + 1) * x)
    (hndvd : e ≠ 1 → ¬ ((p ^ (padicValNat p e + 1) : ℕ) : Λ) ∣ (e : Λ)) :
    ∃ P : Λ[X], P.Monic ∧ P.natDegree ≤ e ∧ E ∣ aeval z P ∧
      θ (aeval z P.derivative) ∣ (p : O) ^ (if e = 1 then 0 else padicValNat p e + 1) := by
  obtain ⟨P, hmon, hdeg, hdvd, he1, hnot⟩ := exists_monic_dvd_and_not_dvd_derivative hdiv
  refine ⟨P, hmon, hdeg, hdvd, ?_⟩
  split_ifs with h1
  · simp [he1 h1]
  · refine (ValuationRing.dvd_total _ _).resolve_right fun h ↦ ?_
    obtain ⟨x, hx⟩ := hlift h1 (aeval z P.derivative) h
    exact hndvd h1 (hnot ((p ^ (padicValNat p e + 1) : ℕ) : Λ) x (by simpa using hx))

end ValuationRing

end TauCeti
