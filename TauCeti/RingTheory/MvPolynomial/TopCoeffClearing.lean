/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Regular
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Top-coefficient denominator clearing for multivariate polynomials

This file collects abstract ring-theoretic lemmas for ideals `I : Ideal (MvPolynomial J T)` and
the top squarefree coefficient `𝒟.coeff (∑ j : J, Finsupp.single j 1)` of a multivariate
polynomial `𝒟 : MvPolynomial J T`:

* `MvPolynomial.C_prod_sub_prod_mul_mem`: if `C (β i) * f ∈ I` for every `i`, then
  `C (∏ k, (value k - β (g k)) - ∏ k, value k) * f ∈ I`.
* `MvPolynomial.C_smul_mul_pow_sub_mul_mem`: if `C (δ₀ - algebraMap R T n₀) * 𝒟 ∈ I`, then
  `C ((c • (A * δ₀)) ^ m - (n₀ * c) ^ m • A ^ m) * 𝒟 ∈ I`.
* `MvPolynomial.sum_mul_norm_mul_act_apply_eq`: if the lower squarefree coefficients of `𝒟`
  annihilate an eigenvector `y` of `δ₀`, then only the top term `S = Finset.univ` survives in
  `∑ S, Y Sᶜ * (Nm * act (c • (A * δ₀) * 𝒟_S))` applied to `u`.
* `MvPolynomial.top_coeff_act_mem_of_tied_congr`: abstract denominator-clearing criterion showing
  that `act (A ^ (i + 1) * 𝒟_univ) • y` belongs to an `E`-stable submodule `L` whenever `𝒟` obeys
  a tied congruence modulo a multiple of `(n₀ * c) ^ (i + 1)`.

## Provenance

Adapted from `New.Patching.BaseLevel.C_prod_sub_prod_mul_mem`,
`New.Patching.BaseLevel.sum_mul_residueRep_apply_eq_smul`, and
`New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms` in
`grh/src/New/Congruences/FirstOrder/AuxiliaryPrimeTie.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), abstracted from Hecke algebras and modular forms to
arbitrary commutative algebras, ideals of `MvPolynomial`, and modules.
-/

public section

namespace MvPolynomial

/-- If `f : MvPolynomial J R` multiplies every `C (β i)` into an ideal `I`, then it multiplies
`C (∏ k, (value k - β (g k)) - ∏ k, value k)` into `I`. -/
theorem C_prod_sub_prod_mul_mem {R J ι K : Type*} [CommRing R] [Fintype K]
    {I : Ideal (MvPolynomial J R)} (f : MvPolynomial J R) {β : ι → R}
    (hI : ∀ i : ι, C (β i) * f ∈ I) (g : K → ι) (value : K → R) :
    C (∏ k : K, (value k - β (g k)) - ∏ k : K, value k) * f ∈ I := by
  suffices h_mem : ∏ k : K, (value k - β (g k)) - ∏ k : K, value k ∈
      (I.colon {f}).comap (C : R →+* MvPolynomial J R) by
    simpa [Submodule.mem_colon_singleton] using h_mem
  have h_zero (i : ι) :
      Ideal.Quotient.mk ((I.colon {f}).comap (C : R →+* MvPolynomial J R)) (β i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [Submodule.mem_colon_singleton] using hI i)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp [map_prod, h_zero]

/-- If `C (δ₀ - algebraMap R T n₀) * 𝒟 ∈ I`, then for any `A : T`, `c : R`, and `m : ℕ`,
`C ((c • (A * δ₀)) ^ m - (n₀ * c) ^ m • A ^ m) * 𝒟 ∈ I`. -/
theorem C_smul_mul_pow_sub_mul_mem {R T J : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {I : Ideal (MvPolynomial J T)} (𝒟 : MvPolynomial J T) {A δ₀ : T} {n₀ : R}
    (h𝒟 : C (δ₀ - algebraMap R T n₀) * 𝒟 ∈ I) (c : R) (m : ℕ) :
    C ((c • (A * δ₀)) ^ m - (n₀ * c) ^ m • A ^ m) * 𝒟 ∈ I := by
  obtain ⟨v, hv⟩ := sub_dvd_pow_sub_pow (c • (A * δ₀)) ((n₀ * c) • A) m
  have hbase : c • (A * δ₀) - (n₀ * c) • A = (c • A) * (δ₀ - algebraMap R T n₀) := by
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [← smul_pow, hv, hbase, mul_assoc, mul_comm (δ₀ - algebraMap R T n₀), ← mul_assoc,
    map_mul, mul_assoc]
  exact I.mul_mem_left _ h𝒟

section Clearing

variable {R T E V J : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [Ring E] [Algebra R E] [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
  [Fintype J] [DecidableEq J]

/-- If the lower squarefree coefficients of `𝒟 : MvPolynomial J T` annihilate an eigenvector `y`
of `δ₀`, then only the top term `S = Finset.univ` survives in
`∑ S, Y Sᶜ * (Nm * act (c • (A * δ₀) * 𝒟_S))` applied to `u`. -/
theorem sum_mul_norm_mul_act_apply_eq (𝒟 : MvPolynomial J T) (act : T →ₐ[R] E) (Nm : E)
    (hNm : ∀ s : T, Nm * act s = act s * Nm) {A δ₀ : T} {n₀ c : R} {u l y : V} {i : ℕ}
    (hu : Nm • u = l) (h_proj : act (A * δ₀) • l = n₀ • (act A • y))
    (h_lift : act δ₀ • y = n₀ • y) {Y : Finset J → E}
    (hY_empty : Y ∅ = act (c • (A * δ₀)) ^ i)
    (h_low : ∀ S : Finset J, S ≠ Finset.univ →
      act (𝒟.coeff (∑ j ∈ S, Finsupp.single j 1)) • y = 0) :
    (∑ S : Finset J,
        Y Sᶜ * (Nm * act (c • (A * δ₀) * 𝒟.coeff (∑ j ∈ S, Finsupp.single j 1)))) • u =
      (n₀ * c) ^ (i + 1) • (act (A ^ (i + 1) * 𝒟.coeff (∑ j : J, Finsupp.single j 1)) • y) := by
  let coef (S : Finset J) : T := 𝒟.coeff (∑ j ∈ S, Finsupp.single j 1)
  have hterm (S : Finset J) :
      (Y Sᶜ * (Nm * act (c • (A * δ₀) * coef S))) • u =
        (n₀ * c) • (Y Sᶜ • (act (A * coef S) • y)) := by
    rw [mul_smul, mul_smul, ← mul_smul Nm, hNm, mul_smul, hu, smul_mul_assoc,
      mul_comm (A * δ₀) (coef S), map_smul, map_mul, smul_assoc, mul_smul (act (coef S)), h_proj,
      smul_algebra_smul_comm, smul_algebra_smul_comm, smul_algebra_smul_comm, smul_smul,
      mul_comm c n₀, ← mul_smul (act (coef S)), ← map_mul, mul_comm (coef S) A]
  have hpow : ∀ k : ℕ, ∀ z : T,
      (act (c • (A * δ₀)) ^ k) • (act z • y) = (n₀ * c) ^ k • (act (A ^ k * z) • y) := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      have h1 : act (c • (A * δ₀)) • (act z • y) = (n₀ * c) • (act (A * z) • y) := by
        rw [map_smul, map_mul, smul_assoc, mul_smul, ← mul_smul (act δ₀), ← map_mul act δ₀ z,
          mul_comm δ₀ z, map_mul, mul_smul, h_lift, smul_algebra_smul_comm,
          smul_algebra_smul_comm, smul_smul, mul_comm c n₀, ← mul_smul, ← map_mul]
      rw [pow_succ, mul_smul, h1, smul_algebra_smul_comm, ih, smul_smul, ← pow_succ', ← mul_assoc,
        ← pow_succ]
  rw [Finset.sum_smul, Finset.sum_eq_single Finset.univ]
  · rw [hterm, Finset.compl_univ, hY_empty, hpow, smul_smul, ← pow_succ', ← mul_assoc, ← pow_succ]
  · intro S _ hS
    rw [hterm, map_mul, mul_smul (act A), h_low S hS, smul_zero, smul_zero, smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Abstract top-coefficient denominator clearing: if `𝒟 : MvPolynomial J T` lies in a tied
congruence ideal `I` modulo `σ : E →+* S` whose kernel difference is divisible by
`(n₀ * c) ^ (i + 1) * μ'`, and the lower squarefree coefficients of `𝒟` annihilate the eigenvector
`y`, then `act (A ^ (i + 1) * 𝒟_univ) • y` lies in every `E`-stable submodule `L` containing `u`. -/
theorem top_coeff_act_mem_of_tied_congr {S : Type*} [Ring S] {I : Ideal (MvPolynomial J T)}
    (𝒟 : MvPolynomial J T) (act : T →ₐ[R] E) (Nm : E) (σ : E →+* S)
    (L : Submodule R V) (hL : ∀ e : E, ∀ v ∈ L, e • v ∈ L)
    (hNm : ∀ s : T, Nm * act s = act s * Nm) {A δ₀ : T} {n₀ c μ' : R} {u l y : V} {i : ℕ}
    (huL : u ∈ L) (hu : Nm • u = l) (h_proj : act (A * δ₀) • l = n₀ • (act A • y))
    (h_lift : act δ₀ • y = n₀ • y) (h𝒟 : C (δ₀ - algebraMap R T n₀) * 𝒟 ∈ I)
    (hreg : IsSMulRegular V ((n₀ * c) ^ (i + 1)))
    (hker : ∀ a b : E, σ a = σ b → ∃ W : E, a - b = ((n₀ * c) ^ (i + 1) * μ') • W)
    {𝒩 Y : Finset J → E} (hcomm : ∀ s : T, ∀ K : Finset J, Commute (act s) (𝒩 K))
    (htied : ∀ f ∈ I,
      σ (∑ K : Finset J, 𝒩 Kᶜ * act (f.coeff (∑ j ∈ K, Finsupp.single j 1))) = 0)
    (hfactor : ∀ K : Finset J, σ (act (c • (A * δ₀)) ^ i * 𝒩 K) = σ (Y K * Nm))
    (hY_empty : Y ∅ = act (c • (A * δ₀)) ^ i)
    (h_low : ∀ K : Finset J, K ≠ Finset.univ →
      act (𝒟.coeff (∑ j ∈ K, Finsupp.single j 1)) • y = 0) :
    act (A ^ (i + 1) * 𝒟.coeff (∑ j : J, Finsupp.single j 1)) • y ∈ L := by
  let δ : T := c • (A * δ₀)
  let n₁ : R := n₀ * c
  let coef (K : Finset J) : T := 𝒟.coeff (∑ j ∈ K, Finsupp.single j 1)
  let G : E := ∑ K : Finset J, 𝒩 Kᶜ * act (coef K)
  let G' : E := ∑ K : Finset J, Y Kᶜ * (Nm * act (δ * coef K))
  have hmul_G (s : T) : act s * G =
      ∑ K : Finset J, 𝒩 Kᶜ * act ((C s * 𝒟).coeff (∑ j ∈ K, Finsupp.single j 1)) := by
    simp only [G, coef, Finset.mul_sum, coeff_C_mul, map_mul, ← mul_assoc, (hcomm s _).eq]
  have h_ideal : σ (n₁ ^ (i + 1) • (act (A ^ (i + 1)) * G)) = σ (act δ ^ (i + 1) * G) := by
    have hkill : σ (act (δ ^ (i + 1) - n₁ ^ (i + 1) • A ^ (i + 1)) * G) = 0 := by
      rw [hmul_G, htied _ (𝒟.C_smul_mul_pow_sub_mul_mem (A := A) h𝒟 c (i + 1))]
    rw [map_sub, sub_mul, map_sub, sub_eq_zero, map_smul, smul_mul_assoc, map_pow] at hkill
    exact hkill.symm
  have h_factor : σ (act δ ^ (i + 1) * G) = σ G' := by
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have h1 : act δ ^ (i + 1) * (𝒩 Kᶜ * act (coef K)) = (act δ ^ i * 𝒩 Kᶜ) * act (δ * coef K) := by
      rw [pow_succ, map_mul, mul_assoc, ← mul_assoc (act δ), (hcomm δ Kᶜ).eq]
      simp only [mul_assoc]
    rw [h1, map_mul, hfactor Kᶜ, ← map_mul, mul_assoc]
  obtain ⟨W, hW⟩ := hker _ _ (h_ideal.trans h_factor)
  have htop : G' • u = n₁ ^ (i + 1) • (act (A ^ (i + 1) * coef Finset.univ) • y) :=
    𝒟.sum_mul_norm_mul_act_apply_eq act Nm hNm hu h_proj h_lift hY_empty h_low
  have heq : act (A ^ (i + 1) * coef Finset.univ) • y = (act (A ^ (i + 1)) * G - μ' • W) • u := by
    apply hreg
    dsimp only
    rw [← htop, ← sub_sub_cancel (n₁ ^ (i + 1) • (act (A ^ (i + 1)) * G)) G', hW, mul_smul,
      ← smul_sub, smul_assoc, sub_smul, smul_assoc]
  exact heq.symm ▸ hL _ u huL

end Clearing

end MvPolynomial
