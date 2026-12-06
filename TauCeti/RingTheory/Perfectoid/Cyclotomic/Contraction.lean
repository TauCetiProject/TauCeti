/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-!
# Frobenius contraction and cyclotomic divisor clearing

Let `A₀ → A₁ → B` be a tower of commutative rings (modeled on `A_inf → A_max → B⁺`) with elements
`p, ξ, τ ∈ A₀` and `X ∈ A₁` satisfying `ξ = p * X` in `A₁`, and compatible endomorphisms
`φ₀, φ₁, φ₂` fixing `p` and satisfying `φ₀ τ = ξ * τ`.

## Main results

* `TauCeti.Perfectoid.exists_eq_sub_pow_mul_pow_of_frob_contraction`: inductive approximation step
  for a Frobenius-contracting subset `V ⊆ B`.
* `TauCeti.Perfectoid.exists_algebraMap_eq_of_frob_contraction`: when `A₀` is `(p, ξ)`-adically
  precomplete and `A₁` is `p`-adically Hausdorff, `p ^ (n + 1) * v` lies in the image of `A₀` for
  every `v ∈ V`.
* `TauCeti.Perfectoid.exists_algebraMap_eq_pow_mul_of_dvd_mul_sub`: if `e ∣ ξ * (ξ - p)` in `A₀`,
  `A₁` is saturated in `B` under multiplication by monic polynomials in `X`, and `e ^ n * y` lies in
  the image of `A₁`, then so does `p ^ (2 * n) * y`.
* `TauCeti.Perfectoid.frobeniusEquiv_symm_mu_dvd_xi_sub_natCast` and
  `TauCeti.Perfectoid.exists_algebraMap_eq_pow_mul_of_dvd_mu`: in `W(S)`, `φ⁻¹(μ) ∣ ξ - p`, so any
  `e ∣ μ` with `e ^ n * y` in the image of `A₁` yields `p ^ (2 * n) * y` in the image of `A₁`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`
(`New.Period.exists_Ainf_eq_sub_tau_pow_mul_p_pow`, `New.Period.exists_Ainf_eq_of_contraction`, and
`New.Period.amaxImage.p_pow_mul_mem_of_dvd_mu`), generalized to arbitrary commutative ring towers.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
-/

public section

open Ideal Polynomial

namespace TauCeti.Perfectoid

section Contraction

variable {A₀ A₁ B : Type*} [CommRing A₀] [CommRing A₁] [CommRing B]
  [Algebra A₀ A₁] [Algebra A₁ B] [Algebra A₀ B] [IsScalarTower A₀ A₁ B]

/-- Inductive approximation step for Frobenius contraction: if `ξ = p * X` in `A₁`, `φ₀ p = p`,
`φ₀ τ = ξ * τ`, and every `v ∈ V` satisfies `ξ ^ n * v = u * φ₂ w` for some `w ∈ V`, then
`p ^ (n + 1) * y v` is congruent to an element of `A₀` modulo `τ ^ (n + 1) * p ^ k * A₁` for every
`k : ℕ`. -/
theorem exists_eq_sub_pow_mul_pow_of_frob_contraction
    (φ₀ : A₀ →+* A₀) (φ₁ : A₁ →+* A₁) (φ₂ : B →+* B)
    (hφ₀₁ : ∀ a : A₀, φ₁ (algebraMap A₀ A₁ a) = algebraMap A₀ A₁ (φ₀ a))
    (hφ₁₂ : ∀ x : A₁, φ₂ (algebraMap A₁ B x) = algebraMap A₁ B (φ₁ x))
    {p ξ τ u : A₀} {X : A₁} (hξ_eq : algebraMap A₀ A₁ ξ = algebraMap A₀ A₁ p * X)
    (hφ_p : φ₀ p = p) (hφ_τ : φ₀ τ = ξ * τ)
    (h_inj : Function.Injective (algebraMap A₁ B)) (hξ_reg : IsLeftRegular (algebraMap A₀ B ξ))
    {n : ℕ} (hξ_dvd : ∀ a : A₀, algebraMap A₀ B ξ ^ n ∣ algebraMap A₀ B a → ξ ^ n ∣ a)
    {V : Set B} {y : B → A₁} (hy : ∀ v ∈ V, algebraMap A₁ B (y v) = v)
    (h_base : ∀ v ∈ V, ∃ (a : A₀) (z : A₁),
      algebraMap A₀ A₁ a = algebraMap A₀ A₁ p ^ (n + 1) * y v - algebraMap A₀ A₁ τ ^ (n + 1) * z)
    (h_phi : ∀ v ∈ V, ∃ w ∈ V, algebraMap A₀ B ξ ^ n * v = algebraMap A₀ B u * φ₂ w)
    {v : B} (hv : v ∈ V) (k : ℕ) :
    ∃ (a : A₀) (z : A₁),
      algebraMap A₀ A₁ a = algebraMap A₀ A₁ p ^ (n + 1) * y v -
        algebraMap A₀ A₁ τ ^ (n + 1) * z * algebraMap A₀ A₁ p ^ k := by
  induction k generalizing v with
  | zero => simpa only [pow_zero, mul_one] using h_base v hv
  | succ k ih =>
    obtain ⟨w, hw, hvw⟩ := h_phi v hv
    obtain ⟨c, z, hc⟩ := ih hw
    have h_frob : algebraMap A₀ B (φ₀ c) =
        algebraMap A₀ B p ^ (n + 1) * φ₂ w -
          (algebraMap A₀ B ξ * algebraMap A₀ B τ) ^ (n + 1) * algebraMap A₁ B (φ₁ z) *
            algebraMap A₀ B p ^ k := by
      have hw' : algebraMap A₁ B (φ₁ (y w)) = φ₂ w :=
        (hφ₁₂ (y w)).symm.trans (congrArg φ₂ (hy w hw))
      have h1 := congrArg (fun t : A₁ ↦ algebraMap A₁ B (φ₁ t)) hc
      simpa only [map_sub, map_mul, map_pow, hφ₀₁, hφ_p, hφ_τ, hw',
        ← IsScalarTower.algebraMap_apply A₀ A₁ B] using h1
    have hξ_B : algebraMap A₀ B ξ = algebraMap A₀ B p * algebraMap A₁ B X := by
      simpa only [map_mul, ← IsScalarTower.algebraMap_apply A₀ A₁ B] using
        congrArg (algebraMap A₁ B) hξ_eq
    let z' : A₁ := algebraMap A₀ A₁ u * X * φ₁ z
    have h_mul : algebraMap A₀ B (u * φ₀ c) = algebraMap A₀ B ξ ^ n *
        algebraMap A₁ B (algebraMap A₀ A₁ p ^ (n + 1) * y v -
          algebraMap A₀ A₁ τ ^ (n + 1) * z' * algebraMap A₀ A₁ p ^ (k + 1)) := by
      have h_uw : algebraMap A₀ B u * φ₂ w = algebraMap A₀ B ξ ^ n * v := hvw.symm
      calc algebraMap A₀ B (u * φ₀ c)
          = algebraMap A₀ B p ^ (n + 1) * (algebraMap A₀ B u * φ₂ w) -
              algebraMap A₀ B ξ ^ n * algebraMap A₀ B ξ * algebraMap A₀ B τ ^ (n + 1) *
                algebraMap A₀ B u * algebraMap A₁ B (φ₁ z) * algebraMap A₀ B p ^ k := by
            rw [map_mul, h_frob, mul_pow, pow_succ (algebraMap A₀ B ξ)]; ring
        _ = algebraMap A₀ B ξ ^ n * (algebraMap A₀ B p ^ (n + 1) * v -
              algebraMap A₀ B τ ^ (n + 1) * (algebraMap A₀ B u * algebraMap A₁ B X *
                algebraMap A₁ B (φ₁ z)) * algebraMap A₀ B p ^ (k + 1)) := by
            rw [h_uw, hξ_B]; ring
        _ = _ := by
            simp only [z', map_sub, map_mul, map_pow, hy v hv,
              ← IsScalarTower.algebraMap_apply A₀ A₁ B]
    obtain ⟨d, hd⟩ := hξ_dvd (u * φ₀ c) ⟨_, h_mul⟩
    rw [hd, map_mul, map_pow] at h_mul
    exact ⟨d, z', h_inj ((hξ_reg.pow n) (by
      simpa only [← IsScalarTower.algebraMap_apply A₀ A₁ B] using h_mul))⟩

/-- **Frobenius contraction.** If `V ⊆ B` lies in the image of `A₁`, every `v ∈ V` satisfies
`ξ ^ n * v = u * φ₂ w` for some `w ∈ V`, `A₀` is `(p, ξ)`-adically precomplete, and `A₁` is
`p`-adically Hausdorff, then `p ^ (n + 1) * v` lies in the image of `A₀` for every `v ∈ V`. -/
theorem exists_algebraMap_eq_of_frob_contraction
    (φ₀ : A₀ →+* A₀) (φ₁ : A₁ →+* A₁) (φ₂ : B →+* B)
    (hφ₀₁ : ∀ a : A₀, φ₁ (algebraMap A₀ A₁ a) = algebraMap A₀ A₁ (φ₀ a))
    (hφ₁₂ : ∀ x : A₁, φ₂ (algebraMap A₁ B x) = algebraMap A₁ B (φ₁ x))
    {p ξ τ u : A₀} {X : A₁} (hξ_eq : algebraMap A₀ A₁ ξ = algebraMap A₀ A₁ p * X)
    (hφ_p : φ₀ p = p) (hφ_τ : φ₀ τ = ξ * τ)
    [IsPrecomplete (span {p, ξ}) A₀] [IsHausdorff (span {algebraMap A₀ A₁ p}) A₁]
    (h_inj : Function.Injective (algebraMap A₁ B)) (hξ_reg : IsLeftRegular (algebraMap A₀ B ξ))
    {n : ℕ} (hξ_dvd : ∀ a : A₀, algebraMap A₀ B ξ ^ n ∣ algebraMap A₀ B a → ξ ^ n ∣ a)
    (h_mem_span : ∀ {k : ℕ} {a : A₀}, algebraMap A₀ A₁ p ^ k ∣ algebraMap A₀ A₁ a →
      a ∈ span {p, ξ} ^ k)
    {V : Set B} (hV : ∀ v ∈ V, ∃ y : A₁, algebraMap A₁ B y = v)
    (h_base : ∀ y : A₁, ∃ (a : A₀) (z : A₁),
      algebraMap A₀ A₁ a = algebraMap A₀ A₁ p ^ (n + 1) * y - algebraMap A₀ A₁ τ ^ (n + 1) * z)
    (h_phi : ∀ v ∈ V, ∃ w ∈ V, algebraMap A₀ B ξ ^ n * v = algebraMap A₀ B u * φ₂ w)
    {v : B} (hv : v ∈ V) :
    ∃ a : A₀, algebraMap A₀ B a = algebraMap A₀ B p ^ (n + 1) * v := by
  classical
  choose! y hy using hV
  have h_approx (k : ℕ) : ∃ (a : A₀) (z : A₁),
      algebraMap A₀ A₁ a = algebraMap A₀ A₁ p ^ (n + 1) * y v -
        algebraMap A₀ A₁ τ ^ (n + 1) * z * algebraMap A₀ A₁ p ^ k :=
    exists_eq_sub_pow_mul_pow_of_frob_contraction φ₀ φ₁ φ₂ hφ₀₁ hφ₁₂ hξ_eq hφ_p hφ_τ h_inj
      hξ_reg hξ_dvd hy (fun w _ ↦ h_base (y w)) h_phi hv k
  choose a z ha using h_approx
  have h_cauchy {k l : ℕ} (hk : k ≤ l) : a k - a l ∈ span {p, ξ} ^ k := by
    refine h_mem_span
      ⟨algebraMap A₀ A₁ τ ^ (n + 1) * (z l * algebraMap A₀ A₁ p ^ (l - k) - z k), ?_⟩
    rw [map_sub, ha k, ha l]
    have hpow : algebraMap A₀ A₁ p ^ k * algebraMap A₀ A₁ p ^ (l - k) =
        algebraMap A₀ A₁ p ^ l := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [← hpow]; ring
  obtain ⟨b, hb⟩ : ∃ b : A₀, ∀ k : ℕ, a k - b ∈ span {p, ξ} ^ k := by
    simpa only [SModEq.sub_mem, smul_eq_mul, mul_top] using
      IsPrecomplete.prec' (I := span {p, ξ}) a fun hk ↦
        SModEq.sub_mem.mpr (by simpa only [smul_eq_mul, mul_top] using h_cauchy hk)
  have hmap_le : (span {p, ξ}).map (algebraMap A₀ A₁) ≤ span {algebraMap A₀ A₁ p} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rcases hr with rfl | rfl
    · exact subset_span rfl
    · rw [hξ_eq]; exact mul_mem_right X _ (subset_span rfl)
  have h_lim : algebraMap A₀ A₁ p ^ (n + 1) * y v = algebraMap A₀ A₁ b := by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I := span {algebraMap A₀ A₁ p}) _ fun k ↦ ?_)
    rw [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
    have hpow_dvd : algebraMap A₀ A₁ p ^ k ∣ algebraMap A₀ A₁ (a k - b) := by
      have hmem : algebraMap A₀ A₁ (a k - b) ∈ (span {p, ξ} ^ k).map (algebraMap A₀ A₁) :=
        mem_map_of_mem _ (hb k)
      rw [Ideal.map_pow] at hmem
      exact mem_span_singleton.mp
        (span_singleton_pow (algebraMap A₀ A₁ p) k ▸ Ideal.pow_right_mono hmap_le k hmem)
    have hsub : algebraMap A₀ A₁ p ^ (n + 1) * y v - algebraMap A₀ A₁ b =
        algebraMap A₀ A₁ (a k - b) +
          algebraMap A₀ A₁ τ ^ (n + 1) * z k * algebraMap A₀ A₁ p ^ k := by
      rw [map_sub, ha k]; ring
    rw [hsub]
    exact dvd_add hpow_dvd (dvd_mul_left _ _)
  exact ⟨b, by
    simpa only [hy v hv, map_mul, map_pow, ← IsScalarTower.algebraMap_apply A₀ A₁ B] using
      congrArg (algebraMap A₁ B) h_lim.symm⟩

/-- Divisor clearing in `B`: if `ξ = p * X` in `A₁`, `e ∣ ξ * (ξ - p)` in `A₀`, `A₁` is saturated
in `B` under multiplication by monic polynomials in `X`, and `e ^ n * y` lies in the image of `A₁`,
then so does `p ^ (2 * n) * y`. -/
theorem exists_algebraMap_eq_pow_mul_of_dvd_mul_sub
    {p ξ e : A₀} {X : A₁} (hξ_eq : algebraMap A₀ A₁ ξ = algebraMap A₀ A₁ p * X)
    (he : e ∣ ξ * (ξ - p))
    (h_monic : ∀ F : A₀[X], F.Monic → ∀ z : B,
      (∃ c : A₁, algebraMap A₁ B c = algebraMap A₁ B (aeval X F) * z) →
      ∃ d : A₁, algebraMap A₁ B d = z)
    {y : B} {n : ℕ} (h_mem : ∃ c : A₁, algebraMap A₁ B c = algebraMap A₀ B e ^ n * y) :
    ∃ d : A₁, algebraMap A₁ B d = algebraMap A₀ B p ^ (2 * n) * y := by
  obtain ⟨t, ht⟩ := he
  obtain ⟨c, hc⟩ := h_mem
  let g : A₁ := X * (X - 1)
  have hg : algebraMap A₀ A₁ p ^ 2 * g = algebraMap A₀ A₁ e * algebraMap A₀ A₁ t := by
    calc algebraMap A₀ A₁ p ^ 2 * g
        = algebraMap A₀ A₁ p * X * (algebraMap A₀ A₁ p * X - algebraMap A₀ A₁ p) := by
            simp only [g]; ring
      _ = algebraMap A₀ A₁ (ξ * (ξ - p)) := by simp only [map_mul, map_sub, hξ_eq]
      _ = algebraMap A₀ A₁ e * algebraMap A₀ A₁ t := by rw [ht, map_mul]
  have hg_B : algebraMap A₀ B p ^ 2 * algebraMap A₁ B g =
      algebraMap A₀ B e * algebraMap A₀ B t := by
    simpa only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply A₀ A₁ B] using
      congrArg (algebraMap A₁ B) hg
  let F : A₀[X] := (Polynomial.X * (Polynomial.X - C 1)) ^ n
  have hF : F.Monic := ((monic_X (R := A₀)).mul (monic_X_sub_C (1 : A₀))).pow n
  refine h_monic F hF (algebraMap A₀ B p ^ (2 * n) * y) ⟨algebraMap A₀ A₁ t ^ n * c, ?_⟩
  have haeval : aeval X F = g ^ n := by simp [F, g]
  rw [haeval, map_mul, map_pow, map_pow, hc, ← IsScalarTower.algebraMap_apply A₀ A₁ B]
  calc algebraMap A₀ B t ^ n * (algebraMap A₀ B e ^ n * y)
      = (algebraMap A₀ B e * algebraMap A₀ B t) ^ n * y := by ring
    _ = (algebraMap A₀ B p ^ 2 * algebraMap A₁ B g) ^ n * y := by rw [hg_B]
    _ = algebraMap A₁ B g ^ n * (algebraMap A₀ B p ^ (2 * n) * y) := by
          rw [mul_pow, ← pow_mul]; ring

end Contraction

section CyclotomicDivisor

/-- In `W(S)` for a perfect `𝔽_p`-algebra `S`, `φ⁻¹(μ) = [ε^(1/p)] - 1` divides `ξ - p`. -/
theorem frobeniusEquiv_symm_mu_dvd_xi_sub_natCast (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S]
    [CharP S p] [PerfectRing S p] (ε : S) :
    (WittVector.frobeniusEquiv p S).symm (mu p ε) ∣ xi p ε - (p : WittVector p S) := by
  have hτ : (WittVector.frobeniusEquiv p S).symm (mu p ε) =
      WittVector.teichmuller p ((_root_.frobeniusEquiv S p).symm ε) - 1 := by
    rw [mu_eq, map_sub, WittVector.frobeniusEquiv_symm_teichmuller, map_one]
  have hsub : xi p ε - (p : WittVector p S) =
      ∑ j ∈ Finset.range p,
        (WittVector.teichmuller p ((_root_.frobeniusEquiv S p).symm ε) ^ j - 1) := by
    simp [xi_eq, Finset.sum_sub_distrib]
  rw [hτ, hsub]
  exact Finset.dvd_sum fun j _ ↦ sub_one_dvd_pow_sub_one _ j

/-- Cyclotomic divisor clearing: in a tower `W(S) → A₁ → B` where `ξ = p * X` in `A₁` and `A₁` is
monic-polynomial saturated in `B`, if `e ∣ μ` in `W(S)` and `e ^ n * y` lies in the image of `A₁`,
then so does `p ^ (2 * n) * y`. -/
theorem exists_algebraMap_eq_pow_mul_of_dvd_mu {p : ℕ} [Fact p.Prime] {S A₁ B : Type*}
    [CommRing S] [CharP S p] [PerfectRing S p] [CommRing A₁] [CommRing B]
    [Algebra (WittVector p S) A₁] [Algebra A₁ B] [Algebra (WittVector p S) B]
    [IsScalarTower (WittVector p S) A₁ B] {ε : S} {e : WittVector p S} {X : A₁}
    (hξ_eq : algebraMap (WittVector p S) A₁ (xi p ε) = (p : A₁) * X)
    (he : e ∣ mu p ε)
    (h_monic : ∀ F : (WittVector p S)[X], F.Monic → ∀ z : B,
      (∃ c : A₁, algebraMap A₁ B c = algebraMap A₁ B (aeval X F) * z) →
      ∃ d : A₁, algebraMap A₁ B d = z)
    {y : B} {n : ℕ}
    (h_mem : ∃ c : A₁, algebraMap A₁ B c = algebraMap (WittVector p S) B e ^ n * y) :
    ∃ d : A₁, algebraMap A₁ B d = (p : B) ^ (2 * n) * y := by
  have he' : e ∣ xi p ε * (xi p ε - (p : WittVector p S)) :=
    he.trans (by
      rw [mu_eq_xi_mul_frobeniusEquiv_symm p ε]
      exact mul_dvd_mul_left _ (frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε))
  simpa only [map_natCast] using
    exists_algebraMap_eq_pow_mul_of_dvd_mul_sub (p := (p : WittVector p S))
      (by simpa only [map_natCast] using hξ_eq) he' h_monic h_mem

end CyclotomicDivisor

end TauCeti.Perfectoid
