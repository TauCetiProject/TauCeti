/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Find
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Kernels of iterated endomorphisms, divisibility descent, and infinite-divisibility vanishing

General commutative-algebra criteria underlying the kernel and divisibility properties of
Fontaine's map `θ : B⁺ → ℂ_p`.

## Main results

* `TauCeti.dvd_of_forall_iterate_map_eq_zero`, `TauCeti.ker_eq_span_singleton_of_approx`:
  divisibility in `B` from iterated kernels on `A`, and `ker θB = Ideal.span {h ξ}`.
* `TauCeti.surjective_of_surjective_comp_away`: surjectivity onto a localization away from `θA p`.
* `TauCeti.pow_dvd_of_map_pow_dvd`: descent of `ξ ^ n`-divisibility from `n = 1`.
* `TauCeti.eq_zero_of_forall_pow_dvd_mul`: infinite-divisibility vanishing via polynomial
  reduction modulo `p`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.thetaBPlus_surjective`,
  `New.Period.BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero`, `New.Period.thetaBPlus_eq_zero_iff`,
  `New.Period.xi_pow_dvd_of_algebraMap_BPlus_dvd`, `New.Period.BPlus.eq_zero_of_forall_pow_dvd`).
-/

public section

namespace TauCeti

section IteratedKernel

variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

/-- Transfer of iterated-endomorphism kernel divisibility from `A` to `B` along `p`-power
approximations modulo a universally killed element `μ`. -/
theorem dvd_of_forall_iterate_map_eq_zero (h : A →+* B) (φA : A →+* A) (φB : B →+* B)
    (hφ : ∀ a : A, φB (h a) = h (φA a)) (θA : A →+* R) (θB : B →+* R)
    (hθ : ∀ a : A, θB (h a) = θA a) {p μ ν : A} (hp : IsUnit (h p))
    (hμ : ∀ j : ℕ, θA (φA^[j] μ) = 0) {y : B}
    (happrox : ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h p ^ n * h μ * z)
    {s : ℕ → ℕ} (hν : ∀ a : A, (∀ j : ℕ, θA (φA^[s j] a) = 0) → ν ∣ a)
    (hy : ∀ j : ℕ, θB (φB^[s j] y) = 0) : h ν ∣ y := by
  obtain ⟨n, a, z, hyn⟩ := happrox
  have hcomm (k : ℕ) (x : A) : φB^[k] (h x) = h (φA^[k] x) := by
    induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', ih, hφ]
  have hadd (k : ℕ) (u v : B) : φB^[k] (u + v) = φB^[k] u + φB^[k] v := by
    induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', ih]
  have hmul (k : ℕ) (u v : B) : φB^[k] (u * v) = φB^[k] u * φB^[k] v := by
    induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', ih]
  have hνμ : ν ∣ μ := hν μ fun j ↦ hμ (s j)
  have hνa : ν ∣ a := by
    refine hν a fun j ↦ ?_
    have heq := congrArg (fun u ↦ θB (φB^[s j] u)) hyn
    rw [hmul, hadd, hmul, hmul, hcomm, hcomm, map_mul, map_add, map_mul, map_mul, hθ, hθ, hy j,
      hμ (s j), mul_zero, zero_mul, add_zero] at heq
    exact heq.symm
  exact (hp.pow n).dvd_mul_left.mp
    (hyn ▸ dvd_add (map_dvd h hνa) (((map_dvd h hνμ).mul_left _).mul_right _))

/-- Under `p`-power approximation modulo `μ ∈ ker θA`, `ker θA = (ξ)` gives `ker θB = (h ξ)`. -/
theorem ker_eq_span_singleton_of_approx (h : A →+* B) (θA : A →+* R) (θB : B →+* R)
    (hθ : ∀ a : A, θB (h a) = θA a) {p ξ μ : A} (hp : IsUnit (h p)) (hμ : θA μ = 0)
    (hker : ∀ a : A, θA a = 0 ↔ ξ ∣ a)
    (happrox : ∀ y : B, ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h p ^ n * h μ * z) :
    RingHom.ker θB = Ideal.span {h ξ} := by
  ext y
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨fun hy ↦ dvd_of_forall_iterate_map_eq_zero h (RingHom.id A) (RingHom.id B)
    (fun _ ↦ rfl) θA θB hθ hp (fun j ↦ by simpa using hμ) (happrox y) (s := fun _ ↦ 0)
    (fun a ha ↦ (hker a).mp (by simpa using ha 0)) (fun _ ↦ by simpa using hy), ?_⟩
  rintro ⟨c, rfl⟩
  rw [map_mul, hθ, (hker ξ).mpr dvd_rfl, zero_mul]

/-- If `θA : A →+* R₀` is surjective, `R` is the localization of `R₀` away from `θA p`, `h p` is a
unit in `B`, and `θB ∘ h = algebraMap R₀ R ∘ θA`, then `θB` is surjective. -/
theorem surjective_of_surjective_comp_away {R₀ : Type*} [CommRing R₀] [Algebra R₀ R]
    (h : A →+* B) (θA : A →+* R₀) (θB : B →+* R) {p : A} [IsLocalization.Away (θA p) R]
    (hθ : ∀ a : A, θB (h a) = algebraMap R₀ R (θA a)) (hsurj : Function.Surjective θA)
    (hp : IsUnit (h p)) : Function.Surjective θB := by
  obtain ⟨u, hu⟩ := hp
  intro r
  obtain ⟨⟨r₀, _, n, rfl⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (θA p)) r
  obtain ⟨a, rfl⟩ := hsurj r₀
  refine ⟨h a * ↑u⁻¹ ^ n,
    ((IsLocalization.Away.algebraMap_isUnit (θA p)).pow n).mul_right_cancel ?_⟩
  have hr' : r * algebraMap R₀ R (θA p) ^ n = algebraMap R₀ R (θA a) := by simpa using hr
  rw [hr', ← hθ p, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, ← hu, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_pow, mul_one, hθ a]

end IteratedKernel

section Divisibility

variable {A B : Type*} [CommRing A] [CommRing B]

/-- If `h ξ` is regular and `h ξ ∣ h a → ξ ∣ a`, then `h ξ ^ n ∣ h a → ξ ^ n ∣ a` for all `n`. -/
theorem pow_dvd_of_map_pow_dvd (h : A →+* B) {ξ : A} (hreg : IsRegular (h ξ))
    (h1 : ∀ a : A, h ξ ∣ h a → ξ ∣ a) : ∀ {n : ℕ} {a : A}, h ξ ^ n ∣ h a → ξ ^ n ∣ a
  | 0, _, _ => by simp
  | n + 1, a, hdvd => by
    obtain ⟨b, rfl⟩ := h1 a ((dvd_pow_self (h ξ) (Nat.succ_ne_zero n)).trans hdvd)
    obtain ⟨w, hw⟩ := hdvd
    rw [pow_succ', mul_assoc, map_mul] at hw
    exact pow_succ' ξ n ▸ mul_dvd_mul_left ξ (pow_dvd_of_map_pow_dvd h hreg h1 ⟨w, hreg.left hw⟩)

/-- **Infinite-divisibility vanishing.** Under `(p)`-adic separatedness of `A₀`, `p`-denominator
clearing into `A₀`, polynomial reduction `F : A₀ →+* K[X]` with `ker F = (p)` and `F x = X - C r`,
and `ι x ^ m ∣ ι c → x ^ m ∣ c`, any `y : B` divisible by `(ι p * ι x) ^ m` for all `m` is `0`. -/
theorem eq_zero_of_forall_pow_dvd_mul {A₀ K : Type*} [CommRing A₀] [CommRing K]
    (ι : A₀ →+* B) (F : A₀ →+* Polynomial K) {p x : A₀} {r : K}
    [IsHausdorff (Ideal.span {p}) A₀] (hp : IsUnit (ι p))
    (hclear : ∀ y : B, ∃ (n : ℕ) (b : A₀), ι p ^ n * y = ι b)
    (hFker : ∀ c : A₀, p ∣ c ↔ F c = 0) (hFx : F x = Polynomial.X - Polynomial.C r)
    (hdesc : ∀ (m : ℕ) (c : A₀), ι x ^ m ∣ ι c → x ^ m ∣ c) {y : B}
    (hy : ∀ m : ℕ, (ι p * ι x) ^ m ∣ y) : y = 0 := by
  classical
  by_contra hne
  obtain ⟨n, b, hb⟩ := hclear y
  have hbne : b ≠ 0 := by
    rintro rfl; exact hne ((hp.pow n).mul_right_eq_zero.mp (by simpa using hb))
  have hndvd : ∃ m : ℕ, ¬ p ^ m ∣ b := by
    by_contra hall; push Not at hall; exact hbne (IsHausdorff.eq_zero_of_forall_pow_dvd p hall)
  set m₀ := Nat.find hndvd with hm₀
  have hm₀_pos : 0 < m₀ :=
    Nat.pos_of_ne_zero fun h0 ↦ Nat.find_spec hndvd (by rw [← hm₀, h0, pow_zero]; exact one_dvd b)
  obtain ⟨c, hc⟩ := of_not_not (Nat.find_min hndvd (Nat.sub_lt hm₀_pos Nat.one_pos))
  rw [← hm₀] at hc
  have hpc : ¬ p ∣ c := fun ⟨d, hd⟩ ↦ Nat.find_spec hndvd
    ⟨d, hc.trans (by rw [hd, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm₀_pos])⟩
  have hFc : F c ≠ 0 := fun h0 ↦ hpc ((hFker c).mpr h0)
  have hdvd_c (m : ℕ) : x ^ m ∣ c := by
    refine hdesc m c ((hp.pow (m₀ - 1)).dvd_mul_left.mp (dvd_of_mul_left_dvd (a := ι p ^ m) ?_))
    rw [← mul_pow, ← map_pow, ← map_mul ι (p ^ (m₀ - 1)) c, ← hc, ← hb]
    exact (hy m).mul_left _
  exact Polynomial.pow_rootMultiplicity_not_dvd hFc r
    (by simpa [hFx] using map_dvd F (hdvd_c (Polynomial.rootMultiplicity r (F c) + 1)))

end Divisibility

end TauCeti
