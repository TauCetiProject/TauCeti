/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Bounded-pole denominator cancellation and fixed-point descent in away localizations

Let `S` be a localization of a commutative semiring `R` away from `μ : R`, with compatible
endomorphisms `φR : R →+* R` and `φS : S →+* S`, and an `S`-algebra `K` carrying an antitone
multiplicative `ℤ`-filtration `F : ℤ → Submodule R K`. If every `φR^[n] μ ∈ F 1` and `μ` divides
every `c : R` whose iterates `φR^[n] c` all lie in `F 1`, then any `y : S` with `φS^[n] y ∈ F (-a)`
for all `n` satisfies `ν ^ a • y ∈ range (algebraMap R S)` whenever `μ ∣ ν`.

## Main results

* `IsLocalization.Away.exists_algebraMap_eq_pow_smul_of_mem_filtration`,
  `IsLocalization.Away.exists_algebraMap_eq_and_fixed_of_mem_filtration`: bounded-pole denominator
  cancellation and `φS`-fixed descent along an antitone multiplicative `ℤ`-filtration.
* `IsLocalization.Away.exists_algebraMap_eq_pow_smul_of_mem_span_zpow`,
  `IsLocalization.Away.exists_algebraMap_eq_and_fixed_of_mem_range`: specializations to
  `D ∙ (t ^ k : K)`.
* `IsLocalization.Away.exists_algebraMap_eq_of_pow_mul_mem_range_fixed`: fixed-point descent from
  `R` to an away localization `K₀` of `A₀` via an intermediate ring `A`.

## Attribution

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean` (`New.Period.pow_smul_mem_range_BPlus` and
`New.Period.Bmax.exists_padic_eq_of_frobEnd_fixed`).
-/

public section

namespace IsLocalization.Away

section Filtration

variable {R S K : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring K]
  [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  {μ : R} [IsLocalization.Away μ S] {φR : R →+* R} {φS : S →+* S} {F : ℤ → Submodule R K}
  (hφ : ∀ r : R, φS (algebraMap R S r) = algebraMap R S (φR r))
  (hF_anti : Antitone F)
  (hF_mul : ∀ m n : ℤ, ∀ x ∈ F m, ∀ z ∈ F n, x * z ∈ F (m + n))
  (hμ_mem : ∀ n : ℕ, algebraMap R K (φR^[n] μ) ∈ F 1)
  (hμ_dvd : ∀ c : R, (∀ n : ℕ, algebraMap R K (φR^[n] c) ∈ F 1) → μ ∣ c)

include hφ hF_anti hF_mul hμ_mem hμ_dvd in
/-- **Bounded-pole denominator cancellation along a multiplicative `ℤ`-filtration.** Any `y : S`
with `φS^[n] y ∈ F (-a)` for all `n` satisfies `ν ^ a • y ∈ range (algebraMap R S)` for `μ ∣ ν`. -/
theorem exists_algebraMap_eq_pow_smul_of_mem_filtration {y : S} {a : ℕ} {ν : R} (hν : μ ∣ ν)
    (hy : ∀ n : ℕ, algebraMap S K (φS^[n] y) ∈ F (-(a : ℤ))) :
    ∃ c : R, algebraMap R S c = ν ^ a • y := by
  obtain ⟨s, rfl⟩ := hν
  obtain ⟨N, c, hc⟩ := IsLocalization.Away.surj μ ((μ * s) ^ a • y)
  have hφ_iter (n : ℕ) (r : R) : φS^[n] (algebraMap R S r) = algebraMap R S (φR^[n] r) :=
    (Function.Semiconj.iterate_right (fun x ↦ (hφ x).symm) n r).symm
  have hφS_mul (n : ℕ) (x z : S) : φS^[n] (x * z) = φS^[n] x * φS^[n] z := by
    induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
  have hφS_pow (n k : ℕ) (x : S) : φS^[n] (x ^ k) = φS^[n] x ^ k := by
    induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
  have hpow_mem {x : K} (hx : x ∈ F 1) (k : ℕ) : x ^ (k + 1) ∈ F ((k + 1 : ℕ) : ℤ) := by
    induction k with | zero => simpa using hx | succ k ih =>
      rw [pow_succ, Nat.cast_succ]; exact hF_mul _ _ _ ih _ hx
  induction N generalizing c with
  | zero => exact ⟨c, by simpa using hc.symm⟩
  | succ N ih =>
    obtain ⟨d, rfl⟩ : μ ∣ c := hμ_dvd c fun n ↦ by
      have h_eq : algebraMap R K (φR^[n] c) = (φR^[n] s ^ a) •
          (algebraMap S K (φS^[n] y) * algebraMap R K (φR^[n] μ) ^ (a + (N + 1))) := by
        have h_iter := congrArg (fun z : S ↦ algebraMap S K (φS^[n] z)) hc.symm
        simp only [Algebra.smul_def, mul_pow, map_mul, map_pow, hφS_mul, hφS_pow, hφ_iter,
          ← IsScalarTower.algebraMap_apply] at h_iter ⊢
        rw [h_iter]; ring
      rw [h_eq]
      refine Submodule.smul_mem _ _ (hF_anti (by omega : (1 : ℤ) ≤ (N + 1 : ℕ)) ?_)
      have h_mul := hF_mul _ _ _ (hy n) _ (hpow_mem (hμ_mem n) (a + N))
      have h_idx : -(a : ℤ) + ((a + N + 1 : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) := by omega
      rwa [h_idx] at h_mul
    refine ih d ((IsLocalization.Away.algebraMap_isUnit (S := S) μ).mul_left_cancel ?_)
    rw [← map_mul, ← hc]; ring

include hφ hF_anti hF_mul hμ_mem hμ_dvd in
/-- **Fixed-point descent along a multiplicative `ℤ`-filtration.** When `algebraMap R S` is
injective, any `φS`-fixed element of `S` lying in `F 0` descends to a `φR`-fixed element of `R`. -/
theorem exists_algebraMap_eq_and_fixed_of_mem_filtration
    (hinj : Function.Injective (algebraMap R S))
    {y : S} (hfix : φS y = y) (hy : algebraMap S K y ∈ F 0) :
    ∃ c : R, algebraMap R S c = y ∧ φR c = c := by
  obtain ⟨c, rfl⟩ : ∃ c : R, algebraMap R S c = y := by
    simpa using exists_algebraMap_eq_pow_smul_of_mem_filtration hφ hF_anti hF_mul hμ_mem hμ_dvd
      (a := 0) (dvd_refl μ) fun n ↦ by simpa [Function.iterate_fixed hfix n] using hy
  exact ⟨c, rfl, hinj (by rw [← hφ, hfix])⟩

end Filtration

section SpanZPow

variable {R S D K : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring D] [CommSemiring K]
  [Algebra R S] [Algebra R D] [Algebra R K] [Algebra S K] [Algebra D K]
  [IsScalarTower R S K] [IsScalarTower R D K]
  {μ : R} [IsLocalization.Away μ S] {φR : R →+* R} {φS : S →+* S} {t : Kˣ} {t₀ : D}
  (hφ : ∀ r : R, φS (algebraMap R S r) = algebraMap R S (φR r)) (ht : algebraMap D K t₀ = t)
  (hμ_mem : ∀ n : ℕ, algebraMap R K (φR^[n] μ) ∈ D ∙ (t : K))
  (hμ_dvd : ∀ c : R, (∀ n : ℕ, algebraMap R K (φR^[n] c) ∈ D ∙ (t : K)) → μ ∣ c)

include hφ ht hμ_mem hμ_dvd in
/-- **Bounded-pole denominator cancellation for a principal `zpow`-filtration.** Specialization to
the filtration `k ↦ D ∙ (t ^ k : K)` defined by a unit `t : Kˣ` in the image of `D`. -/
theorem exists_algebraMap_eq_pow_smul_of_mem_span_zpow {y : S} {a : ℕ} {ν : R} (hν : μ ∣ ν)
    (hy : ∀ n : ℕ, algebraMap S K (φS^[n] y) ∈ D ∙ ((t ^ (-(a : ℤ)) : Kˣ) : K)) :
    ∃ c : R, algebraMap R S c = ν ^ a • y := by
  let F : ℤ → Submodule R K := fun k ↦ (D ∙ ((t ^ k : Kˣ) : K)).restrictScalars R
  have hF_anti : Antitone F := fun m n hmn x hx ↦ by
    obtain ⟨k, rfl⟩ := Int.le.dest hmn
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine Submodule.mem_span_singleton.mpr ⟨d * t₀ ^ k, ?_⟩
    simp only [Algebra.smul_def, map_mul, map_pow, ht, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val]; ring
  have hF_mul : ∀ m n : ℤ, ∀ x ∈ F m, ∀ z ∈ F n, x * z ∈ F (m + n) := fun m n x hx z hz ↦ by
    obtain ⟨d₁, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨d₂, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine Submodule.mem_span_singleton.mpr ⟨d₁ * d₂, ?_⟩
    simp only [Algebra.smul_def, map_mul, zpow_add, Units.val_mul]; ring
  exact exists_algebraMap_eq_pow_smul_of_mem_filtration hφ hF_anti hF_mul
    (fun n ↦ by simpa [F] using hμ_mem n)
    (fun c hc ↦ hμ_dvd c fun n ↦ by simpa [F] using hc n) hν hy

include hφ ht hμ_mem hμ_dvd in
/-- **Fixed-point descent for a principal `zpow`-filtration.** When `algebraMap R S` is injective,
any `φS`-fixed element of `S` landing in `D` descends to a `φR`-fixed element of `R`. -/
theorem exists_algebraMap_eq_and_fixed_of_mem_range (hinj : Function.Injective (algebraMap R S))
    {y : S} (hfix : φS y = y) {x : D} (hx : algebraMap S K y = algebraMap D K x) :
    ∃ c : R, algebraMap R S c = y ∧ φR c = c := by
  obtain ⟨c, rfl⟩ : ∃ c : R, algebraMap R S c = y := by
    simpa using exists_algebraMap_eq_pow_smul_of_mem_span_zpow hφ ht hμ_mem hμ_dvd (a := 0)
      (dvd_refl μ) fun n ↦ by
        rw [Function.iterate_fixed hfix n, hx]
        exact Submodule.mem_span_singleton.mpr ⟨x, by simp [Algebra.smul_def]⟩
  exact ⟨c, rfl, hinj (by rw [← hφ, hfix])⟩

end SpanZPow

section FixedPointLocalization

variable {A₀ K₀ A R : Type*} [CommSemiring A₀] [CommSemiring K₀] [CommSemiring A] [CommSemiring R]
  [Algebra A₀ K₀] [Algebra A₀ A] [Algebra A₀ R] [Algebra A R] [Algebra K₀ R]
  [IsScalarTower A₀ A R] [IsScalarTower A₀ K₀ R]

/-- **Fixed-point localization descent.** If `K₀` is a localization of `A₀` away from `p`, `φA` and
`φR` are compatible with `algebraMap A R` injective and `φR` fixing `p`, and every `φA`-fixed
element of `A` lies in `A₀`, then any `φR`-fixed `c : R` with `p ^ m * c` lifting to `A` lies in
the image of `K₀`. -/
theorem exists_algebraMap_eq_of_pow_mul_mem_range_fixed
    (p : A₀) [IsLocalization.Away p K₀] {φA : A →+* A} {φR : R →+* R}
    (hφ : ∀ a : A, φR (algebraMap A R a) = algebraMap A R (φA a))
    (hφp : φR (algebraMap A₀ R p) = algebraMap A₀ R p)
    (hinj : Function.Injective (algebraMap A R))
    (hfix_A : ∀ a : A, φA a = a → ∃ b : A₀, algebraMap A₀ A b = a)
    {c : R} (hc : φR c = c) {m : ℕ} {a : A} (ha : algebraMap A R a = algebraMap A₀ R p ^ m * c) :
    ∃ q : K₀, algebraMap K₀ R q = c := by
  have ha_fix : φA a = a := hinj (by rw [← hφ, ha, map_mul, map_pow, hφp, hc])
  obtain ⟨b, rfl⟩ := hfix_A a ha_fix
  refine ⟨IsLocalization.mk' K₀ b (⟨p ^ m, m, rfl⟩ : Submonoid.powers p), ?_⟩
  rw [TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply A₀ K₀ R, IsScalarTower.algebraMap_apply A₀ A R, ha,
    ← mul_assoc, ← mul_pow, IsScalarTower.algebraMap_apply A₀ K₀ R, ← map_mul,
    mul_comm (IsLocalization.Away.invSelf p : K₀), IsLocalization.Away.mul_invSelf, map_one,
    one_pow, one_mul]
end FixedPointLocalization
end IsLocalization.Away
