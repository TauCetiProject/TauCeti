/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Multiplicity
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Approximation-kernel and infinite-divisibility criteria for `θ : B⁺ → ℂ_p`

General commutative-algebra criteria underlying the kernel and infinite-divisibility properties of
Fontaine's map `θ : B⁺ → ℂ_p` along `p`-power approximations modulo a cyclotomic period `μ`:

* `RingHom.dvd_of_forall_iterate_map_eq_zero`,
  `RingHom.ker_eq_span_singleton_of_approx`: divisibility in `B` from iterated kernels on
  `A`, and `ker θB = Ideal.span {h ξ}` under `p`-power approximation modulo `μ`.
* `RingHom.eq_zero_of_forall_pow_dvd_of_approx`: infinite-divisibility vanishing via
  polynomial reduction modulo `p` (applied to `ξ - p a` in `B⁺`).

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`
  (`New.Period.BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero`, `New.Period.thetaBPlus_eq_zero_iff`,
  `New.Period.BPlus.eq_zero_of_forall_pow_dvd`).
-/

public section

namespace RingHom

section IteratedKernel

variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

/-- Transfer of iterated-endomorphism kernel divisibility from `A` to `B` along `p`-power
approximations modulo an element `μ` killed by all `θA ∘ φA^[s j]`. -/
theorem dvd_of_forall_iterate_map_eq_zero (h : A →+* B) (φA : A →+* A) (φB : B →+* B)
    (hφ : ∀ a : A, φB (h a) = h (φA a)) (θA : A →+* R) (θB : B →+* R)
    (hθ : ∀ a : A, θB (h a) = θA a) {p μ ν : A} (hp : IsUnit (h p)) {s : ℕ → ℕ}
    (hμ : ∀ j : ℕ, θA (φA^[s j] μ) = 0) {y : B}
    (happrox : ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h p ^ n * h μ * z)
    (hν : ∀ a : A, (∀ j : ℕ, θA (φA^[s j] a) = 0) → ν ∣ a)
    (hy : ∀ j : ℕ, θB (φB^[s j] y) = 0) : h ν ∣ y := by
  obtain ⟨n, a, z, hyn⟩ := happrox
  have hcomm (k : ℕ) (x : A) : φB^[k] (h x) = h (φA^[k] x) :=
    ((Function.Semiconj.iterate_right (f := h) (fun b ↦ (hφ b).symm) k) x).symm
  have hνμ : ν ∣ μ := hν μ hμ
  have hνa : ν ∣ a := by
    refine hν a fun j ↦ ?_
    have heq := congrArg (fun u ↦ θB (φB^[s j] u)) hyn
    simpa only [iterate_map_mul, iterate_map_add, hcomm, map_mul, map_add, hθ, hy j, hμ j,
      mul_zero, zero_mul, add_zero] using heq.symm
  exact (hp.pow n).dvd_mul_left.mp
    (hyn ▸ dvd_add (map_dvd h hνa) (((map_dvd h hνμ).mul_left _).mul_right _))

/-- Under `p`-power approximation modulo `μ ∈ ker θA`, `ker θA = (ξ)` gives `ker θB = (h ξ)`. -/
theorem ker_eq_span_singleton_of_approx (h : A →+* B) (θA : A →+* R) (θB : B →+* R)
    (hθ : ∀ a : A, θB (h a) = θA a) {p ξ μ : A} (hp : IsUnit (h p)) (hμ : θA μ = 0)
    (hker : ∀ a : A, θA a = 0 ↔ ξ ∣ a)
    (happrox : ∀ y : B, ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h p ^ n * h μ * z) :
    _root_.RingHom.ker θB = Ideal.span {h ξ} := by
  ext y
  rw [_root_.RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨fun hy ↦ h.dvd_of_forall_iterate_map_eq_zero (_root_.RingHom.id A) (_root_.RingHom.id B)
    (fun _ ↦ rfl) θA θB hθ hp (s := fun _ ↦ 0) (fun _ ↦ by simpa using hμ) (happrox y)
    (fun a ha ↦ (hker a).mp (by simpa using ha 0)) (fun _ ↦ by simpa using hy), ?_⟩
  rintro ⟨c, rfl⟩
  rw [map_mul, hθ, (hker ξ).mpr dvd_rfl, zero_mul]

end IteratedKernel

section InfiniteDivisibility

/-- **Infinite-divisibility vanishing.** Under `(p)`-adic separatedness of `A₀`, `p`-denominator
clearing into `A₀`, polynomial reduction `F : A₀ →+* K[X]` with `ker F ⊆ (p)` and `F x = X - C r`,
and `ι x ^ m ∣ ι c → x ^ m ∣ c`, any `y : B` divisible by `ι x ^ m` for all `m` is `0`. -/
theorem eq_zero_of_forall_pow_dvd_of_approx {A₀ B K : Type*} [CommRing A₀] [CommRing B] [CommRing K]
    (ι : A₀ →+* B) (F : A₀ →+* Polynomial K) {p x : A₀} {r : K}
    [IsHausdorff (Ideal.span {p}) A₀] (hp : IsUnit (ι p))
    (hclear : ∀ y : B, ∃ (n : ℕ) (b : A₀), ι p ^ n * y = ι b)
    (hFker : ∀ c : A₀, F c = 0 → p ∣ c) (hFx : F x = Polynomial.X - Polynomial.C r)
    (hdesc : ∀ (m : ℕ) (c : A₀), ι x ^ m ∣ ι c → x ^ m ∣ c) {y : B}
    (hy : ∀ m : ℕ, ι x ^ m ∣ y) : y = 0 := by
  by_contra hne
  obtain ⟨n, b, hb⟩ := hclear y
  have hbne : b ≠ 0 := by
    rintro rfl; exact hne ((hp.pow n).mul_right_eq_zero.mp (by simpa using hb))
  have hfin : FiniteMultiplicity p b := by
    by_contra hnf
    exact hbne (IsHausdorff.eq_zero_of_forall_pow_dvd p (FiniteMultiplicity.not_iff_forall.mp hnf))
  obtain ⟨c, hc, hpc⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hFc : F c ≠ 0 := fun h0 ↦ hpc (hFker c h0)
  have hdvd_c (m : ℕ) : x ^ m ∣ c := by
    refine hdesc m c ((hp.pow (multiplicity p b)).dvd_mul_left.mp ?_)
    rw [← map_pow ι p, ← map_mul, ← hc, ← hb]
    exact (hy m).mul_left _
  exact Polynomial.pow_rootMultiplicity_not_dvd hFc r
    (by simpa [hFx] using map_dvd F (hdvd_c (Polynomial.rootMultiplicity r (F c) + 1)))

end InfiniteDivisibility

end RingHom
