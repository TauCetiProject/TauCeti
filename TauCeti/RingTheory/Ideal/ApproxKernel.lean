/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps

/-!
# Divisibility and kernel criteria under `p`-power approximation

General commutative-semiring criteria for transferring divisibility and principal-ideal kernels
along a ring homomorphism `h : A →+* B` when every element of `B` admits `p`-power approximations
from `A` modulo an element `μ` in the kernel:

* `RingHom.dvd_of_forall_map_eq_zero`: transfers divisibility by `h ν` from a family of
  homomorphisms `θA : ι → A →+* R` to a commuting family `θB : ι → B →+* R`.
* `RingHom.dvd_of_forall_iterate_map_eq_zero`: specialization to iterated endomorphisms
  `θA ∘ φA^[s j]` and `θB ∘ φB^[s j]`.
* `RingHom.ker_eq_span_singleton_of_approx`: deduces `ker θB = Ideal.span {h ξ}` from
  `ker θA = Ideal.span {ξ}` under `p`-power approximation modulo `μ ∈ ker θA`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`
  (`New.Period.BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero`, `New.Period.thetaBPlus_eq_zero_iff`).
-/

public section

namespace RingHom

variable {A B R : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring R]

/-- Transfer of simultaneous-kernel divisibility from `A` to `B` along a `p`-power approximation
modulo an element `μ` killed by every `θA j`. -/
theorem dvd_of_forall_map_eq_zero {ι : Type*} (h : A →+* B) (θA : ι → A →+* R)
    (θB : ι → B →+* R) (hθ : ∀ (j : ι) (a : A), θB j (h a) = θA j a) {p μ ν : A}
    (hp : IsUnit (h p)) (hμ : ∀ j : ι, θA j μ = 0) {y : B}
    (happrox : ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h p ^ n * h μ * z)
    (hν : ∀ a : A, (∀ j : ι, θA j a = 0) → ν ∣ a) (hy : ∀ j : ι, θB j y = 0) : h ν ∣ y := by
  obtain ⟨n, a, z, hyn⟩ := happrox
  have hνμ : ν ∣ μ := hν μ hμ
  have hνa : ν ∣ a := by
    refine hν a fun j ↦ ?_
    have heq := congrArg (θB j) hyn
    simpa only [map_mul, map_add, hθ, hy j, hμ j, mul_zero, zero_mul, add_zero] using heq.symm
  exact (hp.pow n).dvd_mul_left.mp
    (hyn ▸ dvd_add (map_dvd h hνa) (((map_dvd h hνμ).mul_left _).mul_right _))

/-- Transfer of iterated-endomorphism kernel divisibility from `A` to `B` along `p`-power
approximations modulo an element `μ` killed by all `θA ∘ φA^[s j]`. -/
theorem dvd_of_forall_iterate_map_eq_zero (h : A →+* B) (φA : A →+* A) (φB : B →+* B)
    (hφ : ∀ a : A, φB (h a) = h (φA a)) (θA : A →+* R) (θB : B →+* R)
    (hθ : ∀ a : A, θB (h a) = θA a) {p μ ν : A} (hp : IsUnit (h p)) {s : ℕ → ℕ}
    (hμ : ∀ j : ℕ, θA (φA^[s j] μ) = 0) {y : B}
    (happrox : ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h p ^ n * h μ * z)
    (hν : ∀ a : A, (∀ j : ℕ, θA (φA^[s j] a) = 0) → ν ∣ a)
    (hy : ∀ j : ℕ, θB (φB^[s j] y) = 0) : h ν ∣ y := by
  let ψA (j : ℕ) : A →+* R := θA.comp
    { toFun := φA^[s j], map_one' := iterate_map_one φA _, map_mul' := iterate_map_mul φA _,
      map_zero' := iterate_map_zero φA _, map_add' := iterate_map_add φA _ }
  let ψB (j : ℕ) : B →+* R := θB.comp
    { toFun := φB^[s j], map_one' := iterate_map_one φB _, map_mul' := iterate_map_mul φB _,
      map_zero' := iterate_map_zero φB _, map_add' := iterate_map_add φB _ }
  refine h.dvd_of_forall_map_eq_zero ψA ψB (fun j a ↦ ?_) hp hμ happrox hν hy
  have hcomm : φB^[s j] (h a) = h (φA^[s j] a) :=
    ((Function.Semiconj.iterate_right (f := h) (fun b ↦ (hφ b).symm) (s j)) a).symm
  exact congrArg θB hcomm |>.trans (hθ _)

/-- Under `p`-power approximation modulo `μ ∈ ker θA`, `ker θA = (ξ)` gives `ker θB = (h ξ)`. -/
theorem ker_eq_span_singleton_of_approx (θB : B →+* R) (h : A →+* B) (θA : A →+* R)
    (hθ : ∀ a : A, θB (h a) = θA a) {p ξ μ : A} (hp : IsUnit (h p)) (hμ : θA μ = 0)
    (hker : ∀ a : A, θA a = 0 ↔ ξ ∣ a)
    (happrox : ∀ y : B, ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h p ^ n * h μ * z) :
    _root_.RingHom.ker θB = Ideal.span {h ξ} := by
  ext y
  rw [_root_.RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨fun hy ↦ h.dvd_of_forall_map_eq_zero (ι := Unit) (fun _ ↦ θA) (fun _ ↦ θB)
    (fun _ ↦ hθ) hp (fun _ ↦ hμ) (happrox y) (fun a ha ↦ (hker a).mp (ha ())) (fun _ ↦ hy), ?_⟩
  rintro ⟨c, rfl⟩
  rw [map_mul, hθ, (hker ξ).mpr dvd_rfl, zero_mul]

end RingHom
