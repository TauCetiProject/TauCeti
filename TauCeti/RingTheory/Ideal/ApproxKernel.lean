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

* `RingHom.dvd_of_forall_iterate_map_eq_zero`: transfers divisibility by `h ν` from iterated
  endomorphism kernels on `A` to `B`.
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
theorem ker_eq_span_singleton_of_approx (θB : B →+* R) (h : A →+* B) (θA : A →+* R)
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

end RingHom
