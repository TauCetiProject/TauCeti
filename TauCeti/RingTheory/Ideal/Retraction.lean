/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Maps

/-!
# Kernels of ring retractions

Let `I ≤ J` be ideals of a commutative ring `A` and let `φ` be a ring endomorphism of `A` with
`φ a - a` in `I` for all `a` in `J`. Then the differences `φ x - x` with `x` in `J ^ 2` lie in
`J * I` (`Ideal.apply_sub_mem_mul_of_mem_sq`).

For a split surjection from a commutative ring with kernel `I` and any ideal `J` containing
`I`, this gives `I ⊓ J ^ 2 = J * I` (`RingHom.ker_inf_sq_eq_of_leftInverse`).
-/

public section

/-- If an endomorphism `φ` of a commutative ring satisfies `φ a - a ∈ I` for all `a ∈ J`,
where `I ≤ J` are ideals, then `φ x - x ∈ J * I` for every `x ∈ J ^ 2`. Here `φ` need not
preserve `1`. -/
theorem Ideal.apply_sub_mem_mul_of_mem_sq {A F : Type*} [CommRing A] [FunLike F A A]
    [NonUnitalRingHomClass F A A] (φ : F) {I J : Ideal A} (hφ : ∀ a ∈ J, φ a - a ∈ I)
    (hIJ : I ≤ J) {x : A} (hx : x ∈ J ^ 2) : φ x - x ∈ J * I := by
  rw [pow_two] at hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    have hφa : φ a ∈ J := by
      simpa only [sub_add_cancel] using add_mem (hIJ (hφ a ha)) ha
    have he : φ (a * b) - a * b = φ a * (φ b - b) + b * (φ a - a) := by
      rw [map_mul]
      ring
    rw [he]
    exact add_mem (Ideal.mul_mem_mul hφa (hφ b hb)) (Ideal.mul_mem_mul hb (hφ a ha))
  | add a _ b _ ha hb =>
    rw [map_add, add_sub_add_comm]
    exact add_mem ha hb

/-- The kernel of a ring retraction meets the square of any ideal containing it in the
product of that ideal with the kernel. The domain is commutative. -/
theorem RingHom.ker_inf_sq_eq_of_leftInverse {A R : Type*} [CommRing A] [Semiring R]
    (g : A →+* R) (f : R →+* A) (h : Function.LeftInverse g f)
    {J : Ideal A} (hJ : RingHom.ker g ≤ J) :
    RingHom.ker g ⊓ J ^ 2 = J * RingHom.ker g := by
  refine le_antisymm ?_ (le_inf Ideal.mul_le_right ?_)
  · rintro x ⟨hx, hxJ⟩
    have hd (a : A) : (f.comp g) a - a ∈ RingHom.ker g := by
      rw [g.sub_mem_ker_iff_eq, RingHom.comp_apply, h _]
    simpa only [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero, zero_sub, neg_mem_iff]
      using Ideal.apply_sub_mem_mul_of_mem_sq (f.comp g) (fun a _ ↦ hd a) hJ hxJ
  · rw [pow_two]
    exact Ideal.mul_mono_right hJ
