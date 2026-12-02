/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Length
import TauCeti.RingTheory.Length

/-!
# Lengths of kernels and power torsion

The kernel of a composite sits in a short exact sequence with the kernel of the first map
and the intersection of its image with the kernel of the second. Iterating the resulting
length bound controls power torsion by the first torsion layer, even when the ambient module
has infinite length.

The scalar-power estimate is used in the length argument for the minus part of the wild
kernel in Levent Alpöge's Riemann hypothesis formalization (`UpperTheory.V.Odd.StickBound`,
`Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZeroMemUnrHom.lean`).
-/

public section

namespace LinearMap

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The extra length in the kernel of `g ∘ f`, beyond that of `ker f`, is the length
of the part of `ker g` in the image of `f`. -/
theorem length_ker_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Module.length R (ker (g ∘ₗ f)) =
      Module.length R (ker f) + Module.length R ↥(ker g ⊓ range f) := by
  have h := (f.submoduleComap (ker g)).length_eq_length_ker_add_length_range
  rw [ker_submoduleComap, range_submoduleComap, ← ker_comp,
    (Submodule.submoduleOfEquivOfLe (ker_le_ker_comp f g)).length_eq,
    (Submodule.submoduleOfEquivInf (range f) (ker g)).length_eq] at h
  exact h

/-- The kernel of a composite has length at most the sum of the two kernel lengths. -/
theorem length_ker_comp_le (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Module.length R (ker (g ∘ₗ f)) ≤ Module.length R (ker f) + Module.length R (ker g) := by
  rw [f.length_ker_comp g]
  have h : ker g ⊓ range f ≤ ker g := inf_le_left
  exact add_le_add le_rfl (Module.length_le_of_injective (Submodule.inclusion h)
    (Submodule.inclusion_injective h))

end LinearMap

namespace Module.End

/-- The kernel of the `n`th iterate has length at most `n` times the length of the kernel
of the original endomorphism. The ambient module need not have finite length. -/
theorem length_ker_pow_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : End R M) (n : ℕ) :
    Module.length R (LinearMap.ker (f ^ n)) ≤ n * Module.length R (LinearMap.ker f) := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_id, LinearMap.ker_id, Module.length_eq_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ', mul_eq_comp, Nat.cast_succ, add_mul, one_mul]
    exact ((f ^ n).length_ker_comp_le f).trans (add_le_add ih le_rfl)

end Module.End

namespace TauCeti

/-- The elements killed by `a ^ n` have length at most `n` times the length of the elements
killed by `a`, with lengths measured in `ℕ∞`. -/
theorem length_torsionBy_pow_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (n : ℕ) :
    Module.length R (Submodule.torsionBy R M (a ^ n)) ≤
      n * Module.length R (Submodule.torsionBy R M a) := by
  have hker (r : R) : LinearMap.ker (algebraMap R (Module.End R M) r) =
      Submodule.torsionBy R M r := by
    ext x
    simp [LinearMap.mem_ker, Submodule.mem_torsionBy_iff]
  rw [← hker, ← hker, map_pow]
  exact Module.End.length_ker_pow_le _ n

end TauCeti

namespace Submodule

/-- A submodule of the `a ^ n`-torsion can be bounded using the `a`-torsion of the ambient
module; the ambient module itself need not be torsion. -/
theorem length_le_mul_length_torsionBy_of_le {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] (P : Submodule R M) {a : R} {n : ℕ}
    (hP : P ≤ torsionBy R M (a ^ n)) :
    Module.length R P ≤ n * Module.length R (torsionBy R M a) :=
  (Module.length_le_of_injective (inclusion hP) (inclusion_injective hP)).trans
    (TauCeti.length_torsionBy_pow_le a n)

end Submodule
