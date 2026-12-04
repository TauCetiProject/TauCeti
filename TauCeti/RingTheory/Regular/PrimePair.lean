/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Weakly regular pairs from a prime

In a domain, `[f, g]` is a weakly regular sequence when `f ≠ 0` and `f ∣ g x` always forces
`f ∣ x` (`RingTheory.Sequence.isWeaklyRegular_pair_of_dvd_mul_left`): then `f` is a
non-zero-divisor and `g` is regular on `R ⧸ (f)`. This applies when `f` is prime and does not
divide `g` (`RingTheory.Sequence.isWeaklyRegular_pair_of_prime`).
-/

public section

open Pointwise

namespace RingTheory.Sequence

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In a domain, if `f ≠ 0` and `f ∣ g x` always forces `f ∣ x`, then `[f, g]` is weakly
regular. -/
theorem isWeaklyRegular_pair_of_dvd_mul_left {f g : R} (hf : f ≠ 0)
    (hfg : ∀ x, f ∣ g * x → f ∣ x) : IsWeaklyRegular R [f, g] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨IsSMulRegular.of_ne_zero hf, ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  -- Membership in `f • ⊤` is divisibility by `f`.
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨z, hz⟩ := hfg x ⟨y, hy.symm⟩
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, trivial, hz.symm⟩

/-- In a domain, if `f` is prime and does not divide `g`, then `[f, g]` is weakly regular. -/
theorem isWeaklyRegular_pair_of_prime {f g : R} (hf : Prime f) (hfg : ¬ f ∣ g) :
    IsWeaklyRegular R [f, g] :=
  isWeaklyRegular_pair_of_dvd_mul_left hf.ne_zero fun _ h ↦ (hf.dvd_or_dvd h).resolve_left hfg

end RingTheory.Sequence
