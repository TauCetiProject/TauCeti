/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Weakly regular pairs from a prime

In a domain, a prime `f` followed by an element `g` that `f` does not divide is a weakly regular
sequence: `f` is a non-zero-divisor, and `g` is regular on `R ⧸ (f)` since `f ∣ g x` forces
`f ∣ x`.
-/

public section

open Pointwise

namespace RingTheory.Sequence

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In a domain, if `f` is prime and does not divide `g`, then `[f, g]` is weakly regular. -/
theorem isWeaklyRegular_pair_of_prime {f g : R} (hf : Prime f) (hfg : ¬ f ∣ g) :
    IsWeaklyRegular R [f, g] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨IsSMulRegular.of_ne_zero hf.ne_zero, ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  -- Membership in `f • ⊤` is divisibility by `f`; primality cancels `g`.
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨z, hz⟩ := (hf.dvd_or_dvd ⟨y, hy.symm⟩).resolve_left hfg
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, trivial, hz.symm⟩

end RingTheory.Sequence
