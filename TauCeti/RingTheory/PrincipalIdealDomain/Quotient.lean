/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Quotients of principal ideal rings by powers of an irreducible element

For an irreducible element `ϖ` of a commutative principal ideal ring `S`, the ideal `(ϖ)` is
maximal, so `S / ϖ ^ i` is a local ring for `i ≠ 0`, whose nonunits are the multiples of `ϖ`.

## Main results

* `Irreducible.isUnit_of_pow_smul_ne_zero`: an element of `S / ϖ ^ (m + 1)` that `ϖ ^ m` does not
  kill is a unit.

## Provenance

`Irreducible.isUnit_of_pow_smul_ne_zero` is adapted from `New.Selmer.isUnit_of_pow_smul_ne_zero`
in `src/New/Congruences/Selmer/Descent.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0; descends from lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
generalized from discrete valuation rings to principal ideal rings.
-/

public section

/-- Let `ϖ` be an irreducible element of a principal ideal ring `S` and `i = m + 1`. An element of
`S / ϖ ^ i` that `ϖ ^ m` does not kill is a unit. -/
theorem Irreducible.isUnit_of_pow_smul_ne_zero {S : Type*} [CommRing S] [IsPrincipalIdealRing S]
    {ϖ : S} (hϖ : Irreducible ϖ) {i m : ℕ} (hi : i = m + 1) {y : S ⧸ Ideal.span {ϖ ^ i}}
    (hy : ϖ ^ m • y ≠ 0) : IsUnit y := by
  subst hi
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  have : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  have h_notMem : s ∉ Ideal.span {ϖ} := fun h_mem ↦ by
    have h_dvd : ϖ ^ (m + 1) ∣ ϖ ^ m * s := by
      simpa [pow_succ] using mul_dvd_mul_left (ϖ ^ m) (Ideal.mem_span_singleton.1 h_mem)
    exact hy ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 h_dvd)
  have h_unit := Ideal.Quotient.isUnit_mk_pow_of_notMem (n := m + 1) _ h_notMem
  rwa [Ideal.span_singleton_pow] at h_unit
