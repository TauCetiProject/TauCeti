/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Ideals of a domain are indecomposable modules

Over a commutative semiring `R` without zero divisors, two nonzero submodules of an ideal `I`
always meet: for nonzero `m` and `n` in `I`, the product `n * m = m * n` lies in both submodules
and is nonzero. Hence a nonzero ideal is an indecomposable `R`-module.

Without local endomorphism rings this gives indecomposable modules that are not determined by
their direct sums: over a Dedekind domain whose class group has an element of order two, an
invertible non-principal ideal `I` with `I ⊕ I ≅ R ⊕ R` is indecomposable, as is `R`
(`TauCeti.isIndecomposableModule_self_of_isDomain`). Such an ideal is not free, since an ideal
isomorphic to `R` is principal (`Ideal.isPrincipal_of_linearEquiv`).

## Main results

* `Ideal.isIndecomposableModule_of_ne_bot`: a nonzero ideal of a commutative semiring without
  zero divisors is an indecomposable module.
-/

public section

namespace Ideal

/-- **A nonzero ideal of a commutative semiring without zero divisors is an indecomposable
module**: two nonzero submodules of the
ideal both contain the product of a nonzero element of each, which is nonzero. -/
theorem isIndecomposableModule_of_ne_bot {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {I : Ideal R} (hI : I ≠ ⊥) : TauCeti.IsIndecomposableModule R I := by
  have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.2 hI
  refine TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl.2
    ⟨this, fun N P h ↦ ?_⟩
  by_contra! hne
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.1
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.2
  have heq : (n : R) • m = (m : R) • n := Subtype.ext (by simp [mul_comm])
  have hmem : (n : R) • m ∈ N ⊓ P := ⟨N.smul_mem _ hm, heq ▸ P.smul_mem _ hn⟩
  rw [h.inf_eq_bot, Submodule.mem_bot] at hmem
  rcases mul_eq_zero.1 (congrArg Subtype.val hmem) with h0 | h0
  · exact hn0 (Subtype.ext h0)
  · exact hm0 (Subtype.ext h0)

end Ideal
