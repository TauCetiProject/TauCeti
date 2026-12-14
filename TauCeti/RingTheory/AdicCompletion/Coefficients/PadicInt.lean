/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.AdicCompletion.Coefficients.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# The ℓ-adic integers as coefficients

The principal ideal `(ℓ)` in `ℤ_[ℓ]` gives an adic coefficient pair for every prime `p ≠ ℓ`.
At `p = ℓ` the unit condition rules out this pair.

## References

* P. Scholze, *Étale cohomology of diamonds*, §26, pp. 161–162.
-/

public section

namespace TauCeti

variable {p : ℕ}

/-- The ℓ-adic integers with ideal `(ℓ)` are coefficients exactly away from ℓ. -/
@[simp]
theorem isAdicCoefficientPair_padicInt_span_singleton_iff {ℓ : ℕ} [Fact ℓ.Prime] :
    IsAdicCoefficientPair p (Ideal.span {(ℓ : ℤ_[ℓ])}) ↔ ℓ.Coprime p := by
  have hℓ : ℓ.Prime := Fact.out
  constructor
  · exact fun h ↦ hℓ.coprime_iff_not_dvd.mpr (PadicInt.isUnit_natCast_iff.mp h.isUnit_natCast)
  · intro hcop
    refine ⟨inferInstance, ⟨[ℓ], ?_, Ideal.ofList_singleton _⟩,
      ⟨ℓ, hℓ.pos, hcop, Ideal.mem_span_singleton_self _⟩⟩
    rw [RingTheory.Sequence.isRegular_ring_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
      Ideal.ofList_singleton, Ne, Ideal.span_singleton_eq_top]
    exact ⟨IsSMulRegular.of_ne_zero PadicInt.prime_p.ne_zero, PadicInt.prime_p.not_isUnit⟩

end TauCeti
