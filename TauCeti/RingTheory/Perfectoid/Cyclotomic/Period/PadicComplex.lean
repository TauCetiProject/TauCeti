/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.RingPair
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem

/-!
# `(𝓞_ℂ_[p], ℂ_[p])` as a period ring pair

For every prime `p`, the ring of integers `𝓞_ℂ_[p]` of `ℂ_[p]` is `p`-adically complete and
absolutely integrally closed, so its tilt `PreTilt 𝓞_ℂ_[p] p` contains a primitive root system `ε`.
With the `W(PreTilt 𝓞_ℂ_[p] p)`-algebra structure given by Fontaine's map `θ`, the pair
`(𝓞_ℂ_[p], ℂ_[p])` satisfies `TauCeti.Perfectoid.IsPeriodRingPair`.

## Main results

* `TauCeti.Perfectoid.IsPeriodRingPair.isAdicComplete_span_p_padicComplexInt`: `𝓞_ℂ_[p]` is
  `p`-adically complete and separated.
* `TauCeti.Perfectoid.IsPeriodRingPair.exists_padicComplex`: the concrete `(𝓞_ℂ_[p], ℂ_[p])`
  period ring pair witness for every prime `p`.

## Provenance

Adapted from `New.Variety.isPeriodRingPair_OC` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.Perfectoid.IsPeriodRingPair

/-- `𝓞_ℂ_[p]` is `p`-adically complete and separated. -/
instance isAdicComplete_span_p_padicComplexInt (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] :=
  (PadicComplexInt.integers_normedFieldValuation p).isAdicComplete_span_singleton
    (PadicComplex.norm_p_lt_one p)

/-- The concrete `(𝓞_ℂ_[p], ℂ_[p])` period ring pair witness: for every prime `p`, when
`𝓞_ℂ_[p]` is equipped with Fontaine's map `WittVector.fontaineTheta 𝓞_ℂ_[p] p`, there exists
`ε : PreTilt 𝓞_ℂ_[p] p` such that `(𝓞_ℂ_[p], ℂ_[p])` satisfies `IsPeriodRingPair`. -/
theorem exists_padicComplex (p : ℕ) [Fact p.Prime]
    [Algebra (WittVector p (PreTilt 𝓞_ℂ_[p] p)) 𝓞_ℂ_[p]]
    (hθ : algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) 𝓞_ℂ_[p] =
      WittVector.fontaineTheta 𝓞_ℂ_[p] p) :
    ∃ ε : PreTilt 𝓞_ℂ_[p] p, IsPeriodRingPair ε 𝓞_ℂ_[p] ℂ_[p] := by
  have : IsIntegrallyClosed 𝓞_ℂ_[p] :=
    (PadicComplexInt.integers_normedFieldValuation p).isIntegrallyClosed
  have : TauCeti.IsAbsolutelyIntegrallyClosed 𝓞_ℂ_[p] :=
    .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[p]) (p := p)
  exact ⟨ε, of_fontaineTheta hθ ε hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm
    ℂ_[p] Subtype.val_injective⟩

end TauCeti.Perfectoid.IsPeriodRingPair
