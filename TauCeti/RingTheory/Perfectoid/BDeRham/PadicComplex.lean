/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Logarithm
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed

/-!
# The logarithmic uniformizer over the integers of `ℂ_p`

For a primitive system `ε` of `p`-power roots of unity, the period `log [ε]` generates the
maximal ideal of `B_dR⁺` (`TauCeti.PadicComplexInt.irreducible_bDeRhamLogarithm`).
-/

public section

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- For a primitive system of `p`-power roots of unity in `ℂ_p`, the logarithmic period is a
uniformizer of `B_dR⁺`. -/
theorem irreducible_bDeRhamLogarithm {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) :
    Irreducible (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) :=
  PreTilt.irreducible_bDeRhamLogarithm_of_maximalIdeal_eq_ker ε hε.untilt_eq_one
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p])
    (ker_fontaineTheta_eq_span_xi hε)

end TauCeti.PadicComplexInt
