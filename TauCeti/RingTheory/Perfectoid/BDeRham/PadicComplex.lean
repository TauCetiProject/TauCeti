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

`B_dR` of `ℂ_p` is a field, and it is the fraction field of `B_dR⁺`
(`TauCeti.PadicComplexInt.instFieldBDeRham`, `TauCeti.PadicComplexInt.instIsFractionRingBDeRham`).
For a primitive system `ε` of `p`-power roots of unity, the period `log [ε]` generates the
maximal ideal of `B_dR⁺` (`TauCeti.PadicComplexInt.irreducible_bDeRhamLogarithm`), which is the
kernel of `θ` (`TauCeti.PadicComplexInt.ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm`),
and becomes a unit in `B_dR` (`TauCeti.PadicComplexInt.isUnit_algebraMap_bDeRhamLogarithm`).
-/

public section

open Ideal

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- `B_dR` of `ℂ_p` is a field. -/
noncomputable instance instFieldBDeRham : Field (BDeRham 𝓞_ℂ_[p] p) :=
  (bDeRham_isField p ℂ_[p] 𝓞_ℂ_[p]).toField

/-- `B_dR` of `ℂ_p` is the fraction field of `B_dR⁺`. -/
instance instIsFractionRingBDeRham :
    IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) :=
  bDeRham_isFractionRing p ℂ_[p] 𝓞_ℂ_[p]

/-- For a primitive system of `p`-power roots of unity in `ℂ_p`, the logarithmic period is a
uniformizer of `B_dR⁺`. -/
theorem irreducible_bDeRhamLogarithm {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) :
    Irreducible (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) :=
  PreTilt.irreducible_bDeRhamLogarithm_of_maximalIdeal_eq_ker ε hε.untilt_eq_one
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p])
    (ker_fontaineTheta_eq_span_xi hε)

/-- For a primitive compatible system `ε` of `p`-power roots of unity, the de Rham logarithm
`t = log [ε]` generates the kernel of `θ` on the de Rham plus ring of `ℂ_p`. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.IsPrimitiveRootSystem) :
    RingHom.ker (fontaineThetaBDeRhamPlus 𝓞_ℂ_[p] p) =
      span {PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one} := by
  rw [ker_fontaineThetaBDeRhamPlus_eq_span 𝓞_ℂ_[p] p (ker_fontaineTheta_eq_span_xi hε)]
  exact span_singleton_eq_span_singleton.mpr
    (PreTilt.associated_bDeRhamLogarithm_xi_of_maximalIdeal_eq_ker ε hε.untilt_eq_one
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p])
      hε.untilt_frobeniusEquiv_symm_ne_one).symm

/-- The de Rham logarithm of a primitive compatible system of `p`-power roots of unity becomes a
unit in `B_dR` of `ℂ_p`. -/
theorem isUnit_algebraMap_bDeRhamLogarithm {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.IsPrimitiveRootSystem) :
    IsUnit (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
      (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one)) :=
  Perfectoid.IsIntegralPerfectoid.isUnit_algebraMap_of_ker_fontaineThetaBDeRhamPlus_eq_span
    (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε)

end TauCeti.PadicComplexInt
