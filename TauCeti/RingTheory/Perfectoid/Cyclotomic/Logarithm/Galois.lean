/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.ACris.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Equivariance
public import TauCeti.RingTheory.Perfectoid.Padic

/-!
# The crystalline cyclotomic period under Galois

The Galois action on the completed Fontaine envelope of the integers of `ℂ_p` carries
`log[ε]` to its multiple by the cyclotomic character. The character is taken on the
algebraic closure of `ℚ_p`. Each `p`-power root of unity in `ℂ_p` comes from that
algebraic closure, so the same character gives the action on the finite-level roots of
the system in the tilt.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§2.3.3–2.3.4.
-/

public noncomputable section

open _root_.WittVector

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

local notation "O" => 𝓞_ℂ_[p]
local notation "S" => PreTilt O p
local notation "W" => _root_.WittVector p S

open TauCeti.Perfectoid

/-- The induced Galois map of the completed Fontaine envelope sends the integral cyclotomic
period `t = log[ε]` to `χ(σ) t`. -/
theorem map_cyclotomicLogarithm_galoisEquiv [Algebra ℤ_[p] W] {ε : S}
    (hε : ε.IsPrimitiveRootSystem) (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    RingHom.mapPeriodPDEnvelopeCompletion
        (RingHom.mapPeriodPDEnvelope (p := p)
          (_root_.WittVector.map (PreTilt.map p (galoisEquiv σ).toRingHom))
          (ACris.dvd_map_generator p
            (_root_.PadicComplexInt.ker_fontaineTheta_eq_span_cyclotomicXi hε)
            (_root_.PadicComplexInt.ker_fontaineTheta_eq_span_cyclotomicXi hε)
            (galoisEquiv σ).toRingHom)) (cyclotomicLogarithm p ε) =
      algebraMap ℤ_[p] (periodPDEnvelopeCompletion p W (xi p ε))
        (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val * cyclotomicLogarithm p ε := by
  apply map_cyclotomicLogarithm_eq_mul p hε.untilt_eq_one
    (_root_.PadicComplexInt.ker_fontaineTheta_eq_span_cyclotomicXi hε)
  intro k
  exact galoisEquiv_apply_eq_pow_of_pow_eq_one σ
    (hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm k).pow_eq_one

end TauCeti.PadicComplexInt
