/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Equivariance
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.Perfectoid.Padic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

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

open Ideal _root_.WittVector
open scoped UniformSpace

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- On each `p^k`-th root of unity in the integers of `ℂ_p`, the extended Galois action is
exponentiation by the reduction of the cyclotomic character of the algebraic closure. -/
theorem galoisEquiv_apply_rootOfUnity (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    {k : ℕ} {z : 𝓞_ℂ_[p]} (hz : z ^ (p ^ k) = 1) :
    galoisEquiv σ z =
      z ^ ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val.toZModPow k).val := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ k)
  let j : PadicAlgCl p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  have hζ' : IsPrimitiveRoot (j ζ) (p ^ k) :=
    hζ.map_of_injective (f := j) (fun _ _ h ↦ UniformSpace.Completion.coe_inj.mp h)
  have hz' : (z : ℂ_[p]) ^ (p ^ k) = 1 := by
    simpa only [map_pow, map_one, ValuationSubring.subtype_apply] using
      congrArg (𝓞_ℂ_[p]).subtype hz
  obtain ⟨a, _, ha⟩ := hζ'.eq_pow_of_pow_eq_one hz'
  have hzj : (z : ℂ_[p]) = j (ζ ^ a) := by rw [map_pow, ha]
  have hza : (ζ ^ a) ^ (p ^ k) = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  apply Subtype.ext
  -- State the coercion as the valuation-subring homomorphism so that `map_pow` applies.
  change (galoisEquiv σ z : ℂ_[p]) = ((𝓞_ℂ_[p]).subtype) (z ^ _)
  rw [galoisEquiv_apply_coe, map_pow, ValuationSubring.subtype_apply, hzj]
  -- The ring homomorphism `j` is the completion inclusion used by the action formula.
  change σ • ((ζ ^ a : PadicAlgCl p) : ℂ_[p]) = j (ζ ^ a) ^ _
  rw [UniformSpace.Completion.algEquiv_smul_coe, ← map_pow]
  exact congrArg j (cyclotomicCharacter.spec p σ.toRingEquiv (ζ ^ a) hza)

local notation "O" => 𝓞_ℂ_[p]
local notation "S" => PreTilt O p
local notation "W" => _root_.WittVector p S

open TauCeti.Perfectoid

private theorem ker_fontaineTheta_eq_span_cyclotomicXi {ε : S} (hε : ε.IsPrimitiveRootSystem) :
    RingHom.ker (fontaineTheta O p) = span {xi p ε} := by
  have hplus : Huber.IsRingOfIntegralElements (O).toSubring := by
    have heq : (O).toSubring = Huber.powerBoundedSubring ℂ_[p] := by
      ext z
      exact _root_.PadicComplexInt.mem_iff_norm_le_one.trans
        (Huber.isPowerBounded_iff_norm_le_one.symm.trans Huber.mem_powerBoundedSubring.symm)
    rw [heq]
    exact Huber.isRingOfIntegralElements_powerBoundedSubring ℂ_[p]
  have : Fact ¬IsUnit (p : (O).toSubring) := inferInstanceAs (Fact ¬IsUnit (p : O))
  have : IsAdicComplete (span {(p : (O).toSubring)}) (O).toSubring :=
    inferInstanceAs (IsAdicComplete (span {(p : O)}) O)
  exact ker_fontaineTheta_eq_span_xi_of_isRingOfIntegralElements hplus ε
    hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm

/-- The induced Galois map of the completed Fontaine envelope sends the integral cyclotomic
period `t = log[ε]` to `χ(σ) t`. -/
theorem map_cyclotomicLogarithm_galoisEquiv [Algebra ℤ_[p] W] {ε : S}
    (hε : ε.IsPrimitiveRootSystem) (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    RingHom.mapPeriodPDEnvelopeCompletion
        (RingHom.mapPeriodPDEnvelope (p := p)
          (_root_.WittVector.map (PreTilt.map p (galoisEquiv σ).toRingHom))
          (by
            have hker := ker_fontaineTheta_eq_span_cyclotomicXi hε
            rw [← mem_span_singleton, ← hker, RingHom.mem_ker, _root_.WittVector.theta_natural,
              PreTilt.fontaineTheta_xi_eq_zero _ hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm,
              map_zero])) (cyclotomicLogarithm p ε) =
      algebraMap ℤ_[p] (periodPDEnvelopeCompletion p W (xi p ε))
        (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val * cyclotomicLogarithm p ε := by
  apply map_cyclotomicLogarithm_eq_mul p hε.untilt_eq_one
    (ker_fontaineTheta_eq_span_cyclotomicXi hε)
  intro k
  exact galoisEquiv_apply_rootOfUnity σ
    (hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm k).pow_eq_one

end TauCeti.PadicComplexInt
