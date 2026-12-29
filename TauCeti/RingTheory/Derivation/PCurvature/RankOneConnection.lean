/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Derivation.PCurvature.RankOne

/-!
# The `p`-curvature formula for rank-one connections

For `ω : Ω[A⁄R]` on a commutative `R`-algebra `A` of prime characteristic `p`, the rank-one
connection `∇_ω(a) = da + a ⊗ ω` has `p`-curvature
`ψ_{p, ∇_ω}(D) = mulLeft (ω(D)^p + D^[p - 1](ω(D)) - ω(D^[p]))` ([Kat72, Proposition 7.1.2]).

## Main results

* `TauCeti.ModuleConnection.pCurvature_rankOneConnection`, `pCurvature_rankOneConnection_apply`:
  closed formula for `ψ_{p, ∇_ω}(D)`.
* `TauCeti.ModuleConnection.pCurvature_rankOneConnection_eq_zero_iff`: vanishing criterion.
* `TauCeti.ModuleConnection.pCurvature_rankOneConnection_add`: additivity in `ω`.
* `TauCeti.ModuleConnection.pCurvature_rankOneConnection_logDeriv`: vanishing on `du / u`.
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The `p`-curvature of `∇_ω(a) = da + a ⊗ ω` along `D` is multiplication by
`ω(D)^p + D^[p - 1](ω(D)) - ω(D^[p])`. -/
theorem pCurvature_rankOneConnection (ω : Ω[A⁄R]) (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection ω).pCurvature p D =
      LinearMap.mulLeft A (D.liftKaehlerDifferential ω ^ p +
        D^[p - 1] (D.liftKaehlerDifferential ω) -
        (D.pPow p).liftKaehlerDifferential ω) := by
  apply LinearMap.restrictScalars_injective R
  rw [pCurvature_restrictScalars, evalDerivation_rankOneConnection,
    evalDerivation_rankOneConnection, D.rankOne_pCurvature_eq p]
  ext a
  simp

/-- Evaluation of the `p`-curvature of `rankOneConnection ω` on `a : A`. -/
theorem pCurvature_rankOneConnection_apply (ω : Ω[A⁄R]) (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (a : A) :
    ((KaehlerDifferential.D R A).rankOneConnection ω).pCurvature p D a =
      (D.liftKaehlerDifferential ω ^ p + D^[p - 1] (D.liftKaehlerDifferential ω) -
        (D.pPow p).liftKaehlerDifferential ω) * a := by
  rw [pCurvature_rankOneConnection, LinearMap.mulLeft_apply]

/-- `ψ_{p, ∇_ω}(D) = 0` iff `ω(D)^p + D^[p - 1](ω(D)) = ω(D^[p])`. -/
theorem pCurvature_rankOneConnection_eq_zero_iff (ω : Ω[A⁄R]) (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection ω).pCurvature p D = 0 ↔
      D.liftKaehlerDifferential ω ^ p + D^[p - 1] (D.liftKaehlerDifferential ω) =
        (D.pPow p).liftKaehlerDifferential ω := by
  rw [pCurvature_rankOneConnection]
  refine ⟨fun h ↦ sub_eq_zero.mp ?_, fun h ↦ by
    rw [sub_eq_zero.mpr h, LinearMap.mulLeft_zero_eq_zero]⟩
  simpa using LinearMap.congr_fun h 1

/-- The `p`-curvature of a rank-one connection is additive in `ω`. -/
theorem pCurvature_rankOneConnection_add (ω₁ ω₂ : Ω[A⁄R]) (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection (ω₁ + ω₂)).pCurvature p D =
      ((KaehlerDifferential.D R A).rankOneConnection ω₁).pCurvature p D +
        ((KaehlerDifferential.D R A).rankOneConnection ω₂).pCurvature p D := by
  simp only [pCurvature_rankOneConnection, map_add, add_pow_char, iterate_map_add]
  refine LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.mulLeft_apply]
  ring

/-- The rank-one connection with logarithmic one-form `du / u` has vanishing `p`-curvature. -/
theorem pCurvature_rankOneConnection_logDeriv (p : ℕ) [ExpChar A p] (u : Aˣ)
    (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection
      ((KaehlerDifferential.D R A).logDeriv (.ofMul u))).pCurvature p D = 0 := by
  have h : (KaehlerDifferential.D R A).logDeriv (.ofMul u) =
      -(KaehlerDifferential.D R A).logDeriv (.ofMul u⁻¹) := by
    rw [ofMul_inv, map_neg, neg_neg]
  rw [h]
  exact pCurvature_rankOneConnection_neg_logDeriv p u⁻¹ D

end TauCeti.ModuleConnection
