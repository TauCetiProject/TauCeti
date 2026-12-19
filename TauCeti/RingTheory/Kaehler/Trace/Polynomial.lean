/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.RingTheory.Kaehler.Trace.Basic
public import TauCeti.RingTheory.Derivation.MapCoeffs

/-!
# Polynomial formulas for the differential trace derivation

The chain rule describes the trace derivation on evaluation of a polynomial.
-/

public section

open Algebra Polynomial TauCeti.Algebra

namespace Derivation

variable {k R B : Type*} [CommRing k] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra R B] [Algebra k B] [IsScalarTower k R B]
  [Module.Free R B] [Module.Finite R B]

/-- The polynomial chain rule for the differential trace derivation. -/
theorem traceDerivation_aeval (D : Derivation k R R) (p : R[X]) (a : B) :
    traceDerivation D (aeval a p) =
      aeval a (D.mapCoeffsToPolynomial p) • PrecompLinearMap.ofLinearMap (Algebra.trace R B) +
        aeval a p.derivative • traceDerivation D a := by
  let T := PrecompLinearMap.ofLinearMap (Algebra.trace R B)
  let f : R →ₗ[R] PrecompLinearMap R B R := LinearMap.toSpanSingleton R _ T
  have hf (r : R) : f (D r) = traceDerivation D (algebraMap R B r) := by
    rw [traceDerivation_algebraMap]
    ext c
    -- Expose the scalar action so it can be evaluated by precomposition.
    change (D r • T) c = _
    rw [PrecompLinearMap.smul_apply]
    simp only [T, PrecompLinearMap.ofLinearMap_apply, LinearMap.map_smul,
      LinearMap.smulRight_apply, smul_eq_mul, mul_comm]
  rw [D.apply_aeval_eq' (traceDerivation D) f hf]
  congr 1
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_smul, hp, hq]
  | monomial n r =>
    simp only [mapCoeffs_monomial, PolynomialModule.map_single, PolynomialModule.eval_single,
      mapCoeffsToPolynomial_monomial, aeval_monomial, f, LinearMap.toSpanSingleton_apply]
    rw [← algebraMap_smul B (D r) T, smul_smul]
    exact congrArg (· • T) (mul_comm _ _)

end Derivation

end
