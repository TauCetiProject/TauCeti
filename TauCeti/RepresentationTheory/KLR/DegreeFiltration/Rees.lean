/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.CoefficientGrading
public import TauCeti.RepresentationTheory.KLR.Parameters.Rees

/-!
# Rescaling the KLR deformation away from zero

After inverting the deformation variable, the homogenized parameters are obtained from the
original ones by the Laurent unit scales used by the KLR degree coaction.
This applies Rouquier's rescaling of the quiver Hecke relations.
-/

public section

noncomputable section

open LaurentPolynomial
open scoped LaurentPolynomial

namespace TauCeti.KLR.Parameters

variable {I k : Type*} [CommRing k] {A : SymmetrizableDatum I} {P : Parameters A k}

/-- After inverting the deformation variable, the Rees parameters are the rescaling by
the dot and crossing degrees of the original parameters over the Laurent ring. -/
theorem IsFiltered.rescale_map_eq_rees_map (hP : P.IsFiltered) :
    (P.map (algebraMap k k[T;T⁻¹])).rescale (degreeDotScale A k) (degreeCrossingScale A k) =
      P.rees.map (algebraMap (Polynomial k) k[T;T⁻¹]) := by
  refine Parameters.ext (funext fun i => funext fun j => funext fun h => Units.ext ?_)
    (funext fun i => funext fun j => funext fun h => funext fun p => funext fun q => ?_)
  · simp only [rescale_t, map_t, rees_t, Units.val_mul, Units.val_pow_eq_pow_val,
      val_inv_degreeDotScale, val_degreeCrossingScale, Units.coe_map, RingHom.coe_toMonoidHom,
      ← C_eq_algebraMap, algebraMap_eq_toLaurent, Polynomial.toLaurent_C, T_pow,
      mul_right_comm _ (C _), ← T_add]
    rw [symmetrizer_mul_edgeDegree A j i]
    convert one_mul (C (P.t i j h : k)) using 2
    rw [← T_zero]
    congr 1
    push_cast
    ring
  · simp only [rescale_s, map_s, rees_s, val_inv_degreeDotScale, val_degreeCrossingScale,
      ← C_eq_algebraMap, algebraMap_eq_toLaurent, Polynomial.toLaurent_C_mul_X_pow,
      T_pow, mul_right_comm _ (C _), ← T_add]
    by_cases hs : P.s i j h p q = 0
    · simp [hs]
    rw [symmetrizer_mul_edgeDegree A j i, mul_comm]
    congr 2
    have hb := (P.isFiltered_iff.mp hP) i j h p q hs
    rw [Int.natCast_sub (by nlinarith)]
    push_cast
    ring

end TauCeti.KLR.Parameters
