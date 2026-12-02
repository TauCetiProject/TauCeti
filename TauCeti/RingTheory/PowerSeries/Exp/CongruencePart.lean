/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.CongruencePart
public import TauCeti.RingTheory.PowerSeries.Exp.Subst
public import TauCeti.RingTheory.PowerSeries.GaussNorm.CoeffBound
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Integral exponential factors from cyclic averaging

A series `G` without constant term can be split into one congruence part and its complement.
If the exponentials of the differences between `G` and its character-weighted rotations are
integral in a parameter `T`, the exponential of the complement is integral in `T` too, provided
the order of the rotation group is a unit. After a dilation that makes `T` integral in the
original variable, this isolates the one congruence part as the only remaining exponential factor.

This is the cyclic averaging step of `New.CMLattice.expSubst_negLogThetaPart_sub_mem` and
`New.CMLattice.exists_rescale_theta_eq_mul_expSubst` in
[lsernau/grh-lean, `New/Derivatives/FormalGroup/Exponent.lean` at `72fead1`][exponent].

[exponent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/FormalGroup/Exponent.lean
-/

public section

open Finset

namespace PowerSeries

variable {K : Type*} [Field K] [Algebra ℚ K] {m r : ℕ} {ζ : K}

/-- The `m`-th power of the exponential of the complement of the `r`-th congruence part is the
product of the exponentials of the corresponding differences at the powers of a primitive
`m`-th root of unity. -/
theorem subst_exp_sub_congruencePart_pow (hζ : IsPrimitiveRoot ζ m) {G : K⟦X⟧}
    (hG : constantCoeff G = 0) :
    ((exp K).subst (G - congruencePart m r G)) ^ m =
      ∏ j ∈ range m, (exp K).subst (G - ((ζ ^ j)⁻¹) ^ r • rescale (ζ ^ j) G) := by
  have hsum : m • (G - congruencePart m r G) =
      ∑ j ∈ range m, (G - ((ζ ^ j)⁻¹) ^ r • rescale (ζ ^ j) G) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_sub,
      ← Nat.cast_smul_eq_nsmul K m (congruencePart m r G),
      natCast_smul_congruencePart_eq_sum hζ]
  rw [← TauCeti.subst_exp_nsmul (.of_constantCoeff_zero' (by simp [hG])), hsum]
  exact TauCeti.subst_exp_sum fun j _ ↦ .of_constantCoeff_zero' (by simp [hG])

section Integral

variable {L : Type*} [NormedField L] [IsUltrametricDist L] [Algebra ℚ L] {ω : L}

/-- If all character-weighted rotation differences exponentiate to integral series in `T`, then
so does the complement of the corresponding congruence part, for a rotation group of unit
order. The parameter need only have zero constant term. -/
theorem exists_subst_eq_of_subst_exp_sub_congruencePart (hω : IsPrimitiveRoot ω m)
    (hm : ‖(m : L)‖ = 1) {G T : L⟦X⟧} (hG : constantCoeff G = 0) (hT : constantCoeff T = 0)
    (hrot : ∀ j < m, ∃ U : L⟦X⟧, (∀ n, ‖coeff n U‖ ≤ 1) ∧
      (exp L).subst (G - ((ω ^ j)⁻¹) ^ r • rescale (ω ^ j) G) = U.subst T) :
    ∃ U : L⟦X⟧, (∀ n, ‖coeff n U‖ ≤ 1) ∧ constantCoeff U = 1 ∧
      (exp L).subst (G - congruencePart m r G) = U.subst T := by
  classical
  choose U hU hrot using hrot
  let V (j : ℕ) := if hj : j < m then U j hj else 1
  have hV (j : ℕ) (hj : j ∈ range m) (n : ℕ) : ‖coeff n (V j)‖ ≤ 1 := by
    simpa only [V, dite_eq_left (mem_range.mp hj)] using hU j (mem_range.mp hj) n
  have hpow : ((exp L).subst (G - congruencePart m r G)) ^ m =
      (∏ j ∈ range m, V j).subst T := by
    rw [subst_exp_sub_congruencePart_pow hω hG,
      ← coe_substAlgHom (.of_constantCoeff_zero' hT), map_prod]
    exact prod_congr rfl fun j hj ↦ by
      simpa only [coe_substAlgHom, V, dite_eq_left (mem_range.mp hj)] using hrot j (mem_range.mp hj)
  have hprod (n : ℕ) : ‖coeff n (∏ j ∈ range m, V j)‖ ≤ 1 := by
    simpa only [← norm_coeff_single_mul_prod_one (∏ j ∈ range m, V j) n,
      Finsupp.prod, one_pow, prod_const_one, mul_one] using
      MvPowerSeries.norm_coeff_prod_le_prod_pow (s := fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (range m) (f := V) (fun j hj t ↦ by
          rw [Finsupp.unique_single t]
          simpa [Finsupp.prod] using hV j hj (t ())) (Finsupp.single () n)
  have h₀ : constantCoeff ((exp L).subst (G - congruencePart m r G)) = 1 :=
    constantCoeff_subst_exp (by simp [hG])
  obtain ⟨W, hW, he⟩ := exists_eq_subst_of_pow_eq_subst hT h₀ hm hprod hpow
  refine ⟨W, hW, ?_, he⟩
  simpa only [h₀, constantCoeff_subst_of_constantCoeff_zero' hT,
    Algebra.algebraMap_self_apply] using (congrArg constantCoeff he).symm

/-- After scaling by `a` so that `T(a X)` has integral coefficients, the exponential of `G`
factors as an integral series times the exponential of the scaled congruence part. This uses
integrality of the rotation differences in `T` before the scaling. The integral factor has
constant term one. For a normalized theta series, take `G` to be its formal logarithm. -/
theorem exists_rescale_subst_exp_eq_mul_of_rotations (hω : IsPrimitiveRoot ω m)
    (hm : ‖(m : L)‖ = 1) {G T : L⟦X⟧} (hG : constantCoeff G = 0) (hT : constantCoeff T = 0)
    {a : L} (ha : ∀ n, ‖coeff n (rescale a T)‖ ≤ 1)
    (hrot : ∀ j < m, ∃ U : L⟦X⟧, (∀ n, ‖coeff n U‖ ≤ 1) ∧
      (exp L).subst (G - ((ω ^ j)⁻¹) ^ r • rescale (ω ^ j) G) = U.subst T) :
    ∃ W : L⟦X⟧, (∀ n, ‖coeff n W‖ ≤ 1) ∧ constantCoeff W = 1 ∧
      rescale a ((exp L).subst G) = W * (exp L).subst (rescale a (congruencePart m r G)) := by
  obtain ⟨U, hU, hU₀, hfactor⟩ := exists_subst_eq_of_subst_exp_sub_congruencePart hω hm hG hT hrot
  have hpart : constantCoeff (congruencePart m r G) = 0 := by simp [hG]
  have hX : HasSubst (a • (X : L⟦X⟧)) := .smul_X' a
  have hT' : constantCoeff (rescale a T) = 0 := by simpa using hT
  refine ⟨U.subst (rescale a T), fun _ ↦ norm_coeff_subst_le_of_le hT'
    (fun k _ ↦ ha k) (fun j ↦ by simpa using hU j), ?_, ?_⟩
  · rwa [constantCoeff_subst_of_constantCoeff_zero' hT']
  · have he : (exp L).subst G = (U.subst T) * (exp L).subst (congruencePart m r G) := by
      rw [← hfactor, ← subst_exp_add (.of_constantCoeff_zero' (by simp [hG]))
        (.of_constantCoeff_zero' hpart), sub_add_cancel]
    rw [he, map_mul, rescale_eq_subst a (U.subst T), rescale_eq_subst a T,
      rescale_eq_subst a ((exp L).subst (congruencePart m r G)),
      rescale_eq_subst a (congruencePart m r G),
      subst_comp_subst_apply (.of_constantCoeff_zero' hT) hX,
      subst_comp_subst_apply (.of_constantCoeff_zero' hpart) hX]

end Integral

end PowerSeries
