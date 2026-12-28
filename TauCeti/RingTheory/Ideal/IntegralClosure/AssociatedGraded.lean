/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.Ideal.Order.AsymptoticSamuel

/-!
# Integral closures of powers when the associated graded ring is reduced

Let `I` be an ideal of a commutative ring `R` whose associated graded ring
`gr_I R = ⨁ₙ Iⁿ ⧸ Iⁿ⁺¹` is reduced. If `x` has exact `I`-adic order `r`, its initial form in
`Iʳ ⧸ Iʳ⁺¹` is not nilpotent, so `xᵏ` has exact order `k r`. The `I`-adic order is therefore
homogeneous, it agrees with the asymptotic Samuel function, and every power of `I` is integrally
closed.

The hypothesis holds for the maximal ideal of a regular local ring
(`TauCeti.IsRegularLocalRing.isDomain_associatedGraded`) and for the ideal of the variables in a
polynomial ring over a reduced ring (`MvPolynomial.isReduced_associatedGraded_idealOfVars`).
Without it the powers need not be integrally closed: for `I = (x², y²)` in `k[x, y]` the element
`x y` is integral over `I` but not in `I`.

## Main results

* `Ideal.adicOrder_pow`: `ord_I(xᵏ) = k · ord_I(x)` for `k ≠ 0`.
* `Ideal.asymptoticSamuelFunction_eq_adicOrder`: the asymptotic Samuel function of `I` is `ord_I`.
* `Ideal.integralClosure_pow_eq_self`: every power of `I` is integrally closed.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Corollary 6.9.1 and
  Definition 6.9.3 (the asymptotic Samuel function and integral closures of powers).
-/

public section

open scoped ENNReal

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) [IsReduced I.AssociatedGraded]

/-- If the associated graded ring of `I` is reduced, the `I`-adic order is homogeneous:
`ord_I(xᵏ) = k · ord_I(x)` for `k ≠ 0`. For `k = 0` it fails when `I = R`, where
`ord_I(1) = ∞`. -/
theorem adicOrder_pow (x : R) {k : ℕ} (hk : k ≠ 0) : I.adicOrder (x ^ k) = k • I.adicOrder x := by
  refine le_antisymm ?_ (nsmul_adicOrder_le_adicOrder_pow I x k)
  cases hx : I.adicOrder x with
  | top => simp [hk]
  | coe r =>
    obtain ⟨hr, hr'⟩ := (adicOrder_eq_natCast_iff I r).mp hx
    -- the `k`-th power of the initial form of `x` is the class of `x ^ k` in degree `k * r`
    have h := (pow_eq_zero_iff hk).not.mpr ((AssociatedGraded.mk_eq_zero_iff ⟨x, hr⟩).not.mpr hr')
    rw [AssociatedGraded.mk_pow, AssociatedGraded.mk_eq_zero_iff,
      ← natCast_le_adicOrder_iff, not_le] at h
    rw [nsmul_eq_mul, ← Nat.cast_mul]
    exact Order.le_of_lt_add_one (by exact_mod_cast h)

/-- If the associated graded ring of `I` is reduced, the asymptotic Samuel function of `I` is the
`I`-adic order. -/
theorem asymptoticSamuelFunction_eq_adicOrder (x : R) :
    I.asymptoticSamuelFunction x = (I.adicOrder x : ℝ≥0∞) := by
  refine le_antisymm ((asymptoticSamuelFunction_le_iff I).mpr fun n hn ↦ ?_)
    (adicOrder_le_asymptoticSamuelFunction I x)
  rw [adicOrder_pow I x hn, nsmul_eq_mul, ENat.toENNReal_mul, ENat.toENNReal_coe]
  exact ENNReal.div_le_of_le_mul' le_rfl

/-- If the associated graded ring of `I` is reduced, every power of `I` is integrally closed. -/
@[simp]
theorem integralClosure_pow_eq_self (n : ℕ) : (I ^ n).integralClosure = I ^ n := by
  refine le_antisymm (fun x hx ↦ ?_) (le_integralClosure _)
  have h := natCast_le_asymptoticSamuelFunction_of_mem_integralClosure_pow I hx
  rw [asymptoticSamuelFunction_eq_adicOrder, ← ENat.toENNReal_coe, ENat.toENNReal_le] at h
  exact (natCast_le_adicOrder_iff I n).mp h

end Ideal
