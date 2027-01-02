/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Weierstrass.ZeroCount
import Mathlib.Algebra.CharP.Algebra
import TauCeti.RingTheory.PowerSeries.Exp.HasseDeriv

/-!
# The zero multiset of the `p`-adic exponential series

Every Hasse derivative of the formal exponential is a rational multiple of it, so a Taylor translate
of `exp` whose constant term vanishes is zero. Hence no point of a normed field `L` over `ℚ_[p]` has
a positive finite multiplicity, and the zero multiset of `exp` is empty on every closed disc of `L`.

At a radius `r ≥ 0` at which `exp` is restricted, and for complete `L`, this says that `exp` has no
zero in the closed disc of radius `r`. At larger radii it is a statement on the totalized multiset
only: the series may diverge at points of the disc, where its totalized value is `0`.

## Main results

* `PowerSeries.zeroMultiset_exp`: the zero multiset of `exp` over `ℚ_[p]` is empty at every radius,
  in every normed field over `ℚ_[p]`.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition, Graduate
  Texts in Mathematics 58, Springer, 1984, Chapter IV §1.
-/

public section

namespace PowerSeries

/-- **The zero multiset of the exponential is empty at every radius**, in every normed field `L`
over `ℚ_[p]`. Every Hasse derivative of `exp` is a multiple of `exp`, so a Taylor translate of `exp`
with zero constant term vanishes, and no point has a positive finite multiplicity. Where `exp` is
restricted at `r` and `L` is complete this says that `exp` has no zeros in the closed disc of radius
`r`. At larger radii it is a statement on the totalized multiset only: the series may diverge at
points of the disc, where its totalized value is `0`. -/
@[simp]
theorem zeroMultiset_exp {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
    (r : ℝ) : (exp ℚ_[p]).zeroMultiset r L = 0 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  by_contra hne
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have h0 := ((mem_zeroMultiset_iff_of_zeroMultiset_ne_zero hne).mp hx).2
  have hc := order_taylor_eq_count_zeroMultiset_of_zeroMultiset_ne_zero hne
    (norm_le_of_mem_zeroMultiset hx)
  rw [map_exp] at h0 hc
  -- Every coefficient of the translate is a multiple of the value of `exp` at `x`.
  have ht : taylor x (exp L) = 0 := by
    ext n
    rw [evalAt_def] at h0
    rw [coeff_taylor, hasseDeriv_exp, evalAt_def, map_zero]
    simp_rw [Algebra.smul_def (_ : ℚ), algebraMap_apply, coeff_C_mul, mul_smul]
    rw [tsum_const_smul'', h0, smul_zero]
  simp [ht] at hc

end PowerSeries
