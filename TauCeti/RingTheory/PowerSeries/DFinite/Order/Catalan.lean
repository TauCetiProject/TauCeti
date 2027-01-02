/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import TauCeti.RingTheory.PowerSeries.DFinite.Order.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Catalan
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Rational

/-!
# The D-finite order of the Catalan series

Over every field `K`, the Catalan series `C = ∑ Cₙ Xⁿ` satisfies
`X (1 - 4 X) C′′ + (2 - 10 X) C′ - 2 C = 0` and no homogeneous linear differential equation
of order at most `1` with coefficients in `K[X]` and nonzero leading coefficient.
Its algebraic degree is also `2`
(`PowerSeries.algDegree_map_catalanSeries`), so in characteristic zero the bound of
`PowerSeries.exists_equation_le_natDegree` for the order of an algebraic series is attained.

## Main results

* `PowerSeries.sum_smul_iterate_derivative_map_catalanSeries`: the homogeneous equation above.
* `PowerSeries.dfiniteOrder_map_catalanSeries`: the D-finite order of the Catalan series is `2`.

## Proof

The equation is the derivative of `X (1 - 4 X) C′ + (1 - 2 X) C = 1`. By the latter, an equation
`p₀ C + p₁ C′ = 0` with `p₁ ≠ 0` gives `((1 - 2 X) p₁ - X (1 - 4 X) p₀) C = p₁`, so that `C` would
be rational.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press,
  2023, Theorem 6.4.6, p. 205, for the general bound on the order of an inhomogeneous differential
  equation for an algebraic series in characteristic zero.
-/

public section

open Polynomial

namespace PowerSeries

/-- The homogeneous second-order equation for the Catalan series over a commutative
`k`-algebra, with coefficients in `k[X]`. -/
theorem sum_smul_iterate_derivative_map_catalanSeries (k K : Type*) [CommRing k] [CommRing K]
    [Algebra k K] :
    ∑ i, (![-2, 2 - 10 * Polynomial.X, Polynomial.X * (1 - 4 * Polynomial.X)] :
      Fin 3 → k[X]) i • (d⁄dX)^[i] (map (Nat.castRingHom K) catalanSeries) = 0 := by
  have hd := congrArg (derivative (R := K))
    (X_mul_one_sub_four_mul_X_mul_derivative_map_catalanSeries_add K)
  have hsmul (p : k[X]) (f : K⟦X⟧) :
      p • f = (p.map (algebraMap k K) : K⟦X⟧) * f := by
    rw [← polynomial_map_algebraMap_smul (S := K), Polynomial.smul_eq_coe_mul]
  have hcoe (n : ℕ) [n.AtLeastTwo] : ((ofNat(n) : K[X]) : K⟦X⟧) = ofNat(n) :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom n
  rw [Fin.sum_univ_three]
  simp [Derivation.leibniz, hsmul, hcoe] at hd ⊢
  linear_combination hd

/-- The Catalan series over a nontrivial `k`-algebra has minimal differential order `2`
over `k[X]`. -/
@[simp]
theorem dfiniteOrder_map_catalanSeries (k K : Type*) [Field k] [CommRing K] [Nontrivial K]
    [Algebra k K] : dfiniteOrder k (map (Nat.castRingHom K) catalanSeries) = 2 := by
  rw [show Nat.castRingHom K = (algebraMap k K).comp (Nat.castRingHom k) from Subsingleton.elim _ _,
    PowerSeries.map_comp, RingHom.comp_apply, dfiniteOrder_map_algebraMap]
  have heq := sum_smul_iterate_derivative_map_catalanSeries k k
  have h := X_mul_one_sub_four_mul_X_mul_derivative_map_catalanSeries_add k
  have hrat := not_isRational_map_catalanSeries k
  generalize map (Nat.castRingHom k) catalanSeries = f at h hrat heq ⊢
  have hcoe (n : ℕ) [n.AtLeastTwo] : ((ofNat(n) : k[X]) : k⟦X⟧) = ofNat(n) :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom n
  refine dfiniteOrder_eq ?_ heq (Fintype.linearIndependent_iff.mpr fun p hp ↦ ?_)
  · intro h0
    simpa [mul_sub, Polynomial.coeff_X, Polynomial.coeff_one] using
      congrArg (fun q : k[X] ↦ q.coeff 1) h0
  rw [Fin.sum_univ_two, Polynomial.smul_eq_coe_mul, Polynomial.smul_eq_coe_mul] at hp
  simp only [Fin.val_zero, Fin.val_one, Function.iterate_zero, id_eq, Function.iterate_one] at hp
  have hp₁ : p 1 = 0 := by
    by_contra hp₁
    have hmul : f * (((1 - 2 * Polynomial.X) * p 1 -
        Polynomial.X * (1 - 4 * Polynomial.X) * p 0 : k[X]) : k⟦X⟧) = (p 1 : k⟦X⟧) := by
      push_cast [hcoe]
      linear_combination (p 1 : k⟦X⟧) * h - X * (1 - 4 * X) * hp
    refine hrat (isRational_iff_exists_ne_zero.mpr ⟨_, _, fun h0 ↦ hp₁ ?_, hmul⟩)
    rw [h0, Polynomial.coe_zero, mul_zero] at hmul
    exact Polynomial.coe_eq_zero_iff.mp hmul.symm
  have hf : f ≠ 0 := fun h0 ↦ hrat (h0 ▸ isRational_zero)
  have hp₀ : p 0 = 0 := by
    simpa [hp₁, hf] using hp
  exact Fin.forall_fin_two.mpr ⟨hp₀, hp₁⟩

end PowerSeries
