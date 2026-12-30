/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import TauCeti.RingTheory.PowerSeries.DFinite.Order
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Catalan
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Rational

/-!
# The D-finite order of the Catalan series

Over every field `K`, the Catalan series `C = ∑ Cₙ Xⁿ` satisfies
`X (1 - 4 X) C′′ + (2 - 10 X) C′ - 2 C = 0` and no linear differential equation of order at most `1`
with coefficients in `K[X]` and nonzero leading coefficient. Its algebraic degree is also `2`
(`PowerSeries.algDegree_map_catalanSeries`), so in characteristic zero the bound of
`PowerSeries.exists_equation_le_natDegree` for the order of an algebraic series is attained.

## Main results

* `PowerSeries.dfiniteOrder_map_catalanSeries`: the D-finite order of the Catalan series is `2`.

## Proof

The equation is the derivative of `X (1 - 4 X) C′ + (1 - 2 X) C = 1`. By the latter, an equation
`p₀ C + p₁ C′ = 0` with `p₁ ≠ 0` gives `((1 - 2 X) p₁ - X (1 - 4 X) p₀) C = p₁`, so that `C` would
be rational.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999,
  Theorem 6.4.6, p. 205, for the inhomogeneous equation of order `1`.
-/

public section

open Polynomial

namespace PowerSeries

/-- Over every field, the least order of a linear differential equation with polynomial coefficients
for the Catalan series is `2`. -/
@[simp]
theorem dfiniteOrder_map_catalanSeries (K : Type*) [Field K] :
    dfiniteOrder K (map (Nat.castRingHom K) catalanSeries) = 2 := by
  have h := X_mul_one_sub_four_mul_X_mul_derivative_map_catalanSeries_add K
  have hrat := not_isRational_map_catalanSeries K
  generalize map (Nat.castRingHom K) catalanSeries = f at h hrat ⊢
  have hsmul (p : K[X]) (g : K⟦X⟧) : p • g = (p : K⟦X⟧) * g := by
    rw [Algebra.smul_def, algebraMap_polynomial_powerSeries]
  have hcoe (n : ℕ) [n.AtLeastTwo] : ((ofNat(n) : K[X]) : K⟦X⟧) = ofNat(n) :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom n
  refine dfiniteOrder_eq (p := ![-2, 2 - 10 * Polynomial.X,
    Polynomial.X * (1 - 4 * Polynomial.X)]) ?_ ?_ (Fintype.linearIndependent_iff.mpr fun p hp ↦ ?_)
  · intro h0
    simpa [mul_sub, Polynomial.coeff_X, Polynomial.coeff_one] using
      congrArg (fun q : K[X] ↦ q.coeff 1) h0
  · have hd := congrArg (derivative (R := K)) h
    have hd₂ : d⁄dX (2 : K⟦X⟧) = 0 := by
      simpa using Derivation.map_natCast (derivative (R := K)) 2
    have hd₄ : d⁄dX (4 : K⟦X⟧) = 0 := by
      simpa using Derivation.map_natCast (derivative (R := K)) 4
    refine (Fin.sum_univ_three _).trans ?_
    simp [Derivation.leibniz, hsmul, hcoe, hd₂, hd₄] at hd ⊢
    linear_combination hd
  rw [Fin.sum_univ_two, hsmul, hsmul] at hp
  simp only [Fin.val_zero, Fin.val_one, Function.iterate_zero, id_eq, Function.iterate_one] at hp
  have hp₁ : p 1 = 0 := by
    by_contra hp₁
    have hmul : f * (((1 - 2 * Polynomial.X) * p 1 -
        Polynomial.X * (1 - 4 * Polynomial.X) * p 0 : K[X]) : K⟦X⟧) = (p 1 : K⟦X⟧) := by
      push_cast [hcoe]
      linear_combination (p 1 : K⟦X⟧) * h - X * (1 - 4 * X) * hp
    refine hrat (isRational_iff_exists_ne_zero.mpr ⟨_, _, fun h0 ↦ hp₁ ?_, hmul⟩)
    rw [h0, Polynomial.coe_zero, mul_zero] at hmul
    exact Polynomial.coe_eq_zero_iff.mp hmul.symm
  have hf : f ≠ 0 := fun h0 ↦ hrat (h0 ▸ isRational_zero)
  have hp₀ : p 0 = 0 := by
    simpa [hp₁, hf] using hp
  exact Fin.forall_fin_two.mpr ⟨hp₀, hp₁⟩

end PowerSeries
