/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Polynomial.Laguerre.Recurrence

/-!
# Stieltjes' equilibrium for the Laguerre polynomials

Place a charge `(α + 1) / 2` at the origin and `n` unit charges at distinct points
`x₁, …, xₙ` of the line, in the external field of constant strength `1 / 2` pulling towards the
origin, every pair of charges repelling with the logarithmic interaction. The charges `xᵢ` are in
equilibrium when the force on each of them vanishes,

`∑_{j ≠ i} 1 / (xᵢ - xⱼ) + ((α + 1) / 2) / xᵢ = 1 / 2`.

Stieltjes proved that this happens exactly when the `xᵢ` are the zeros of the generalized
Laguerre polynomial `Lₙ^{(α)}`. This file proves the characterization
`Polynomial.laguerre_equilibrium_iff` over a field of characteristic zero, for every value of the
parameter and every configuration of distinct nonzero points. The classical setting `α > -1`
with the points on the positive half line is a special case.

The proof is Stieltjes'. With `f = ∏ i, (X - xᵢ)`, the identity
`f''(xᵢ) = 2 f'(xᵢ) ∑_{j ≠ i} 1 / (xᵢ - xⱼ)` (`Lagrange.eval_derivative_derivative_nodal`) turns
the equilibrium conditions into the vanishing at the `n` nodes of the Laguerre differential
operator applied to `f`. That polynomial has degree less than `n`, so it vanishes, and the
uniqueness of the polynomial solutions of the Laguerre equation
(`Polynomial.eq_C_mul_laguerre_of_ode`) identifies `f`.

## References

* T. J. Stieltjes, *Sur certains polynômes qui vérifient une équation différentielle linéaire du
  second ordre et sur la théorie des fonctions de Lamé*, Acta Math. 6 (1885), 321–326.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, §6.7.
-/

open Finset Lagrange

namespace Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- At a node `x i` distinct from the other nodes and from `0`, the Laguerre differential operator
of index `n` applied to the nodal polynomial is its derivative times `2 x i` times the net force
on the charge at `x i`. -/
private theorem eval_laguerre_ode_nodal (α : K) (n : ℕ) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {x : ι → K} {i : ι} (hi : i ∈ s) (hx : ∀ j ∈ s, j ≠ i → x i ≠ x j)
    (hx₀ : x i ≠ 0) :
    (X * derivative (derivative (nodal s x)) + (C (α + 1) - X) * derivative (nodal s x) +
        C (n : K) * nodal s x).eval (x i) =
      (derivative (nodal s x)).eval (x i) * (2 * x i) *
        (∑ j ∈ s.erase i, (x i - x j)⁻¹ + (α + 1) / 2 / x i - 1 / 2) := by
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_nodal_at_node hi, mul_zero,
    add_zero, eval_derivative_derivative_nodal hi hx]
  field_simp
  ring

/-- **Stieltjes' electrostatic characterization of the zeros of the Laguerre polynomials.**
Over a field of characteristic zero, for every parameter `α`, distinct nonzero points `x i` are in
equilibrium for the charge `(α + 1) / 2` at `0` and the external field `1 / 2`, that is
`∑ j ∈ univ.erase i, (x i - x j)⁻¹ + (α + 1) / 2 / x i = 1 / 2` for every `i`, exactly when they
are the zeros of `Lₙ^{(α)}`: their monic nodal polynomial is the normalized `laguerre α n`. This
covers the classical setting `α > -1` with the points in `(0, ∞)`. -/
public theorem laguerre_equilibrium_iff {α : K} {n : ℕ} {x : Fin n → K}
    (hx : Function.Injective x) (hx₀ : ∀ i, x i ≠ 0) :
    (∀ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ + (α + 1) / 2 / x i = 1 / 2) ↔
      ∏ i, (X - C (x i)) = C (laguerre α n).leadingCoeff⁻¹ * laguerre α n := by
  rw [← nodal_eq]
  set p := nodal univ x
  have hpn : p.natDegree = n := by simp [p]
  have hdistinct (i j : Fin n) (_ : j ∈ univ) (hji : j ≠ i) : x i ≠ x j :=
    fun h ↦ hji (hx h.symm)
  have heval (i : Fin n) := eval_laguerre_ode_nodal α n (mem_univ i) (hdistinct i) (hx₀ i)
  constructor
  · intro hf
    -- The operator applied to `p` has degree less than `n` and vanishes at the `n` nodes.
    have hL : X * derivative (derivative p) + (C (α + 1) - X) * derivative p +
        C (n : K) * p = 0 := by
      refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ hx.injOn ?_ fun i _ ↦ ?_
      · rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
        intro k hk
        rw [coeff_X_mul_derivative_derivative_add_of_natDegree_le α n (hpn.trans_le hk)]
        rcases hk.eq_or_lt with rfl | hlt
        · simp
        · rw [coeff_eq_zero_of_natDegree_lt (hpn.trans_lt hlt), mul_zero]
      · rw [heval, hf, sub_self, mul_zero]
    rw [eq_C_mul_laguerre_of_ode hpn.le hL]
    have hp : p.coeff n = 1 := hpn ▸ nodal_monic.coeff_natDegree
    rw [hp, leadingCoeff, natDegree_laguerre, one_div]
  · intro heq i
    have hL : X * derivative (derivative p) + (C (α + 1) - X) * derivative p +
        C (n : K) * p = 0 := by
      rw [heq]
      simp only [derivative_C_mul]
      linear_combination C (laguerre α n).leadingCoeff⁻¹ * X_mul_derivative_derivative_laguerre α n
    have hd : (derivative p).eval (x i) ≠ 0 :=
      eval_derivative_nodal_ne_zero (mem_univ i) (hdistinct i)
    have hzero := heval i
    rw [hL, eval_zero, eq_comm] at hzero
    exact sub_eq_zero.mp <| (mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero hd (mul_ne_zero two_ne_zero (hx₀ i)))

end Polynomial
