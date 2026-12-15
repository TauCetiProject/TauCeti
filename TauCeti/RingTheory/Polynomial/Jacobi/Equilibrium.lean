/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Stieltjes' equilibrium for the Jacobi polynomials

Place a charge `(α + 1) / 2` at `1`, a charge `(β + 1) / 2` at `-1`, and `n` unit charges at
distinct points `x₁, …, xₙ` of the line, every pair of charges repelling with the logarithmic
interaction. The charges `xᵢ` are in equilibrium when the force on each of them vanishes,

`∑_{j ≠ i} 1 / (xᵢ - xⱼ) + ((α + 1) / 2) / (xᵢ - 1) + ((β + 1) / 2) / (xᵢ + 1) = 0`.

Stieltjes proved that this happens exactly when the `xᵢ` are the zeros of the Jacobi polynomial
`Pₙ^{(α,β)}`. This file proves the characterization `Polynomial.jacobi_equilibrium_iff` over a
field of characteristic zero, for parameters with `(n + α + β + 1)_n ≠ 0` and points different
from `±1`. Its real case `Polynomial.jacobi_equilibrium_iff_real` assumes `-2 < α + β`; the
classical setting `α, β > -1` with the points in `(-1, 1)` is a special case.

The proof is Stieltjes'. With `f = ∏ i, (X - xᵢ)`, the identity
`f''(xᵢ) = 2 f'(xᵢ) ∑_{j ≠ i} 1 / (xᵢ - xⱼ)` (`Lagrange.eval_derivative_derivative_nodal`) turns
the equilibrium conditions into the vanishing at the `n` nodes of the Jacobi differential operator
applied to `f`. That polynomial has degree less than `n`, so it vanishes, and the uniqueness of the
polynomial solutions of the Jacobi equation (`Polynomial.eq_C_mul_jacobi_of_ode`) identifies `f`.

## References

* T. J. Stieltjes, *Sur certains polynômes qui vérifient une équation différentielle linéaire du
  second ordre et sur la théorie des fonctions de Lamé*, Acta Math. 6 (1885), 321–326.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, §6.7, Theorem 6.7.1.
-/

open Finset Lagrange

namespace Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- At a node `x i` distinct from the other nodes and from `±1`, the Jacobi differential operator
of index `n` applied to the nodal polynomial is its derivative times `-2 (x i - 1) (x i + 1)` times
the force on the charge at `x i`. -/
private theorem eval_jacobi_ode_nodal (α β : K) (n : ℕ) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {x : ι → K} {i : ι} (hi : i ∈ s) (hx : ∀ j ∈ s, j ≠ i → x i ≠ x j)
    (hx₁ : x i ≠ 1) (hx₂ : x i ≠ -1) :
    ((1 - X ^ 2) * derivative (derivative (nodal s x)) +
        (C (β - α) - C (α + β + 2) * X) * derivative (nodal s x) +
        C (n * (n + α + β + 1)) * nodal s x).eval (x i) =
      (derivative (nodal s x)).eval (x i) * (-2 * (x i - 1) * (x i + 1)) *
        (∑ j ∈ s.erase i, (x i - x j)⁻¹ + (α + 1) / 2 / (x i - 1) + (β + 1) / 2 / (x i + 1)) := by
  have h₁ : x i - 1 ≠ 0 := sub_ne_zero.mpr hx₁
  have h₂ : x i + 1 ≠ 0 := fun h ↦ hx₂ (by linear_combination h)
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_pow, eval_one,
    eval_nodal_at_node hi, mul_zero, add_zero, eval_derivative_derivative_nodal hi hx]
  field_simp
  ring

/-- **Stieltjes' electrostatic characterization of the zeros of the Jacobi polynomials.**
Over a field of characteristic zero, for parameters with `(n + α + β + 1)_n ≠ 0`, distinct points
`x i` different from `±1` are in equilibrium for the charges `(α + 1) / 2` at `1` and
`(β + 1) / 2` at `-1`, that is
`∑ j ∈ univ.erase i, (x i - x j)⁻¹ + (α + 1) / 2 / (x i - 1) + (β + 1) / 2 / (x i + 1) = 0` for
every `i`, exactly when they are the zeros of `Pₙ^{(α,β)}`: their monic nodal polynomial is the
normalized `jacobi α β n`. -/
public theorem jacobi_equilibrium_iff {α β : K} {n : ℕ}
    (h : (ascPochhammer K n).smeval (n + α + β + 1) ≠ 0) {x : Fin n → K}
    (hx : Function.Injective x) (hx₁ : ∀ i, x i ≠ 1) (hx₂ : ∀ i, x i ≠ -1) :
    (∀ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ + (α + 1) / 2 / (x i - 1) +
        (β + 1) / 2 / (x i + 1) = 0) ↔
      ∏ i, (X - C (x i)) = C (jacobi α β n).leadingCoeff⁻¹ * jacobi α β n := by
  rw [← nodal_eq]
  set p := nodal univ x
  have hpn : p.natDegree = n := by simp [p]
  have hdistinct (i j : Fin n) (_ : j ∈ univ) (hji : j ≠ i) : x i ≠ x j :=
    fun h ↦ hji (hx h.symm)
  have heval (i : Fin n) := eval_jacobi_ode_nodal α β n (mem_univ i) (hdistinct i) (hx₁ i) (hx₂ i)
  constructor
  · intro hf
    -- The operator applied to `p` has degree less than `n` and vanishes at the `n` nodes.
    have hL : (1 - X ^ 2) * derivative (derivative p) +
        (C (β - α) - C (α + β + 2) * X) * derivative p + C (n * (n + α + β + 1)) * p = 0 := by
      refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ hx.injOn ?_ fun i _ ↦ ?_
      · rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
        intro k hk
        rw [coeff_one_sub_X_sq_mul_derivative_derivative_add_of_natDegree_le α β n
          (hpn.trans_le hk)]
        rcases hk.eq_or_lt with rfl | hlt
        · simp
        · rw [coeff_eq_zero_of_natDegree_lt (hpn.trans_lt hlt), mul_zero]
      · rw [heval, hf, mul_zero]
    rw [eq_C_mul_jacobi_of_ode h hpn.le hL]
    have hp : p.coeff n = 1 := hpn ▸ nodal_monic.coeff_natDegree
    rw [hp, leadingCoeff, natDegree_jacobi α β n h, one_div]
  · intro heq i
    have hL : (1 - X ^ 2) * derivative (derivative p) +
        (C (β - α) - C (α + β + 2) * X) * derivative p + C (n * (n + α + β + 1)) * p = 0 := by
      rw [heq]
      simp only [derivative_C_mul]
      linear_combination C (jacobi α β n).leadingCoeff⁻¹ *
        one_sub_X_sq_mul_derivative_derivative_jacobi α β n
    have hd : (derivative p).eval (x i) ≠ 0 :=
      eval_derivative_nodal_ne_zero (mem_univ i) (hdistinct i)
    have h₁ : x i - 1 ≠ 0 := sub_ne_zero.mpr (hx₁ i)
    have h₂ : x i + 1 ≠ 0 := fun h ↦ hx₂ i (by linear_combination h)
    have hzero := heval i
    rw [hL, eval_zero, eq_comm] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero hd (mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₂))

/-- **Stieltjes' electrostatic characterization of the zeros of the Jacobi polynomials**, over
`ℝ`: for `-2 < α + β`, distinct real points `x i` different from `±1` are in equilibrium for the
charges `(α + 1) / 2` at `1` and `(β + 1) / 2` at `-1` exactly when their monic nodal polynomial
is the normalized `jacobi α β n`. This covers the classical setting `α, β > -1` with the points in
`(-1, 1)`. -/
public theorem jacobi_equilibrium_iff_real {α β : ℝ} (hαβ : -2 < α + β) {n : ℕ}
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx₁ : ∀ i, x i ≠ 1) (hx₂ : ∀ i, x i ≠ -1) :
    (∀ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ + (α + 1) / 2 / (x i - 1) +
        (β + 1) / 2 / (x i + 1) = 0) ↔
      ∏ i, (X - C (x i)) = C (jacobi α β n).leadingCoeff⁻¹ * jacobi α β n :=
  jacobi_equilibrium_iff (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add hαβ n) hx hx₁ hx₂

end Polynomial
