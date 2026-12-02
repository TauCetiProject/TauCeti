/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Polynomial.Hermite.Heat

/-!
# Stieltjes' equilibrium for the probabilists' Hermite polynomials

A configuration of distinct nodes satisfies the reciprocal-difference equations for a
quadratic external field exactly when its monic nodal polynomial is the probabilists' Hermite
polynomial. This characterization is algebraic and holds over any field of characteristic zero.

Stieltjes' argument evaluates the Hermite differential equation at the nodes and uses
the second derivative of a nodal polynomial there. See G. Szegő,
[*Orthogonal Polynomials*, §6.7](https://doi.org/10.1090/coll/023), with the variable
rescaled to the probabilists' normalization. The differential equation is the unit-variance
case of `TauCeti.hermiteHeat_ode`.
-/

open Finset Lagrange

namespace Polynomial

private theorem coeff_hermite_equation_of_natDegree_le {R : Type*} [Ring R] {p : R[X]} {n k : ℕ}
    (h : p.natDegree ≤ k) :
    (p.derivative.derivative - X * p.derivative + C (n : R) * p).coeff k =
      ((n : R) - k) * p.coeff k := by
  rw [coeff_add, coeff_sub, coeff_derivative, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 1 + 1),
    coeff_X_mul_derivative, coeff_C_mul, sub_mul, zero_mul, zero_mul, zero_sub,
    sub_eq_add_neg, add_comm]

variable {K : Type*} [Field K] [CharZero K]

private theorem eq_of_monic_of_hermite_equation {p q : K[X]} {n : ℕ}
    (hp : p.Monic) (hq : q.Monic) (hpn : p.degree = n) (hqn : q.degree = n)
    (hpode : p.derivative.derivative - X * p.derivative + C (n : K) * p = 0)
    (hqode : q.derivative.derivative - X * q.derivative + C (n : K) * q = 0) : p = q := by
  by_contra hpq
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hlt : (p - q).degree < (n : WithBot ℕ) :=
    hpn ▸ degree_sub_lt_left (hpn.trans hqn.symm) hp.ne_zero (hp.trans hq.symm)
  have hkn := (natDegree_lt_iff_degree_lt hne).mpr hlt
  have hode : (p - q).derivative.derivative - X * (p - q).derivative +
      C (n : K) * (p - q) = 0 := by
    simp only [map_sub]
    linear_combination hpode - hqode
  have hcoeff := congrArg (fun r : K[X] ↦ r.coeff (p - q).natDegree) hode
  rw [coeff_hermite_equation_of_natDegree_le le_rfl, coeff_zero] at hcoeff
  rw [coeff_natDegree] at hcoeff
  exact (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hkn.ne.symm))
    (leadingCoeff_ne_zero.mpr hne)) hcoeff

/-- Distinct nodes are in Hermite equilibrium exactly when their monic nodal polynomial is
the probabilists' Hermite polynomial. In this normalization the balance at node `x i` is
`∑ j ∈ univ.erase i, (x i - x j)⁻¹ = x i / 2`. -/
public theorem hermite_equilibrium_iff {n : ℕ} {x : Fin n → K} (hx : Function.Injective x) :
    (∀ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ = x i / 2) ↔
      ∏ i, (X - C (x i)) = (hermite n).map (Int.castRingHom K) := by
  let p := nodal univ x
  let q := (hermite n).map (Int.castRingHom K)
  have hp : p.Monic := nodal_monic
  have hpn : p.degree = n := by simp [p]
  have hpn' : p.natDegree = n := by simp [p]
  have hq : q.Monic := (hermite_monic n).map _
  have hqn : q.degree = n := by
    rw [degree_eq_natDegree hq.ne_zero, (hermite_monic n).natDegree_map, natDegree_hermite]
  have hqode : q.derivative.derivative - X * q.derivative + C (n : K) * q = 0 := by
    simpa only [TauCeti.hermiteHeat_one_right, map_one, one_mul, q] using
      TauCeti.hermiteHeat_ode n (1 : K)
  have hdistinct (i j : Fin n) (_ : j ∈ univ) (hji : j ≠ i) : x i ≠ x j :=
    fun h ↦ hji (hx h.symm)
  have heval (i : Fin n) : (p.derivative.derivative - X * p.derivative + C (n : K) * p).eval
      (x i) = p.derivative.eval (x i) *
        (2 * (∑ j ∈ univ.erase i, (x i - x j)⁻¹) - x i) := by
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, p, eval_nodal_at_node (mem_univ i),
      mul_zero, add_zero, eval_derivative_derivative_nodal (mem_univ i) (hdistinct i)]
    ring
  rw [← nodal_eq]
  constructor
  · intro h
    apply eq_of_monic_of_hermite_equation hp hq hpn hqn _ hqode
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ hx.injOn ?_ fun i _ ↦ ?_
    · rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_hermite_equation_of_natDegree_le (hpn'.trans_le hk)]
      rcases hk.eq_or_lt with rfl | hlt
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (hpn'.trans_lt hlt), mul_zero]
    · rw [heval, h]
      simp [mul_div_cancel₀ _ (two_ne_zero : (2 : K) ≠ 0)]
  · intro heq i
    have hpq : p = q := heq
    have hpode : p.derivative.derivative - X * p.derivative + C (n : K) * p = 0 :=
      hpq ▸ hqode
    have hd : p.derivative.eval (x i) ≠ 0 :=
      eval_derivative_nodal_ne_zero (mem_univ i) (hdistinct i)
    have hzero := heval i
    rw [hpode, eval_zero, eq_comm, mul_eq_zero, or_iff_right hd, sub_eq_zero] at hzero
    exact (eq_div_iff (two_ne_zero : (2 : K) ≠ 0)).mpr (by simpa [mul_comm] using hzero)

end Polynomial
