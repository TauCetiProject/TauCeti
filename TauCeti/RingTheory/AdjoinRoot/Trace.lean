/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# The trace of a polynomial modulo a monic polynomial

The companion matrix computes the trace in `R[X]/(g)` over every commutative ring. Its
characteristic polynomial gives additivity in the modulus, even for repeated factors. Newton's
identities determine how the trace changes when one coefficient of the modulus varies.
-/

public section

open Finset Matrix Polynomial
open scoped Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R]

/-- The trace of a polynomial modulo monic `g` is the matrix trace of that polynomial
evaluated at the companion matrix of `g`. -/
theorem trace_mk_eq_trace_aeval_companion {g : R[X]} (hg : g.Monic) (f : R[X]) :
    Algebra.trace R (AdjoinRoot g) (mk g f) = (aeval g.companion f).trace := by
  rw [Algebra.trace_eq_matrix_trace (powerBasis' hg).basis, ← aeval_eq,
    ← aeval_algHom_apply, Polynomial.leftMulMatrix_root_eq_companion hg]
  rfl

/-- In any domain where the monic modulus splits, the trace is the sum of the values of
the polynomial at the roots of the modulus, counted with multiplicity. -/
theorem map_trace_mk_eq_sum_roots_of_splits {S : Type*} [CommRing S] [IsDomain S]
    (φ : R →+* S) {g : R[X]} (hg : g.Monic) (hs : (g.map φ).Splits) (f : R[X]) :
    φ (Algebra.trace R (AdjoinRoot g) (mk g f)) = ((g.map φ).roots.map (f.map φ).eval).sum := by
  have hc : (g.companion.map φ).charpoly = g.map φ := by
    rw [Matrix.charpoly_map, Polynomial.charpoly_companion hg]
  rw [trace_mk_eq_trace_aeval_companion hg, AddMonoidHom.map_trace, ← Matrix.aeval_map,
    Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits (hc ▸ hs), hc]

/-- The companion matrix of a product has the same power traces as the block diagonal
matrix of the two companion matrices. -/
private theorem trace_companion_mul_pow {g h : R[X]} (hg : g.Monic) (hh : h.Monic) (j : ℕ) :
    ((g * h).companion ^ j).trace = (g.companion ^ j).trace + (h.companion ^ j).trace := by
  let B := fromBlocks g.companion 0 0 h.companion
  have hc : (g * h).companion.charpoly = B.charpoly := by
    simp [B, charpoly_fromBlocks_zero₂₁, Polynomial.charpoly_companion, hg, hh, hg.mul hh]
  rw [Matrix.trace_pow_eq_of_charpoly_eq hc j]
  simp [B, Matrix.fromBlocks_diagonal_pow, Matrix.trace_fromBlocks]

/-- The trace modulo a product of monic polynomials is the sum of the two traces,
including when the factors have common roots. -/
theorem trace_mk_mul_modulus {g h : R[X]} (hg : g.Monic) (hh : h.Monic) (f : R[X]) :
    Algebra.trace R (AdjoinRoot (g * h)) (mk (g * h) f) =
      Algebra.trace R (AdjoinRoot g) (mk g f) + Algebra.trace R (AdjoinRoot h) (mk h f) := by
  simp only [trace_mk_eq_trace_aeval_companion (hg.mul hh), trace_mk_eq_trace_aeval_companion hg,
    trace_mk_eq_trace_aeval_companion hh, aeval_eq_sum_range, Matrix.trace_sum, Matrix.trace_smul,
    trace_companion_mul_pow hg hh, smul_add, Finset.sum_add_distrib]

/-- Modulo `X - C a`, the trace of `f` is its value at `a`. -/
theorem trace_mk_X_sub_C (a : R) (f : R[X]) :
    Algebra.trace R (AdjoinRoot (X - C a)) (mk (X - C a) f) = f.eval a := by
  let e : AdjoinRoot (X - C a) ≃ₐ[R] R := Polynomial.quotientSpanXSubCAlgEquiv a
  calc
    _ = Algebra.trace R R (e (mk (X - C a) f)) :=
      (Algebra.trace_eq_of_algEquiv e _).symm
    _ = _ := by
      rw [Algebra.trace_self_apply]
      exact Polynomial.quotientSpanXSubCAlgEquiv_mk a f

/-- For monic moduli of equal degree whose reversed coefficients agree below
`n = f.natDegree`, the trace difference depends only on the coefficient of index `n`. -/
theorem trace_mk_sub_of_reverse_coeff_eq {g h : R[X]} (hg : g.Monic) (hh : h.Monic)
    (hd : g.natDegree = h.natDegree) {f : R[X]}
    (hlow : ∀ i < f.natDegree, g.reverse.coeff i = h.reverse.coeff i) :
    Algebra.trace R (AdjoinRoot g) (mk g f) - Algebra.trace R (AdjoinRoot h) (mk h f) =
      f.leadingCoeff * (f.natDegree : R) *
        (h.reverse.coeff f.natDegree - g.reverse.coeff f.natDegree) := by
  rcases f.natDegree.eq_zero_or_pos with hz | hn
  · rw [hz]
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_eq_zero]
    rw [eq_C_of_natDegree_eq_zero hz, trace_mk_eq_trace_aeval_companion hg,
      trace_mk_eq_trace_aeval_companion hh]
    simp [Algebra.algebraMap_eq_smul_one, hd]
  have hnew (j : ℕ) (hj : 0 < j) (hle : j ≤ f.natDegree) :=
    Matrix.trace_pow_add_mul_coeff_charpolyRev_eq_of_coeff_eq (A := g.companion) (B := h.companion)
      j hj (fun i hi ↦ by simpa [← Matrix.reverse_charpoly, Polynomial.charpoly_companion hg,
        Polynomial.charpoly_companion hh] using hlow i (by omega))
  simp only [← Matrix.reverse_charpoly, Polynomial.charpoly_companion hg,
    Polynomial.charpoly_companion hh] at hnew
  have hsmall (j : ℕ) (hj : j < f.natDegree) :
      (g.companion ^ j).trace = (h.companion ^ j).trace := by
    rcases j.eq_zero_or_pos with rfl | hpos
    · simp [hd]
    · have he := hnew j hpos hj.le
      rw [hlow j hj] at he
      exact add_right_cancel he
  have hs : ∑ i ∈ range f.natDegree, f.coeff i * (g.companion ^ i).trace =
      ∑ i ∈ range f.natDegree, f.coeff i * (h.companion ^ i).trace :=
    sum_congr rfl fun i hi ↦ by rw [hsmall i (mem_range.1 hi)]
  simp only [trace_mk_eq_trace_aeval_companion hg, trace_mk_eq_trace_aeval_companion hh,
    aeval_eq_sum_range, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, sum_range_succ,
    coeff_natDegree, hs]
  linear_combination f.leadingCoeff * hnew f.natDegree hn le_rfl

/-- Adding `a` to the coefficient of degree `deg g - deg f` in the monic modulus `g`
subtracts `f.leadingCoeff * deg f * a` from the trace of `f`. -/
theorem trace_mk_add_monomial_modulus {g f : R[X]} (hg : g.Monic) (hn : 0 < f.natDegree)
    (hd : f.natDegree ≤ g.natDegree) (a : R) :
    let g' := g + monomial (g.natDegree - f.natDegree) a
    Algebra.trace R (AdjoinRoot g') (mk g' f) =
      Algebra.trace R (AdjoinRoot g) (mk g f) - f.leadingCoeff * f.natDegree * a := by
  let p := monomial (g.natDegree - f.natDegree) a
  have hp : p.natDegree < g.natDegree :=
    (natDegree_monomial_le _).trans_lt (by omega)
  have hd' : (g + p).natDegree = g.natDegree := natDegree_add_eq_left_of_natDegree_lt hp
  have hc (i : ℕ) (hi : i ≤ f.natDegree) :
      (g + p).reverse.coeff i = g.reverse.coeff i + if i = f.natDegree then a else 0 := by
    rw [coeff_reverse, coeff_reverse, hd', revAt_le (hi.trans hd), coeff_add, add_right_inj]
    have heq : g.natDegree - f.natDegree = g.natDegree - i ↔ i = f.natDegree := by omega
    simp only [p, coeff_monomial_apply, heq]
  have he := trace_mk_sub_of_reverse_coeff_eq (f := f) (hg.add_of_left (degree_lt_degree hp)) hg hd'
    (fun i hi ↦ by simpa [hi.ne] using hc i hi.le)
  simp only [hc _ le_rfl, ite_true] at he
  dsimp only
  change Algebra.trace R (AdjoinRoot (g + p)) (mk (g + p) f) = _
  linear_combination he

end AdjoinRoot
