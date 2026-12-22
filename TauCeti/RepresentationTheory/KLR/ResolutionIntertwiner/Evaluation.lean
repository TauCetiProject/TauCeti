/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Scalars

import all TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Scalars

/-!
# Polynomial evaluation at the first dot

Place `Rₙ` on the last `n` of `n + 1` strands and evaluate an extra polynomial variable at
the first dot. The first dot commutes with this block, so evaluation is an algebra map even
though the coefficient algebra is noncommutative. Central colour polynomials evaluate by
substituting the first dot and the corresponding tail dot in each colour-dependent factor.
The resolution parameter polynomial is a specialization of this formula.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

/-- Evaluate an extra variable at the first dot, placing all coefficients on the last `n`
strands. This is an algebra map because the first dot commutes with the coefficient block. -/
def resolutionPolynomialEval :
    Polynomial (QuiverHeckeAlgebra P n) →ₐ[k] QuiverHeckeAlgebra P (n + 1) :=
  Polynomial.eval₂AlgHom (blockMap P 1 n (n + 1) (by omega)) (y 0) fun z => by
    have h := commute_blockMap (P := P) (a := 0) (b := 1) (n := 1) (n' := n)
      (m := n + 1) (by omega) (by omega) (by omega) (y 0) z
    simpa using h.symm

variable {P n}

/-- Constants in the resolution polynomial are placed on the last `n` strands. -/
@[simp]
theorem resolutionPolynomialEval_C (z : QuiverHeckeAlgebra P n) :
    resolutionPolynomialEval P n (Polynomial.C z) = blockMap P 1 n (n + 1) (by omega) z := by
  simp only [resolutionPolynomialEval, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C,
    AlgHom.coe_toRingHom]

/-- The extra polynomial variable acts by the first dot. -/
@[simp]
theorem resolutionPolynomialEval_X :
    resolutionPolynomialEval P n Polynomial.X = y 0 := by
  rw [resolutionPolynomialEval, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X]

/-- Evaluation at the first dot commutes with mapping dot-polynomial coefficients into the
tail block: shift their variables to the tail, then evaluate all dot variables. -/
theorem resolutionPolynomialEval_map_aevalOfCommute (p : Polynomial (MvPolynomial (Fin n) k)) :
    resolutionPolynomialEval P n
        (p.map (aevalOfCommute y commute_y).toRingHom) =
      orderedProdEval y (p.eval₂ (rename Fin.succ).toRingHom (X 0)) := by
  have h : (resolutionPolynomialEval P n).comp
        (Polynomial.mapAlgHom (aevalOfCommute y commute_y)) =
      (aevalOfCommute y commute_y).comp
        (Polynomial.eval₂AlgHom (rename Fin.succ) (X 0) (fun _ => Commute.all _ _)) := by
    apply Polynomial.algHom_ext'
    · ext r
      simp only [AlgHom.coe_comp, Polynomial.coe_mapAlgHom, Function.comp_apply,
        Polynomial.CAlgHom_apply, Polynomial.map_C, RingHom.coe_coe, aevalOfCommute_X,
        resolutionPolynomialEval_C, blockMap_y, Polynomial.eval₂AlgHom_apply,
        Polynomial.eval₂_C, rename_X]
      congr 1
      exact Fin.ext (Nat.add_comm _ _)
    · simp
  simpa only [AlgHom.comp_apply, Polynomial.coe_mapAlgHom, AlgHom.coe_toRingHom,
    AlgHom.toRingHom_eq_coe, Polynomial.eval₂AlgHom_apply] using
    (AlgHom.congr_fun h p).trans (aevalOfCommute_y _)

/-- On a sequence idempotent, evaluation of a central colour polynomial substitutes the
first dot and each corresponding tail dot into its colour-dependent factors. -/
@[simp]
theorem resolutionPolynomialEval_centralColorPolynomial_mul_e
    (F : I → MvPolynomial (Fin 2) k) (i : Fin (n + 1) → I) :
    resolutionPolynomialEval P n (centralColorPolynomial P n F) * e i =
      orderedProdEval y (∏ r : Fin n, rename ![0, r.succ] (F (i r.succ))) * e i := by
  have h := congrArg (resolutionPolynomialEval P n)
    (centralColorPolynomial_mul_C_e (P := P) F (fun r => i r.succ))
  simp only [map_mul, resolutionPolynomialEval_C] at h
  have h' := congrArg (· * e i) h
  have ht : (fun r : Fin n => i ⟨1 + ↑r, by omega⟩) = (fun r => i r.succ) := by
    funext r
    exact congrArg i (Fin.ext (Nat.add_comm _ _))
  simp only [mul_assoc, blockMap_e_mul_e, ht, ite_true] at h'
  rw [resolutionPolynomialEval_map_aevalOfCommute, colorPolynomialProduct_eval₂] at h'
  exact h'

/-- Evaluating a central colour polynomial gives the polynomial family obtained by
substituting the first dot and the corresponding tail dot in every colour factor. -/
theorem resolutionPolynomialEval_centralColorPolynomial (F : I → MvPolynomial (Fin 2) k) :
    resolutionPolynomialEval P n (centralColorPolynomial P n F) =
      polynomialFamilyMap P (n + 1)
        (fun i => ∏ r : Fin n, rename ![0, r.succ] (F (i r.succ))) := by
  apply eq_of_forall_mul_e_eq
  intro i
  rw [resolutionPolynomialEval_centralColorPolynomial_mul_e, polynomialFamilyMap_mul_e]

/-- On a sequence idempotent, evaluation of the central parameter polynomial is the product
of the parameter factors comparing each tail colour with the supplied `c`, independently of
`i 0`. Unequal-colour factors are evaluated at the first dot and the corresponding tail dot. -/
@[simp]
theorem resolutionPolynomialEval_resolutionParameterPolynomial_mul_e
    (c : I) (i : Fin (n + 1) → I) :
    resolutionPolynomialEval P n (resolutionParameterPolynomial P n c) * e i =
      orderedProdEval y
        (∏ r : Fin n, if i r.succ = c then 1 else rename ![0, r.succ] (P.Q c (i r.succ))) *
          e i := by
  simpa only [resolutionParameterPolynomial, apply_ite, map_one] using
    resolutionPolynomialEval_centralColorPolynomial_mul_e (P := P)
      (fun j => if j = c then 1 else P.Q c j) i

/-- Evaluation of the parameter polynomial is a polynomial family: on a larger sequence,
each tail colour is compared with the supplied `c`, independently of the first colour.
Unequal-colour factors use both the first dot and the corresponding tail dot. -/
theorem resolutionPolynomialEval_resolutionParameterPolynomial (c : I) :
    resolutionPolynomialEval P n (resolutionParameterPolynomial P n c) =
      polynomialFamilyMap P (n + 1) (fun i =>
        ∏ r : Fin n, if i r.succ = c then 1 else rename ![0, r.succ] (P.Q c (i r.succ))) := by
  simpa only [resolutionParameterPolynomial, apply_ite, map_one] using
    resolutionPolynomialEval_centralColorPolynomial (P := P) (n := n)
      (fun j => if j = c then 1 else P.Q c j)

end TauCeti.KLR.QuiverHeckeAlgebra
