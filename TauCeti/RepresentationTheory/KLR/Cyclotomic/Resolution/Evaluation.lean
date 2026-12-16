/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Composite
public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Scalars

import all TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Scalars

/-!
# Polynomial evaluation in the cyclotomic resolution

Place `Rₙ` on the last `n` of `n + 1` strands and evaluate an extra polynomial variable at
the first dot. The first dot commutes with this block, so evaluation is an algebra map even
though the coefficient algebra is noncommutative. On the summand whose first colour is `c`,
the composite of the cyclotomic resolution maps is evaluation of
`T ^ Λ(c) * resolutionParameterPolynomial P n c`.

This identifies the representative-level composite with the central polynomial used to study
injectivity of the differential. It holds over every commutative ring and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.15 and Remark 4.20(i).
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

omit [Fintype I] [DecidableEq I] in
private theorem eval_color_product (F : I → MvPolynomial (Fin 2) k) (i : Fin n → I) :
    (colorPolynomialProduct F i).eval₂ (rename Fin.succ).toRingHom (X 0) =
      ∏ r : Fin n, rename ![0, r.succ] (F (i r)) := by
  rw [colorPolynomialProduct_def, ← Polynomial.coe_eval₂RingHom, map_prod]
  apply Finset.prod_congr rfl
  intro r _
  have h : (Polynomial.eval₂AlgHom (rename (R := k) Fin.succ)
        (X 0 : MvPolynomial (Fin (n + 1)) k) (fun _ => Commute.all _ _)).comp
        (aeval ![Polynomial.X, Polynomial.C (X r)]) =
      rename ![0, r.succ] := by
    ext s
    fin_cases s <;> simp
  have hcoeff : algebraMap k (Polynomial (MvPolynomial (Fin n) k)) =
      Polynomial.C.comp C := by
    ext a
    simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, RingHom.comp_apply]
  simpa only [AlgHom.comp_apply, Polynomial.eval₂AlgHom_apply, MvPolynomial.aeval_def,
    hcoeff, Polynomial.coe_eval₂RingHom, AlgHom.toRingHom_eq_coe] using
    AlgHom.congr_fun h (F (i r))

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
  rw [resolutionPolynomialEval_map_aevalOfCommute, eval_color_product] at h'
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

/-- Right multiplication by an evaluated resolution polynomial preserves the partial
cyclotomic relations on the last `n` strands. -/
theorem mul_resolutionPolynomialEval_mem_blockCyclotomicRelations (Λ : I → ℕ)
    {x : QuiverHeckeAlgebra P (n + 1)}
    (hx : x ∈ blockCyclotomicRelations P Λ 1 n (n + 1) (by omega))
    (p : Polynomial (QuiverHeckeAlgebra P n)) :
    x * resolutionPolynomialEval P n p ∈
      blockCyclotomicRelations P Λ 1 n (n + 1) (by omega) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, mul_add] using add_mem hp hq
  | monomial d z =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, resolutionPolynomialEval_C,
      map_pow, resolutionPolynomialEval_X, ← mul_assoc]
    have hz := mul_blockMap_mem_blockCyclotomicRelations P Λ 1 n (n + 1) (by omega) hx z
    simpa only [orderedProdEval_X_pow] using
      mul_orderedProdEval_y_mem_blockCyclotomicRelations P Λ 1 n (n + 1) (by omega) hz (X 0 ^ d)

omit [Fintype I] in
/-- The resolution composite polynomial splits into its first-strand cyclotomic factor and
the parameter factors on the remaining strands. -/
private theorem resolutionCompositePolynomial_eq_first_mul_tail (Λ : I → ℕ)
    (i : Fin (n + 1) → I) :
    resolutionCompositePolynomial P Λ i = X 0 ^ Λ (i 0) *
      ∏ r : Fin n, if i r.succ = i 0 then 1 else rename ![0, r.succ] (P.Q (i 0) (i r.succ)) := by
  rw [resolutionCompositePolynomial_def, Fin.prod_univ_succ]
  simp

/-- On sequences starting in `c`, the scalar in the composite of the resolution maps is the
evaluation of the central polynomial `T ^ Λ(c) * resolutionParameterPolynomial P n c`. -/
theorem resolutionPolynomialEval_X_pow_mul_resolutionParameterPolynomial_mul_e
    (Λ : I → ℕ) (i : Fin (n + 1) → I) :
    resolutionPolynomialEval P n
        (Polynomial.X ^ Λ (i 0) * resolutionParameterPolynomial P n (i 0)) * e i =
      polynomialFamilyMap P (n + 1) (resolutionCompositePolynomial P Λ) * e i := by
  rw [map_mul, map_pow, resolutionPolynomialEval_X, mul_assoc,
    resolutionPolynomialEval_resolutionParameterPolynomial_mul_e, polynomialFamilyMap_mul_e,
    resolutionCompositePolynomial_eq_first_mul_tail, orderedProdEval_y_mul,
    orderedProdEval_X_pow, mul_assoc]

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

/-- Right multiplication by a polynomial evaluated at the first dot, with coefficients on
the last `n` strands, descends to the partial cyclotomic quotient `K₁`. -/
def resolutionPolynomialRight (p : Polynomial (QuiverHeckeAlgebra P n)) :
    Module.End (QuiverHeckeAlgebra P (n + 1))
      (BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) :=
  (blockCyclotomicRelations P Λ 1 n (n + 1) (by omega)).mapQ _
    (LinearMap.mulRight _ (resolutionPolynomialEval P n p))
    (by
      intro x hx
      rw [Submodule.mem_comap, LinearMap.mulRight_apply]
      exact mul_resolutionPolynomialEval_mem_blockCyclotomicRelations Λ hx p)

/-- The evaluated polynomial acts by right multiplication on representatives. -/
@[simp]
theorem resolutionPolynomialRight_mk (p : Polynomial (QuiverHeckeAlgebra P n))
    (x : QuiverHeckeAlgebra P (n + 1)) :
    resolutionPolynomialRight P Λ n p (mk P Λ 1 n (n + 1) (by omega) x) =
      mk P Λ 1 n (n + 1) (by omega) (x * resolutionPolynomialEval P n p) := by
  simp only [resolutionPolynomialRight, mk_def, Submodule.mkQ_apply,
    Submodule.mapQ_apply, LinearMap.mulRight_apply]

/-- The zero polynomial acts by zero. -/
@[simp]
theorem resolutionPolynomialRight_zero : resolutionPolynomialRight P Λ n 0 = 0 := by
  apply hom_ext
  intro x
  simp

/-- The constant polynomial one acts by the identity. -/
@[simp]
theorem resolutionPolynomialRight_one : resolutionPolynomialRight P Λ n 1 = 1 := by
  apply hom_ext
  intro x
  simp

/-- Addition of polynomials gives addition of the right multiplication operators. -/
@[simp]
theorem resolutionPolynomialRight_add (p q : Polynomial (QuiverHeckeAlgebra P n)) :
    resolutionPolynomialRight P Λ n (p + q) =
      resolutionPolynomialRight P Λ n p + resolutionPolynomialRight P Λ n q := by
  apply hom_ext
  intro x
  simp [mul_add]

/-- Products act in reverse order, as required for right multiplication. -/
@[simp]
theorem resolutionPolynomialRight_mul (p q : Polynomial (QuiverHeckeAlgebra P n)) :
    resolutionPolynomialRight P Λ n (p * q) =
      resolutionPolynomialRight P Λ n q * resolutionPolynomialRight P Λ n p := by
  apply hom_ext
  intro x
  simp [mul_assoc]

/-- Constants act through the existing right cyclotomic action. -/
@[simp]
theorem resolutionPolynomialRight_C (z : QuiverHeckeAlgebra P n) :
    resolutionPolynomialRight P Λ n (Polynomial.C z) =
      rightAction P Λ 1 n (n + 1) (by omega)
        (MulOpposite.op (CyclotomicQuiverHeckeAlgebra.mkAlgHom z)) := by
  apply hom_ext
  intro x
  simp

/-- The polynomial variable acts through the disjoint first-strand dot operator. -/
@[simp]
theorem resolutionPolynomialRight_X :
    resolutionPolynomialRight P Λ n Polynomial.X =
      disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0) (l := 1)
        (by omega) (.inr (by omega)) (y 0) := by
  apply hom_ext
  intro x
  simp

/-- On a class supported on a sequence starting in `c`, the resolution composite is right
multiplication by the evaluated central polynomial `T ^ Λ(c) * resolutionParameterPolynomial`.
This is the polynomial scalar form of Kang–Kashiwara Theorem 4.15. -/
theorem resolutionIntertwinerMap_resolutionDifferential_mk_mul_e
    (x : QuiverHeckeAlgebra P (n + 1)) (i : Fin (n + 1) → I) :
    resolutionIntertwinerMap P Λ n
        (resolutionDifferential P Λ n (mk P Λ 1 n (n + 1) (by omega) (x * e i))) =
      resolutionPolynomialRight P Λ n
        (Polynomial.X ^ Λ (i 0) * resolutionParameterPolynomial P n (i 0))
        (mk P Λ 1 n (n + 1) (by omega) (x * e i)) := by
  rw [resolutionIntertwinerMap_resolutionDifferential_mk, resolutionPolynomialRight_mk]
  congr 1
  have hc : Commute
      (resolutionPolynomialEval P n
        (Polynomial.X ^ Λ (i 0) * resolutionParameterPolynomial P n (i 0))) (e i) := by
    rw [map_mul, map_pow, resolutionPolynomialEval_X,
      resolutionPolynomialEval_resolutionParameterPolynomial]
    exact ((commute_y_e 0 i).pow_left _).mul_left (commute_polynomialFamilyMap_e _ i)
  rw [mul_assoc, ← (commute_polynomialFamilyMap_e _ i).eq,
    ← resolutionPolynomialEval_X_pow_mul_resolutionParameterPolynomial_mul_e, hc.eq,
    ← mul_assoc]

/-- On the whole first-colour summand `K₁ e(c, n)`, the resolution composite is the action
of the central polynomial `T ^ Λ(c) * resolutionParameterPolynomial P n c`. The projector is
placement of the one-strand idempotent `e(c)` on the first strand. -/
theorem resolutionIntertwinerMap_resolutionDifferential_mk_mul_firstColor
    (x : QuiverHeckeAlgebra P (n + 1)) (c : I) :
    resolutionIntertwinerMap P Λ n
        (resolutionDifferential P Λ n (mk P Λ 1 n (n + 1) (by omega)
          (x * blockMap P 0 1 (n + 1) (by omega) (e (fun _ => c))))) =
      resolutionPolynomialRight P Λ n
        (Polynomial.X ^ Λ c * resolutionParameterPolynomial P n c)
        (mk P Λ 1 n (n + 1) (by omega)
          (x * blockMap P 0 1 (n + 1) (by omega) (e (fun _ => c)))) := by
  simp only [blockMap_e, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi0 : i 0 = c := by
    simpa using congrFun (Finset.mem_filter.mp hi).2 0
  simpa only [hi0] using resolutionIntertwinerMap_resolutionDifferential_mk_mul_e P Λ n x i

end TauCeti.KLR.BlockCyclotomicModule
