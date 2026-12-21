/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.RelativeTrace
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.Ideal.Operations

/-!
# Variable powers and the Grassmannian ideal

The relative trace of `X₀^(n + m)` over the symmetric polynomials in `n + 1` variables
is the complete symmetric polynomial `h_m`. Consequently the coefficients of
`X₀^(n + 1 + m)` in either the variable power basis or the full Artin monomial basis
generate exactly the Grassmannian ideal `(h_(m+1), …, h_(m+n+1))`.
The calculation uses `symmetricVariableTrace`, its trace-dual basis, and the one-row
case of `diagramSchurPoly_mul_alternant`.

This coefficient calculation identifies the commutative relations produced by a
cyclotomic power relation in a nilHecke matrix presentation. All statements hold over
arbitrary commutative coefficient rings, including rings with zero divisors.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, §3
  (the one-row bialternant formula).
* A. D. Lauda, *An introduction to diagrammatic algebra and categorified quantum sl₂*,
  §5.4 (cyclotomic nilHecke algebras and Grassmannian cohomology).
-/

public section

noncomputable section

open MvPolynomial Finset

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Inserting a first-variable power above the descending staircase and symmetrizing
produces a complete homogeneous symmetric polynomial. -/
theorem symmetrizer_X_zero_pow_add_mul_prod_X_succ_pow (m : ℕ) :
    symmetrizer (n + 1) R
      (X 0 ^ (n + m) * ∏ j : Fin n, X j.succ ^ (n - (j.val + 1))) =
      hsymm (Fin (n + 1)) R m := by
  let μ := YoungDiagram.rect 1 m
  have hμ : μ.colLen 0 ≤ 1 := by
    simp only [μ, YoungDiagram.colLen_rect]
    split_ifs <;> omega
  have hschur := diagramSchurPoly_mul_alternant (R := R) (n + 1) μ (by omega)
  rw [diagramSchurPoly_eq_hsymm_of_colLen_le_one hμ] at hschur
  simp only [μ, YoungDiagram.card_rect, one_mul] at hschur
  rw [symmetrizer_eq_iff]
  have hp : (X 0 : MvPolynomial (Fin (n + 1)) R) ^ (n + m) *
      ∏ j : Fin n, X j.succ ^ (n - (j.val + 1)) =
      monomial (Finsupp.equivFunOnFinite.symm
        (fun j : Fin (n + 1) => μ.betaNumber (n + 1) j)) 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ]
    have hzero : μ.betaNumber (n + 1) 0 = n + m := by
      simp only [μ, YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rect,
        Nat.zero_lt_one, ite_true, Nat.sub_zero]
      omega
    have hsucc (j : Fin n) : μ.betaNumber (n + 1) j.succ = n - (j.val + 1) := by
      simp only [μ, YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rect, Fin.val_succ]
      split_ifs <;> omega
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.val_zero, hzero, hsucc, map_one, one_mul]
  rw [hp, antisymmetrization_monomial]
  have hrev (j : Fin (n + 1)) : (Fin.rev j).val = n + 1 - 1 - j := by
    rw [Fin.val_rev]
    omega
  rw [mul_comm]
  simpa only [Finsupp.coe_equivFunOnFinite_symm, map_one, one_mul, hrev] using hschur

/-- The relative trace of any power at or above the top power-basis exponent is a
complete homogeneous symmetric polynomial. -/
@[simp]
theorem symmetricVariableTrace_zero_gen_pow_add (m : ℕ) :
    symmetricVariableTrace R (0 : Fin (n + 1))
        ((symmetricVariablePowerBasis R (0 : Fin (n + 1))).gen ^ (n + m)) =
      symmetricHsymm (Fin (n + 1)) R m := by
  apply Subtype.ext
  rw [coe_symmetricVariableTrace_zero_eq_symmetrizer_mul_prod_X_succ_pow]
  simpa only [Subalgebra.coe_pow, coe_symmetricVariablePowerBasis_gen,
    coe_symmetricHsymm] using
    symmetrizer_X_zero_pow_add_mul_prod_X_succ_pow (R := R) (n := n) m

private theorem symmetricVariableTrace_zero_gen_pow_mul_gen_pow (m j : ℕ) :
    symmetricVariableTrace R (0 : Fin (n + 1))
        ((symmetricVariablePowerBasis R (0 : Fin (n + 1))).gen ^ (n + 1 + m) *
          (symmetricVariablePowerBasis R (0 : Fin (n + 1))).gen ^ j) =
      symmetricHsymm (Fin (n + 1)) R (m + j + 1) := by
  have hindex : n + 1 + m + j = n + (m + j + 1) := by omega
  rw [← pow_add, hindex, symmetricVariableTrace_zero_gen_pow_add]

/-- Pairing a high variable power with an arbitrary element expresses its relative trace
as a linear combination of consecutive complete symmetric polynomials. -/
theorem symmetricVariableTrace_zero_gen_pow_mul (m : ℕ)
    (b : Algebra.adjoin (symmetricSubalgebra (Fin (n + 1)) R)
      {(X 0 : MvPolynomial (Fin (n + 1)) R)}) :
    symmetricVariableTrace R (0 : Fin (n + 1))
        ((symmetricVariablePowerBasis R (0 : Fin (n + 1))).gen ^ (n + 1 + m) * b) =
      ∑ j : Fin (n + 1), (symmetricVariableBasis R 0).repr b j *
        symmetricHsymm (Fin (n + 1)) R (m + j + 1) := by
  conv_lhs => rw [← (symmetricVariableBasis R (0 : Fin (n + 1))).sum_repr b]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    symmetricVariableBasis_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [symmetricVariableTrace_zero_gen_pow_mul_gen_pow]

/-- The coefficients of a cyclotomic variable power lie in an ideal precisely when
that ideal contains the Grassmannian relations. -/
theorem symmetricVariableBasis_repr_gen_pow_mem_iff (m : ℕ)
    (J : Ideal (symmetricSubalgebra (Fin (n + 1)) R)) :
    (∀ i : Fin (n + 1), (symmetricVariableBasis R 0).repr
      ((symmetricVariablePowerBasis R (0 : Fin (n + 1))).gen ^ (n + 1 + m)) i ∈ J) ↔
      grassmannianIdeal (n + 1) m R ≤ J := by
  let B := symmetricVariableBasis R (0 : Fin (n + 1))
  let x := (symmetricVariablePowerBasis R (0 : Fin (n + 1))).gen
  let t := symmetricVariableTrace R (0 : Fin (n + 1))
  constructor
  · intro hc
    rw [grassmannianIdeal_le_iff]
    intro j
    have ht : t (x ^ (n + 1 + m) * x ^ (j : ℕ)) ∈ J := by
      exact (t.comp (LinearMap.mulRight _ (x ^ (j : ℕ)))).apply_mem_of_mem_smul_top
        (B.mem_smul_top_iff.mpr hc)
    simpa only [t, x, symmetricVariableTrace_zero_gen_pow_mul_gen_pow] using ht
  · intro hJ i
    rw [← symmetricVariableTrace_symmetricVariableDualBasis_mul,
      mul_comm, symmetricVariableTrace_zero_gen_pow_mul]
    exact J.sum_mem fun j _ => J.mul_mem_left _
      (hJ (symmetricHsymm_mem_grassmannianIdeal (by omega)))

/-- The ideal generated by the variable power's coordinates is exactly
`(h_(m+1), …, h_(m+n+1))`, over any commutative coefficient ring. -/
theorem span_symmetricVariableBasis_repr_gen_pow_eq_grassmannianIdeal (m : ℕ) :
    Ideal.span (Set.range fun i : Fin (n + 1) => (symmetricVariableBasis R 0).repr
      ((symmetricVariablePowerBasis R (0 : Fin (n + 1))).gen ^ (n + 1 + m)) i) =
      grassmannianIdeal (n + 1) m R := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.range_subset_iff]
    exact (symmetricVariableBasis_repr_gen_pow_mem_iff m _).mpr le_rfl
  · exact (symmetricVariableBasis_repr_gen_pow_mem_iff m _).mp
      (fun i => Ideal.subset_span (Set.mem_range_self i))

/-- The same Grassmannian containment criterion holds for coordinates in the full Artin
monomial basis of the polynomial ring, rather than only the variable power basis. -/
theorem artinMonomialBasis_repr_X_zero_pow_mem_iff (m : ℕ)
    (J : Ideal (symmetricSubalgebra (Fin (n + 1)) R)) :
    (∀ i : ArtinExponent (n + 1), (artinMonomialBasis R (n + 1)).repr
      ((X 0 : MvPolynomial (Fin (n + 1)) R) ^ (n + 1 + m)) i ∈ J) ↔
      grassmannianIdeal (n + 1) m R ≤ J := by
  let B := artinMonomialBasis R (n + 1)
  let x := (symmetricVariablePowerBasis R (0 : Fin (n + 1))).gen
  constructor
  · intro hc
    rw [grassmannianIdeal_le_iff]
    intro j
    let L := (symmetrizerLinear (n + 1) R).comp
      (LinearMap.mulRight (symmetricSubalgebra (Fin (n + 1)) R)
        ((X 0 : MvPolynomial (Fin (n + 1)) R) ^ (j : ℕ) *
          ∏ k : Fin n, X k.succ ^ (n - (k.val + 1))))
    have hL : L (X 0 ^ (n + 1 + m)) =
        symmetricHsymm (Fin (n + 1)) R (m + j + 1) := by
      apply Subtype.ext
      simp only [L, LinearMap.comp_apply, LinearMap.mulRight_apply, coe_symmetrizerLinear]
      rw [← mul_assoc]
      have ht := congrArg Subtype.val
        (symmetricVariableTrace_zero_gen_pow_mul_gen_pow (R := R) (n := n) m j)
      simpa only [coe_symmetricVariableTrace_zero_eq_symmetrizer_mul_prod_X_succ_pow,
        Subalgebra.coe_mul, Subalgebra.coe_pow, coe_symmetricVariablePowerBasis_gen] using ht
    rw [← hL]
    exact L.apply_mem_of_mem_smul_top (B.mem_smul_top_iff.mpr hc)
  · intro hJ i
    let L := ((B.coord i).comp
      (Algebra.adjoin (symmetricSubalgebra (Fin (n + 1)) R)
        {(X 0 : MvPolynomial (Fin (n + 1)) R)}).val.toLinearMap)
    have hc := (symmetricVariableBasis_repr_gen_pow_mem_iff m J).mpr hJ
    have hL : L (x ^ (n + 1 + m)) ∈ J :=
      L.apply_mem_of_mem_smul_top
        ((symmetricVariableBasis R (0 : Fin (n + 1))).mem_smul_top_iff.mpr hc)
    simpa only [L, x, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Module.Basis.coord_apply, Subalgebra.val_apply, Subalgebra.coe_pow,
      coe_symmetricVariablePowerBasis_gen] using hL

/-- The Artin coordinates of the cyclotomic variable power generate the Grassmannian
ideal. This is the coefficient ideal of the power relation in a polynomial matrix model. -/
theorem span_artinMonomialBasis_repr_X_zero_pow_eq_grassmannianIdeal (m : ℕ) :
    Ideal.span (Set.range fun i : ArtinExponent (n + 1) =>
      (artinMonomialBasis R (n + 1)).repr
        ((X 0 : MvPolynomial (Fin (n + 1)) R) ^ (n + 1 + m)) i) =
      grassmannianIdeal (n + 1) m R := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.range_subset_iff]
    exact (artinMonomialBasis_repr_X_zero_pow_mem_iff m _).mpr le_rfl
  · exact (artinMonomialBasis_repr_X_zero_pow_mem_iff m _).mp
      (fun i => Ideal.subset_span (Set.mem_range_self i))

end TauCeti
