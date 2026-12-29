/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.AdaptedSubmodule
import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# The monomial basis of jets at the origin

The low-degree coefficient map identifies the quotient by a power of the variable ideal
with finitely supported coefficient vectors. The basis consists of the monomials
whose total degrees are at most the jet order. For finitely many variables, every
coefficient vector indexed by these monomials is finitely supported.

The basis uses `Module.Basis.adaptedQuotient` to retain just the low-degree
monomial coordinates. For finitely many variables, its `Module.Basis.equivFun` identifies
jet classes with functions on the low-degree exponents.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- The classes of monomials of total degree at most `k` form a basis of the jet
quotient of order `k` at the origin. -/
noncomputable def jetMonomialBasis (k : ℕ) :
    Module.Basis {d : σ →₀ ℕ // d.degree ≤ k} R
      (MvPolynomial σ R ⧸ idealOfVars σ R ^ (k + 1)) :=
  ((basisMonomials σ R).adaptedQuotient (s := {d | k < d.degree})
    (N := idealOfVars σ R ^ (k + 1)) (by
      ext p
      rw [Submodule.restrictScalars_mem, mem_pow_idealOfVars_iff',
        Module.Basis.mem_span_image_iff_repr_eq_zero]
      simp only [Set.mem_ofPred, not_lt, Nat.lt_succ_iff, basisMonomials_repr_apply])).reindex
    (Equiv.subtypeEquivRight fun d ↦ show ¬ k < d.degree ↔ d.degree ≤ k from not_lt)

/-- The coordinates of a jet in the monomial basis are the low-degree coefficients. -/
@[simp]
theorem jetMonomialBasis_repr_mk (k : ℕ) (p : MvPolynomial σ R)
    (d : {d : σ →₀ ℕ // d.degree ≤ k}) :
    (jetMonomialBasis k).repr (Ideal.Quotient.mk _ p) d = p.coeff d.val := by
  simp only [← Ideal.Quotient.mk_eq_mk, jetMonomialBasis, Module.Basis.repr_reindex_apply,
    Module.Basis.adaptedQuotient_repr_mk, Equiv.subtypeEquivRight_symm_apply_coe,
    basisMonomials_repr_apply]

/-- The basis vector indexed by `d` is the class of the monomial of exponent `d`. -/
@[simp]
theorem jetMonomialBasis_apply (k : ℕ) (d : {d : σ →₀ ℕ // d.degree ≤ k}) :
    jetMonomialBasis (R := R) k d = Ideal.Quotient.mk _ (monomial d.val 1) := by
  simp only [jetMonomialBasis, Module.Basis.reindex_apply, Module.Basis.adaptedQuotient_apply,
    Ideal.Quotient.mk_eq_mk, coe_basisMonomials, Equiv.subtypeEquivRight_symm_apply_coe]

/-- Truncation keeps a jet basis monomial exactly when its degree fits the lower order. -/
@[simp↓]
theorem factorₐ_jetMonomialBasis {k l : ℕ} (hkl : k ≤ l)
    (d : {d : σ →₀ ℕ // d.degree ≤ l}) :
    Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.succ_le_succ hkl))
        (jetMonomialBasis l d) =
      if hd : d.val.degree ≤ k then jetMonomialBasis (R := R) k ⟨d.val, hd⟩ else 0 := by
  rw [jetMonomialBasis_apply, Ideal.Quotient.factorₐ_apply_mk]
  split
  · rw [jetMonomialBasis_apply]
  · rename_i hd
    classical
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_pow_idealOfVars_iff']
    intro e he
    have hne : e ≠ d.val := by
      rintro rfl
      exact hd (Nat.lt_succ_iff.mp he)
    simp [coeff_monomial, hne]

/-- For finitely many variables, the basis equivalence sends a jet class to the low-degree
coefficients of a representative. -/
@[simp high]
theorem jetMonomialBasis_equivFun_mk [Finite σ] (k : ℕ) (p : MvPolynomial σ R) :
    (jetMonomialBasis k).equivFun (Ideal.Quotient.mk _ p) = jetCoeffs k p := by
  funext d
  simp only [Module.Basis.equivFun_apply, jetMonomialBasis_repr_mk, jetCoeffs_apply]

end MvPolynomial
