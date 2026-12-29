/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.QuotientSpan
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# The monomial basis of jets at the origin

The low-degree coefficient map identifies the quotient by a power of the variable ideal
with finitely supported coefficient vectors. The basis consists of the monomials
whose total degrees are at most the jet order. For finitely many variables, every
coefficient vector indexed by these monomials is finitely supported.

The basis uses `Module.Basis.quotientSpanImage` to retain just the low-degree
monomial coordinates. The finite-variable equivalence specializes `Ideal.jetQuotientEquiv`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

section Finite

variable [Finite σ]

/-- Jets at the origin are identified with their coefficients in degrees at most `k`. -/
noncomputable def jetCoeffsEquiv (k : ℕ) :
    (MvPolynomial σ R ⧸ idealOfVars σ R ^ (k + 1)) ≃ₗ[R]
      ({d : σ →₀ ℕ // d.degree ≤ k} → R) := by
  let e := Ideal.jetQuotientEquiv (⊥ : Ideal (MvPolynomial σ R)) (0 : σ → R) k
  let f := Submodule.quotEquivOfEqBot _ (Ideal.jetImage_bot (0 : σ → R) k)
  have h : (idealOfVars σ R ^ (k + 1)).restrictScalars R =
      (((⊥ : Ideal (MvPolynomial σ R)).map (taylor (0 : σ → R)) ⊔
        idealOfVars σ R ^ (k + 1)).restrictScalars R) := by simp
  exact (Submodule.quotEquivOfEq _ _ h).trans (e.trans f)

/-- The jet coefficient equivalence sends a class to the low-degree coefficients of a
representative. -/
@[simp]
theorem jetCoeffsEquiv_mk (k : ℕ) (p : MvPolynomial σ R) :
    jetCoeffsEquiv k (Ideal.Quotient.mk _ p) = jetCoeffs k p := by
  unfold jetCoeffsEquiv
  -- The equivalence is constructed on the underlying module quotient, so use its constructor
  -- to apply the linear quotient lemmas.
  change (_ ≪≫ₗ _ : _ ≃ₗ[R] ({d : σ →₀ ℕ // d.degree ≤ k} → R))
    (Submodule.Quotient.mk (p := (idealOfVars σ R ^ (k + 1)).restrictScalars R) p) = _
  simp only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    Ideal.jetQuotientEquiv_mk, Submodule.quotEquivOfEqBot_apply_mk]

end Finite

/-- The classes of monomials of total degree at most `k` form a basis of the jet
quotient of order `k` at the origin. -/
noncomputable def jetMonomialBasis (k : ℕ) :
    Module.Basis {d : σ →₀ ℕ // d.degree ≤ k} R
      (MvPolynomial σ R ⧸ idealOfVars σ R ^ (k + 1)) :=
  (((basisMonomials σ R).quotientSpanImage {d | k < d.degree}).map
    (Submodule.quotEquivOfEqRestrictScalars _ (idealOfVars σ R ^ (k + 1)) <| by
      ext p
      rw [Module.Basis.mem_span_image_iff_repr_eq_zero, Submodule.restrictScalars_mem,
        mem_pow_idealOfVars_iff']
      simp only [Set.mem_ofPred, not_lt, Nat.lt_succ_iff]
      rfl)).reindex
    (Equiv.subtypeEquivRight fun d ↦ show ¬ k < d.degree ↔ d.degree ≤ k from not_lt)

/-- The coordinates of a jet in the monomial basis are the low-degree coefficients. -/
@[simp]
theorem jetMonomialBasis_repr_mk (k : ℕ) (p : MvPolynomial σ R)
    (d : {d : σ →₀ ℕ // d.degree ≤ k}) :
    (jetMonomialBasis k).repr (Ideal.Quotient.mk _ p) d = p.coeff d.val := by
  simp only [← Ideal.Quotient.mk_eq_mk, jetMonomialBasis, Module.Basis.repr_reindex_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply, Submodule.quotEquivOfEqRestrictScalars_symm_mk,
    Module.Basis.quotientSpanImage_repr_mk, Equiv.subtypeEquivRight_symm_apply_coe]
  rfl

/-- The basis vector indexed by `d` is the class of the monomial of exponent `d`. -/
@[simp]
theorem jetMonomialBasis_apply (k : ℕ) (d : {d : σ →₀ ℕ // d.degree ≤ k}) :
    jetMonomialBasis (R := R) k d = Ideal.Quotient.mk _ (monomial d.val 1) := by
  rw [jetMonomialBasis, Module.Basis.reindex_apply, Module.Basis.map_apply,
    Module.Basis.quotientSpanImage_apply, Submodule.quotEquivOfEqRestrictScalars_mk]
  simp only [← Ideal.Quotient.mk_eq_mk, coe_basisMonomials, Equiv.subtypeEquivRight_symm_apply_coe]

end MvPolynomial
