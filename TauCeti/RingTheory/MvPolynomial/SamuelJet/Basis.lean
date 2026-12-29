/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Basic

/-!
# The monomial basis of jets at the origin

The low-degree coefficient map identifies the quotient by a power of the variable ideal
with the finite module of coefficient vectors. The basis consists of the monomials
whose total degrees are at most the jet order.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [Finite σ] [CommRing R]

/-- Jets at the origin are identified with their coefficients in degrees at most `k`. -/
noncomputable def jetCoeffsEquiv (k : ℕ) :
    (MvPolynomial σ R ⧸ idealOfVars σ R ^ (k + 1)) ≃ₗ[R]
      ({d : σ →₀ ℕ // d.degree ≤ k} → R) :=
  (Submodule.quotEquivOfEq ((idealOfVars σ R ^ (k + 1)).restrictScalars R)
    (LinearMap.ker (jetCoeffs k)) (Submodule.ext fun p ↦
      (LinearMap.mem_ker.trans (jetCoeffs_eq_zero_iff k p)).symm)).trans
      ((jetCoeffs (σ := σ) (R := R) k).quotKerEquivOfSurjective (jetCoeffs_surjective k))

/-- The jet coefficient equivalence sends a class to the low-degree coefficients of a
representative. -/
@[simp]
theorem jetCoeffsEquiv_mk (k : ℕ) (p : MvPolynomial σ R) :
    jetCoeffsEquiv k (Ideal.Quotient.mk _ p) = jetCoeffs k p := by
  unfold jetCoeffsEquiv
  -- The equivalence is constructed on the underlying module quotient, so use its constructor
  -- to apply the linear quotient lemmas.
  change (_ ≪≫ₗ _)
    (Submodule.Quotient.mk (p := (idealOfVars σ R ^ (k + 1)).restrictScalars R) p) = _
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The classes of monomials of total degree at most `k` form a basis of the jet
quotient of order `k` at the origin. -/
noncomputable def jetMonomialBasis (k : ℕ) :
    Module.Basis {d : σ →₀ ℕ // d.degree ≤ k} R
      (MvPolynomial σ R ⧸ idealOfVars σ R ^ (k + 1)) :=
  Module.Basis.ofEquivFun (jetCoeffsEquiv k)

/-- The coordinates of a jet in the monomial basis are the low-degree coefficients. -/
@[simp]
theorem jetMonomialBasis_repr_mk (k : ℕ) (p : MvPolynomial σ R)
    (d : {d : σ →₀ ℕ // d.degree ≤ k}) :
    (jetMonomialBasis k).repr (Ideal.Quotient.mk _ p) d = p.coeff d.val := by
  rw [jetMonomialBasis, Module.Basis.ofEquivFun_repr_apply, jetCoeffsEquiv_mk, jetCoeffs_apply]

/-- The basis vector indexed by `d` is the class of the monomial of exponent `d`. -/
@[simp]
theorem jetMonomialBasis_apply (k : ℕ) (d : {d : σ →₀ ℕ // d.degree ≤ k}) :
    jetMonomialBasis (R := R) k d = Ideal.Quotient.mk _ (monomial d.val 1) := by
  classical
  apply (jetMonomialBasis (R := R) k).repr.injective
  ext e
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  simp [coeff_monomial,
    ← Subtype.ext_iff, eq_comm]

end MvPolynomial
