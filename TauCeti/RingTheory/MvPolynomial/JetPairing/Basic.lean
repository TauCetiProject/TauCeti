/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import TauCeti.RingTheory.MvPolynomial.DiagonalPairing
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Data.Finsupp.Factorial
import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# The jet pairing of polynomials with formal power series

A polynomial acts as a constant-coefficient differential operator. Its pairing with a
formal power series is the constant term after applying that operator. In monomial
coordinates the pairing weights each coefficient by its multi-index factorial. On two
polynomials it is the monomial-diagonal pairing with these weights, hence symmetric.

The adjoint of multiplication by a variable is the corresponding formal partial
derivative. When the multi-index factorials are units, every linear functional on
polynomials is represented by a unique formal power series via this pairing.

Conversely, a form on polynomials, linear or semilinear in its first argument, for which
multiplication by each variable is adjoint to the corresponding partial derivative on both
sides is determined by its value at `(1, 1)`: if that value is `0`, the form vanishes
(`MvPolynomial.eq_zero_of_X_mul_adjoint_pderiv`). This is how a pairing is identified with the
Fischer pairing `(p, q) ↦ (conj p)(∂) q (0)`.

## References

The pairing and its basic identities adapt `New.jet` and related lemmas in ShortProof
(`src/Lib/GLn/SchurModule/Basic.lean` in <https://github.com/lsernau/grh-lean>,
Apache 2.0, Copyright 2026 Anthropic, PBC).
ShortProof is Claude’s Lean rewriting of Levent Alpöge’s proof, published by Anthropic.
`MvPolynomial.eq_zero_of_X_mul_adjoint_pderiv` is adapted from the private lemma
`MvPolynomial.sesqForm_apply_eq_zero_of_mul_X_eq_pderiv` of the same source
(`src/Lib/Weil/Fock/PolynomialVectors.lean`), stated there for sesquilinear forms over `ℂ`.
-/

public section

namespace MvPolynomial

open scoped BigOperators
open Finsupp

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- Pairing a polynomial with a formal power series by applying the corresponding
constant-coefficient differential operator and taking the constant term. -/
noncomputable def jetPairing : MvPolynomial σ R →ₗ[R] MvPowerSeries σ R →ₗ[R] R :=
  (basisMonomials σ R).constr R fun d ↦
    (d.prod fun _ n ↦ (n.factorial : R)) • MvPowerSeries.coeff d

private theorem jetPairing_basisMonomials (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    jetPairing (basisMonomials σ R d) f =
      (d.prod fun _ n ↦ (n.factorial : R)) * MvPowerSeries.coeff d f := by
  simp only [jetPairing, Module.Basis.constr_basis, LinearMap.smul_apply, smul_eq_mul]

/-- A monomial tests the coefficient at its exponent, weighted by the multi-index factorial. -/
@[simp]
theorem jetPairing_monomial (d : σ →₀ ℕ) (a : R) (f : MvPowerSeries σ R) :
    jetPairing (monomial d a) f =
      a * (d.prod fun _ n ↦ (n.factorial : R)) * MvPowerSeries.coeff d f := by
  have hmon : monomial d a = a • basisMonomials σ R d := by
    simp [coe_basisMonomials, smul_monomial]
  simp only [hmon, map_smul, LinearMap.smul_apply, jetPairing_basisMonomials, smul_eq_mul,
    mul_assoc]

/-- A constant polynomial tests the constant term. -/
@[simp]
theorem jetPairing_C (a : R) (f : MvPowerSeries σ R) :
    jetPairing (C a) f = a * MvPowerSeries.constantCoeff f := by
  rw [← monomial_zero', jetPairing_monomial]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- The unit polynomial tests the constant term. -/
@[simp]
theorem jetPairing_one (f : MvPowerSeries σ R) :
    jetPairing 1 f = MvPowerSeries.constantCoeff f := by
  simpa only [C_1, one_mul] using jetPairing_C 1 f

/-- A variable tests the coefficient of its degree-one monomial. -/
@[simp]
theorem jetPairing_X (i : σ) (f : MvPowerSeries σ R) :
    jetPairing (X i) f = MvPowerSeries.coeff (Finsupp.single i 1) f := by
  simp [X]

/-- The jet pairing in coefficient coordinates. -/
theorem jetPairing_eq_sum (p : MvPolynomial σ R) (f : MvPowerSeries σ R) :
    jetPairing p f =
      ∑ d ∈ p.support, p.coeff d * (d.prod fun _ n ↦ (n.factorial : R)) *
        MvPowerSeries.coeff d f := by
  have hrepr : (basisMonomials σ R).repr p = p.coeff :=
    Finsupp.ext fun d ↦ basisMonomials_repr_apply p d
  rw [jetPairing, Module.Basis.constr_apply, hrepr]
  simp only [Finsupp.sum, finsupp_support_eq_support, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_assoc]

/-- The jet pairing can be computed over any finite set containing the first polynomial's
support. -/
theorem jetPairing_eq_sum_of_support_subset (p : MvPolynomial σ R) (q : MvPowerSeries σ R)
    {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    jetPairing p q =
      ∑ d ∈ s, p.coeff d * (d.prod fun _ k ↦ (k.factorial : R)) * MvPowerSeries.coeff d q := by
  rw [jetPairing_eq_sum]
  exact Finset.sum_subset hs fun d _ hd ↦ by simp [notMem_support_iff.mp hd]

/-- On polynomials, the jet pairing is the monomial-diagonal pairing with factorial weights. -/
theorem jetPairing_eq_monomialDiagonalPairing (p q : MvPolynomial σ R) :
    jetPairing p (q : MvPowerSeries σ R) =
      monomialDiagonalPairing (fun d ↦ d.prod fun _ n ↦ (n.factorial : R)) p q := by
  simp only [jetPairing_eq_sum, monomialDiagonalPairing_apply, Finsupp.sum,
    finsupp_support_eq_support, coeff_coe, mul_assoc]

/-- Restricting the two arguments of the jet pairing to polynomials gives a symmetric pairing. -/
theorem jetPairing_comm (p q : MvPolynomial σ R) :
    jetPairing p (q : MvPowerSeries σ R) = jetPairing q (p : MvPowerSeries σ R) := by
  rw [jetPairing_eq_monomialDiagonalPairing, jetPairing_eq_monomialDiagonalPairing]
  exact monomialDiagonalPairing_comm _ p q

/-- Multiplying a polynomial by a variable is adjoint to differentiating the series. -/
theorem jetPairing_mul_X (p : MvPolynomial σ R) (f : MvPowerSeries σ R) (i : σ) :
    jetPairing (p * X i) f = jetPairing p (MvPowerSeries.pderiv i f) := by
  classical
  rw [jetPairing_eq_sum, jetPairing_eq_sum, support_mul_X, Finset.sum_map]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [addRightEmbedding_apply, coeff_mul_X, MvPowerSeries.coeff_pderiv,
    Finsupp.prod_factorial_add_single]
  ring

/-- The jet pairing commutes with a change of coefficients. -/
theorem map_jetPairing {S : Type*} [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial σ R) (f : MvPowerSeries σ R) :
    φ (jetPairing p f) = jetPairing (map φ p) (MvPowerSeries.map φ f) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a => simp [map_finsuppProd, MvPowerSeries.coeff_map]
  | add p q hp hq => simp [hp, hq]

/-- When all the multi-index factorials are units, formal series represent the algebraic dual
of the polynomial module via the jet pairing. The representing series is obtained by dividing
the functional's values on monomials by their multi-index factorials. -/
noncomputable def jetPairingDualEquiv
    (h : ∀ d : σ →₀ ℕ, IsUnit (d.prod fun _ n ↦ (n.factorial : R))) :
    MvPowerSeries σ R ≃ₗ[R] (MvPolynomial σ R →ₗ[R] R) :=
  (LinearEquiv.piCongrRight fun d ↦ LinearEquiv.smulOfUnit (M := R) (h d).unit).trans
    ((basisMonomials σ R).constr R)

/-- Evaluating the functional represented by a series is the jet pairing. -/
@[simp]
theorem jetPairingDualEquiv_apply
    (h : ∀ d : σ →₀ ℕ, IsUnit (d.prod fun _ n ↦ (n.factorial : R)))
    (f : MvPowerSeries σ R) (p : MvPolynomial σ R) :
    jetPairingDualEquiv h f p = jetPairing p f := by
  have heq : jetPairingDualEquiv h f = jetPairing.flip f := by
    apply (basisMonomials σ R).ext
    intro d
    rw [LinearMap.flip_apply, jetPairing_basisMonomials, MvPowerSeries.coeff_apply,
      jetPairingDualEquiv]
    -- The equivalence rewrites use the coefficient-function type underlying MvPowerSeries.
    erw [LinearEquiv.trans_apply, Module.Basis.constr_basis, LinearEquiv.piCongrRight_apply]
    rw [LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_def,
      smul_eq_mul, (h d).unit_spec]
  exact LinearMap.congr_fun heq p

/-- The series representing a functional has its monomial values divided by the factorials. -/
@[simp]
theorem coeff_jetPairingDualEquiv_symm
    (h : ∀ d : σ →₀ ℕ, IsUnit (d.prod fun _ n ↦ (n.factorial : R)))
    (L : MvPolynomial σ R →ₗ[R] R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d ((jetPairingDualEquiv h).symm L) =
      ↑(h d).unit⁻¹ * L (monomial d 1) := by
  rw [MvPowerSeries.coeff_apply, jetPairingDualEquiv]
  -- The equivalence rewrites use the coefficient-function type underlying MvPowerSeries.
  erw [LinearEquiv.symm_trans_apply, LinearEquiv.piCongrRight_symm,
    LinearEquiv.piCongrRight_apply]
  rw [LinearEquiv.smulOfUnit_symm_apply, smul_eq_mul, Module.Basis.constr_symm_apply,
    coe_basisMonomials]

end CommSemiring

section Adjoint

variable {M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {τ : R →+* R}

/-- A form `B` on polynomials, semilinear in its first argument, for which multiplication by
`X j` is adjoint to `∂_j` on both sides, `B (X j * p) q = B p (∂_j q)` and
`B p (X j * q) = B (∂_j p) q`, vanishes if `B 1 1 = 0`. -/
theorem eq_zero_of_X_mul_adjoint_pderiv {B : MvPolynomial σ R →ₛₗ[τ] MvPolynomial σ R →ₗ[R] M}
    (h_one : B 1 1 = 0) (h_left : ∀ j p q, B (X j * p) q = B p (pderiv j q))
    (h_right : ∀ j p q, B p (X j * q) = B (pderiv j p) q) : B = 0 := by
  -- First `B p 1 = 0` by induction on `p`, then `B p q = 0` by induction on `q`.
  have h_one_right (p : MvPolynomial σ R) : B p 1 = 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [C_eq_smul_one, h_one]
    | add p p' hp hp' => simp [hp, hp']
    | mul_X p j _ => simp [mul_comm p, h_left]
  refine LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ ?_
  induction q using MvPolynomial.induction_on generalizing p with
  | C a => simp [C_eq_smul_one, h_one_right]
  | add q q' hq hq' => simp [hq, hq']
  | mul_X q j hq => simp [mul_comm q, h_right, hq]

end Adjoint

section Ordered

/-- Over a commutative linearly ordered ring, the jet self-pairing of any polynomial is
nonnegative. -/
theorem jetPairing_self_nonneg [CommRing R] [LinearOrder R] [IsOrderedRing R]
    (p : MvPolynomial σ R) :
    0 ≤ jetPairing p (p : MvPowerSeries σ R) := by
  rw [jetPairing_eq_sum]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [MvPolynomial.coeff_coe, mul_right_comm]
  exact mul_nonneg (mul_self_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Over a commutative linearly ordered strict ordered ring, the jet self-pairing of any nonzero
polynomial is strictly positive. -/
theorem jetPairing_self_pos [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    0 < jetPairing p (p : MvPowerSeries σ R) := by
  rw [jetPairing_eq_sum]
  refine Finset.sum_pos (fun d hd ↦ ?_) (MvPolynomial.support_nonempty.mpr hp)
  rw [MvPolynomial.coeff_coe, mul_right_comm]
  exact mul_pos (mul_self_pos.mpr (MvPolynomial.mem_support_iff.mp hd))
    (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Over a commutative partially ordered ring, the jet pairing of two monomials with `±1`
coefficients is at most `(α.degree)!`. -/
theorem jetPairing_monomial_monomial_le [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (α β : σ →₀ ℕ) (ε ε' : ℤˣ) :
    jetPairing (monomial α ((ε : ℤ) : R))
      ((monomial β ((ε' : ℤ) : R) : MvPolynomial σ R) : MvPowerSeries σ R) ≤
      (α.degree.factorial : R) := by
  classical
  rw [jetPairing_monomial, MvPolynomial.coeff_coe, mul_right_comm]
  have hfac : (α.prod fun _ k ↦ (k.factorial : R)) ≤ (α.degree.factorial : R) := by
    rw [← Nat.cast_finsuppProd]
    exact Nat.mono_cast (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.prod_factorial_dvd_factorial_sum α.support α))
  have hcoeff : ((ε : ℤ) : R) * (monomial β ((ε' : ℤ) : R)).coeff α ≤ 1 := by
    rw [MvPolynomial.coeff_monomial]
    by_cases hα : β = α
    · simp only [hα, ↓reduceIte, ← Int.cast_mul, ← Units.val_mul]
      rcases Int.units_eq_one_or (ε * ε') with h | h <;> simp [h, neg_le_self zero_le_one]
    · simp [Ne.symm hα]
  have hnn : 0 ≤ (α.prod fun _ k ↦ (k.factorial : R)) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hcoeff hnn).trans (by simpa only [one_mul] using hfac)

end Ordered

end MvPolynomial
