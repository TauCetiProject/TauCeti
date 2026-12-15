/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Factors
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.RingTheory.AdjoinRoot.Separable
import Mathlib.Tactic.LinearCombination

/-!
# Primary factors of polynomial quotients

For a separable polynomial `p` over a commutative ring, Taylor expansion at its tautological
root identifies the quotient by `p ^ n` with the truncated polynomial algebra over the quotient
by `p`. For irreducible `p` over a field the latter quotient is the residue field.
Applying this to the Chinese remainder decomposition keeps the multiplicities of all factors,
including in positive characteristic. This is the affine part of the decomposition of the
reduction of a cubic ring.
-/

public section

noncomputable section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {p : R[X]}

private theorem taylor_root_coeff_zero (q : R[X]) :
    (taylor (root p) (q.map (algebraMap R _))).coeff 0 = mk p q := by
  rw [taylor_coeff_zero, eval_map_algebraMap, aeval_eq]

/-- At the tautological root, the linear coefficient of the Taylor expansion of a
separable polynomial is a unit. Thus the expansion has a simple factor `X`. -/
theorem exists_taylor_eq_X_mul_of_separable (hs : p.Separable) :
    ∃ u : (AdjoinRoot p)[X],
      taylor (root p) (p.map (algebraMap R _)) = X * u ∧ IsCoprime X u := by
  have h : X ∣ taylor (root p) (p.map (algebraMap R _)) := by
    rw [X_dvd_iff, taylor_root_coeff_zero, mk_self]
  obtain ⟨u, hu⟩ := h
  refine ⟨u, hu, ?_⟩
  have hunit : IsUnit (u.eval 0) := by
    rw [← coeff_zero_eq_eval_zero, ← coeff_X_mul, ← hu]
    rw [taylor_coeff_one, derivative_map, eval_map_algebraMap, aeval_eq]
    exact separable_iff_isUnit_mk_derivative.mp hs
  simpa using (isCoprime_X_sub_C_iff_isUnit_eval u).mpr hunit

/-- Vanishing of the first `n` Taylor coefficients at the tautological root detects
divisibility by the `n`th power of a separable polynomial. -/
theorem X_pow_dvd_taylor_root_iff (hs : p.Separable) (n : ℕ) (q : R[X]) :
    X ^ n ∣ taylor (root p) (q.map (algebraMap R _)) ↔ p ^ n ∣ q := by
  obtain ⟨u, hu, hcop⟩ := exists_taylor_eq_X_mul_of_separable hs
  refine ⟨?_, ?_⟩
  · induction n generalizing q with
    | zero => simp
    | succ n ih =>
      intro h
      have h₀ : p ∣ q := by
        simpa only [X_dvd_iff, taylor_root_coeff_zero, mk_eq_zero] using
          (dvd_pow_self X n.succ_ne_zero).trans h
      obtain ⟨r, rfl⟩ := h₀
      rw [pow_succ']
      refine mul_dvd_mul_left p (ih r (hcop.pow_left.dvd_of_dvd_mul_left ?_))
      obtain ⟨s, he⟩ := h
      rw [Polynomial.map_mul, taylor_mul, hu, pow_succ', mul_assoc, mul_assoc] at he
      exact ⟨s, isRegular_X.left he⟩
  · rintro ⟨r, rfl⟩
    rw [Polynomial.map_mul, Polynomial.map_pow, taylor_mul, taylor_pow, hu, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

-- Lift the constant coefficient first. Multiplication by p then reduces lifting the
-- remaining coefficients to one fewer term since the cofactor of X is invertible mod X^n.
/-- Any prescribed list of `n` Taylor coefficients in the quotient by a separable polynomial
can be realized at its tautological root by a polynomial over the base ring. -/
theorem exists_X_pow_dvd_sub_taylor_root (hs : p.Separable) (n : ℕ) (r : (AdjoinRoot p)[X]) :
    ∃ q : R[X], X ^ n ∣ r - taylor (root p) (q.map (algebraMap R _)) := by
  induction n generalizing r with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, hcop⟩ := exists_taylor_eq_X_mul_of_separable hs
    obtain ⟨a, b, hab⟩ := hcop.pow_left (m := n)
    obtain ⟨q, hq⟩ := mk_surjective (r.coeff 0)
    have h : X ∣ r - taylor (root p) (q.map (algebraMap R _)) := by
      rw [X_dvd_iff, coeff_sub, taylor_root_coeff_zero, hq, sub_self]
    obtain ⟨v, hv⟩ := h
    obtain ⟨w, k, hk⟩ := ih (b * v)
    refine ⟨q + p * w, a * v + u * k, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, map_add, taylor_mul, hu, pow_succ']
    linear_combination hv + X * u * hk - X * v * hab

private theorem eval₂_root_add_of_root_eq_mk_taylor (n : ℕ) (q : R[X]) :
    q.eval₂ (Algebra.ofId R (AdjoinRoot (X ^ n : (AdjoinRoot p)[X])))
      (root _ + of _ (root p)) =
      mk (X ^ n) (taylor (root p) (q.map (algebraMap R _))) := by
  rw [Algebra.toRingHom_ofId, ← Polynomial.aeval_def]
  rw [← aeval_eq, taylor_apply, aeval_comp, aeval_map_algebraMap, map_add, aeval_X,
    aeval_C, algebraMap_eq]

private def powToTruncated (p : R[X]) (n : ℕ) :
    AdjoinRoot (p ^ n) →ₐ[R] AdjoinRoot (X ^ n : (AdjoinRoot p)[X]) :=
  liftAlgHom (p ^ n) (Algebra.ofId R _) (root (X ^ n) + of _ (root p)) (by
    rw [eval₂_root_add_of_root_eq_mk_taylor, mk_eq_zero, Polynomial.map_pow, taylor_pow]
    exact pow_dvd_pow_of_dvd (by rw [X_dvd_iff, taylor_root_coeff_zero, mk_self]) n)

private theorem powToTruncated_mk (n : ℕ) (q : R[X]) :
    powToTruncated p n (mk _ q) = mk (X ^ n) (taylor (root p) (q.map (algebraMap R _))) := by
  rw [powToTruncated, liftAlgHom_mk, eval₂_root_add_of_root_eq_mk_taylor]

private theorem powToTruncated_bijective (hs : p.Separable) (n : ℕ) :
    Function.Bijective (powToTruncated p n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro z
    induction z using AdjoinRoot.induction_on with
    | ih q =>
      rw [powToTruncated_mk, mk_eq_zero, mk_eq_zero]
      exact (X_pow_dvd_taylor_root_iff hs n q).mp
  · intro z
    obtain ⟨r, rfl⟩ := mk_surjective z
    obtain ⟨q, hq⟩ := exists_X_pow_dvd_sub_taylor_root hs n r
    exact ⟨mk _ q, (powToTruncated_mk n q).trans (mk_eq_mk.mpr hq).symm⟩

/-- Taylor expansion modulo degree `n` at the tautological root of a separable polynomial.
In particular, for `p` irreducible over a field this is a truncated polynomial algebra
over its residue field. -/
def powEquivTruncated (hs : p.Separable) (n : ℕ) :
    AdjoinRoot (p ^ n) ≃ₐ[R] AdjoinRoot (X ^ n : (AdjoinRoot p)[X]) :=
  AlgEquiv.ofBijective (powToTruncated p n) (powToTruncated_bijective hs n)

/-- A polynomial representative maps to its Taylor expansion modulo `X ^ n`. -/
theorem powEquivTruncated_mk_eq_mk_taylor (hs : p.Separable) (n : ℕ) (q : R[X]) :
    powEquivTruncated hs n (mk _ q) = mk (X ^ n) (taylor (root p) (q.map (algebraMap R _))) :=
  (AlgEquiv.ofBijective_apply _ (powToTruncated_bijective hs n) _).trans (powToTruncated_mk n q)

@[simp]
theorem powEquivTruncated_mk (hs : p.Separable) (n : ℕ) (q : R[X]) :
    powEquivTruncated hs n (mk _ q) =
      aeval (root (X ^ n : (AdjoinRoot p)[X]) + of _ (root p)) q := by
  rw [powEquivTruncated_mk_eq_mk_taylor, ← eval₂_root_add_of_root_eq_mk_taylor,
    Algebra.toRingHom_ofId, Polynomial.aeval_def]

variable {K : Type*} [Field K] {f : K[X]}

/-- Primary decomposition of a nonzero polynomial quotient. Each factor in this
decomposition retains its full multiplicity. -/
def equivPiFactorPowers (hf : f ≠ 0) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) → AdjoinRoot ((p : K[X]) ^ multiplicity (p : K[X]) f)) :=
  letI : Fintype f.Factors := @Fintype.ofFinite _ (Factors.finite hf)
  equivPiOfPairwiseCoprime (fun _ _ h ↦ (Factors.isCoprime h).pow)
    Factors.associated_prod_pow_multiplicity.symm

@[simp]
theorem equivPiFactorPowers_mk (hf : f ≠ 0) (q : K[X]) (p : f.Factors) :
    equivPiFactorPowers hf (mk f q) p = mk ((p : K[X]) ^ multiplicity (p : K[X]) f) q := by
  let : Fintype f.Factors := @Fintype.ofFinite _ (Factors.finite hf)
  exact equivPiOfPairwiseCoprime_mk (fun _ _ h ↦ (Factors.isCoprime h).pow)
    Factors.associated_prod_pow_multiplicity.symm q p

/-- For separable irreducible factors the primary algebras are truncated polynomial
algebras over their respective residue fields. The exponents need not be prime to the
characteristic. -/
def equivPiTruncated (hf : f ≠ 0) (hs : ∀ p : f.Factors, (p : K[X]).Separable) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) →
      AdjoinRoot (X ^ multiplicity (p : K[X]) f : (AdjoinRoot (p : K[X]))[X])) :=
  (equivPiFactorPowers hf).trans (AlgEquiv.piCongrRight fun p ↦ powEquivTruncated (hs p) _)

@[simp]
theorem equivPiTruncated_mk (hf : f ≠ 0) (hs : ∀ p : f.Factors, (p : K[X]).Separable)
    (q : K[X]) (p : f.Factors) :
    equivPiTruncated hf hs (mk f q) p =
      aeval (root (X ^ multiplicity (p : K[X]) f : (AdjoinRoot (p : K[X]))[X]) +
        of _ (root (p : K[X]))) q := by
  simp [equivPiTruncated]

end AdjoinRoot
