/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.Lagrange.Solution

import TauCeti.RingTheory.Derivation.Adjugate
import TauCeti.RingTheory.Derivation.LogDeriv
import TauCeti.RingTheory.MvPowerSeries.Derivative

/-!
# The Lagrange–Good formula

Let `R` be a commutative ring and `φ = (φᵢ)` a finite family of power series over `R` in the
variables `Xⱼ`, both indexed by `σ`. The system `fᵢ = Xᵢ φᵢ(f)` has a unique solution
`f = MvPowerSeries.lagrangeSolution φ`. If the constant coefficients of the `φᵢ` are units, this
file proves Good's formula for the coefficients of every composite `H(f)`:

`[Xⁿ] H(f) = [Xⁿ] H ∏ᵢ φᵢ ^ nᵢ det (δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ)`.

The formula fails without the assumption on the constant coefficients: for one variable and
`φ = X`, which `Ring.inverse` sends to `0`, the solution is `f = 0`, and `H = 1`, `n = 1` would give
`0 = 1`.

The entries of the matrix `M` in the formula are the logarithmic derivatives of the series
`gᵢ = Xᵢ / φᵢ` along the Euler operators `Xⱼ ∂ⱼ`. These operators commute, so the Piola identity
`Matrix.sum_derivation_adjugate_eq_zero` applies to `M`. It yields `pₖ [Xᵖ] φᵖ det M = 0` for all
`p` and `k`, where the factor `pₖ` is removed by lifting `φ` to a torsion-free coefficient ring.
Hence `[Xᵖ] φᵖ det M = δ_{p, 0}`. Since `g` is the compositional inverse of `f`
(`MvPowerSeries.subst_X_mul_lagrangeSolution_of_mul_eq_one`), every `H` is `F(g)` for `F = H(f)`,
and for `F = Xᵐ` the formula is this identity with `p = n - m`.

## Main definitions

* `MvPowerSeries.lagrangeGoodMatrix φ`: the matrix `δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ`.

## Main results

* `MvPowerSeries.coeff_subst_lagrangeSolution`: the Lagrange–Good formula.
* `PowerSeries.coeff_subst_lagrangeSolution`: the formula in one variable,
  `[Xⁿ] H(f) = [Xⁿ] H φⁿ (1 - X φ' / φ)`.
* `MvPowerSeries.map_lagrangeGoodMatrix`: compatibility of the matrix with ring homomorphisms.

## References

* I. J. Good, *Generalizations to several variables of Lagrange's expansion, with applications
  to stochastic processes*, Proc. Cambridge Philos. Soc. 56 (1960), 367–380, Theorems 9 and 10,
  pp. 373–374.
* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, Wiley, 1983, Theorem 1.2.9(1),
  p. 21.

The definitions and proofs are adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), commit `8341dccc7961c058876b8a833a1184b43e45faef`, files
`COMB/LagrangeInversion/GoodMatrix.lean` and `COMB/LagrangeInversion/Multivariate.lean`.
-/

public section

open Finset

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R]

section GoodMatrix

variable [DecidableEq σ]

/-- The matrix `δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ` of the Lagrange–Good formula. The quotient is written with
`Ring.inverse`, which is the inverse of `φᵢ` if the constant coefficient of `φᵢ` is a unit, and `0`
otherwise. -/
noncomputable def lagrangeGoodMatrix (φ : σ → MvPowerSeries σ R) :
    Matrix σ σ (MvPowerSeries σ R) :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - X j * Ring.inverse (φ i) * pderiv j (φ i)

/-- The entries of the Lagrange–Good matrix. -/
theorem lagrangeGoodMatrix_apply (φ : σ → MvPowerSeries σ R) (i j : σ) :
    lagrangeGoodMatrix φ i j =
      (if i = j then 1 else 0) - X j * Ring.inverse (φ i) * pderiv j (φ i) := by
  rw [lagrangeGoodMatrix, Matrix.of_apply]

/-- For constant series the Lagrange–Good matrix is the identity matrix. -/
@[simp]
theorem lagrangeGoodMatrix_C (c : σ → R) :
    lagrangeGoodMatrix (fun i ↦ (C (c i) : MvPowerSeries σ R)) = 1 := by
  ext1 i j
  simp [lagrangeGoodMatrix_apply, Matrix.one_apply]

/-- The Lagrange–Good matrix commutes with changes of coefficient ring, for series with unit
constant coefficients. -/
theorem map_lagrangeGoodMatrix {S : Type*} [CommRing S] (g : R →+* S)
    {φ : σ → MvPowerSeries σ R} (hφ : ∀ i, IsUnit (constantCoeff (φ i))) :
    (lagrangeGoodMatrix φ).map (map g) = lagrangeGoodMatrix fun i ↦ map g (φ i) := by
  ext1 i j
  simp only [Matrix.map_apply, lagrangeGoodMatrix_apply, map_sub, map_mul, map_X, pderiv_map,
    (isUnit_iff_constantCoeff.2 (hφ i)).map_ringInverse (map g), apply_ite (map g), map_one,
    map_zero]

/-- The Lagrange–Good matrix does not change when the series `φᵢ` are multiplied by units of the
coefficient ring. -/
theorem lagrangeGoodMatrix_C_mul (u : σ → Rˣ) (φ : σ → MvPowerSeries σ R) :
    lagrangeGoodMatrix (fun i ↦ C (u i : R) * φ i) = lagrangeGoodMatrix φ := by
  ext1 i j
  have hC : IsUnit (C (u i : R) : MvPowerSeries σ R) := (u i).isUnit.map C
  simp only [lagrangeGoodMatrix_apply, Ring.inverse_mul (.inl hC), Derivation.leibniz, pderiv_C,
    smul_eq_mul, mul_zero, add_zero]
  rw [mul_assoc, mul_assoc (Ring.inverse (φ i)), Ring.inverse_mul_cancel_left _ _ hC, ← mul_assoc]

/-- The Lagrange–Good determinant has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_det_lagrangeGoodMatrix [Fintype σ] (φ : σ → MvPowerSeries σ R) :
    constantCoeff (lagrangeGoodMatrix φ).det = 1 := by
  have h : constantCoeff.mapMatrix (lagrangeGoodMatrix φ) = 1 := by
    ext i j
    simp [lagrangeGoodMatrix_apply, Matrix.one_apply, apply_ite constantCoeff]
  rw [RingHom.map_det, h, Matrix.det_one]

end GoodMatrix

/-! ### The constant term identity -/

section ConstantTerm

/-- The Euler operator `Xⱼ ∂ⱼ` as a derivation. -/
private noncomputable abbrev euler (j : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  (X j : MvPowerSeries σ R) • pderiv j

private theorem coeff_euler (j : σ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (euler j f) = n j * coeff n f := by
  rw [smul_apply, smul_eq_mul, coeff_X_mul_pderiv]

private theorem euler_comm (i j : σ) (f : MvPowerSeries σ R) :
    euler i (euler j f) = euler j (euler i f) := by
  ext n
  simp only [coeff_euler, mul_left_comm]

variable [DecidableEq σ]

/-- The entries of the Lagrange–Good matrix of a family of units are `δᵢⱼ` minus their logarithmic
derivatives along the Euler operators. -/
private theorem lagrangeGoodMatrix_units_apply (u : σ → (MvPowerSeries σ R)ˣ) (i j : σ) :
    lagrangeGoodMatrix (fun i ↦ (u i : MvPowerSeries σ R)) i j =
      (if i = j then 1 else 0) - (euler j).logDeriv (.ofMul (u i)) := by
  simp only [lagrangeGoodMatrix_apply, Ring.inverse_unit, Derivation.logDeriv_apply,
    smul_apply, smul_eq_mul]
  ring

variable [Fintype σ]

/-- The Euler derivative of `φᵖ = ∏ᵢ φᵢ ^ pᵢ` is `φᵖ (pⱼ - ∑ᵢ pᵢ Mᵢⱼ)`, for the Lagrange–Good
matrix `M`. -/
private theorem euler_prod_pow (u : σ → (MvPowerSeries σ R)ˣ) (p : σ →₀ ℕ) (j : σ) :
    euler j (∏ i, (u i : MvPowerSeries σ R) ^ p i) = (∏ i, (u i : MvPowerSeries σ R) ^ p i) *
      (p j - ∑ i, p i * lagrangeGoodMatrix (fun i ↦ (u i : MvPowerSeries σ R)) i j) := by
  have h := (euler j).val_smul_logDeriv (∏ i, u i ^ p i)
  simp only [ofMul_prod, ofMul_pow, map_sum, map_nsmul, Units.coe_prod, Units.val_pow_eq_pow_val,
    smul_eq_mul, nsmul_eq_mul] at h
  rw [← h]
  simp [lagrangeGoodMatrix_units_apply, mul_sub, sum_sub_distrib]

/-- Over any commutative ring, `pₖ [Xᵖ] φᵖ det M = 0` for the Lagrange–Good matrix `M` of a family
of units: by the Piola identity `pₖ φᵖ det M` is the sum over `j` of the series
`(pⱼ - Xⱼ ∂ⱼ) (φᵖ (adj M)ⱼₖ)`, whose coefficients of `Xᵖ` vanish. -/
private theorem natCast_mul_coeff_prod_pow_mul_det (u : σ → (MvPowerSeries σ R)ˣ) (p : σ →₀ ℕ)
    (k : σ) : (p k : R) * coeff p ((∏ i, (u i : MvPowerSeries σ R) ^ p i) *
      (lagrangeGoodMatrix fun i ↦ (u i : MvPowerSeries σ R)).det) = 0 := by
  set M := lagrangeGoodMatrix fun i ↦ (u i : MvPowerSeries σ R) with hM
  set P := ∏ i, (u i : MvPowerSeries σ R) ^ p i with hP
  have hpiola : ∑ j, euler j (M.adjugate j k) = 0 := by
    refine M.sum_derivation_adjugate_eq_zero euler (fun i j l ↦ ?_) k
    have hite (c : Prop) [Decidable c] (m : σ) :
        euler m (if c then (1 : MvPowerSeries σ R) else 0) = 0 := by split_ifs <;> simp
    rw [hM, lagrangeGoodMatrix_units_apply, lagrangeGoodMatrix_units_apply, map_sub, map_sub,
      hite, hite, Derivation.map_logDeriv_comm (euler j) (euler l) (u := u i) (euler_comm j l _)]
  have hadj (i : σ) : ∑ j, M i j * M.adjugate j k = if i = k then M.det else 0 := by
    rw [← Matrix.mul_apply, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  -- the divergence of the column `φᵖ (adj M)ⱼₖ`
  have hdiv : ∑ j, euler j (P * M.adjugate j k) =
      ∑ j, (p j : MvPowerSeries σ R) * (P * M.adjugate j k) - p k * (P * M.det) := by
    have hsum : ∑ j, M.adjugate j k * ∑ i, (p i : MvPowerSeries σ R) * M i j = p k * M.det := by
      simp_rw [mul_sum]
      rw [sum_comm]
      simp_rw [mul_left_comm _ (Nat.cast _), mul_comm (M.adjugate _ k), ← mul_sum, hadj]
      simp
    simp only [Derivation.leibniz, smul_eq_mul, sum_add_distrib, ← mul_sum, hpiola, mul_zero,
      zero_add, hP, euler_prod_pow, ← hM]
    rw [← hP, mul_left_comm (p k : MvPowerSeries σ R), ← hsum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have h := congrArg (coeff p) hdiv
  simp only [map_sum, map_sub, coeff_euler, ← nsmul_eq_mul, map_nsmul] at h ⊢
  exact sub_eq_self.1 h.symm

/-- The constant term identity in positive degrees, for series with constant coefficients `1`.
Such series lift to the torsion-free ring `ℤ[X_r : r ∈ R]`, where the factor `pₖ` of
`natCast_mul_coeff_prod_pow_mul_det` can be cancelled. -/
private theorem coeff_prod_pow_mul_det_of_constantCoeff_eq_one {φ : σ → MvPowerSeries σ R}
    (hφ : ∀ i, constantCoeff (φ i) = 1) {p : σ →₀ ℕ} (hp : p ≠ 0) :
    coeff p ((∏ i, φ i ^ p i) * (lagrangeGoodMatrix φ).det) = 0 := by
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hp
  let ev : MvPolynomial R ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) id
  let Φ : σ → MvPowerSeries σ (MvPolynomial R ℤ) := fun i e ↦
    if e = 0 then 1 else MvPolynomial.X (coeff e (φ i))
  have hΦ (i : σ) (e : σ →₀ ℕ) :
      coeff e (Φ i) = if e = 0 then 1 else MvPolynomial.X (coeff e (φ i)) := coeff_apply _ _
  have hΦ₀ (i : σ) : constantCoeff (Φ i) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hΦ, ite_eq_left rfl]
  have hmap (i : σ) : map ev (Φ i) = φ i := by
    ext e
    rw [coeff_map, hΦ]
    split_ifs with he
    · rw [he, map_one, coeff_zero_eq_constantCoeff_apply, hφ]
    · simp [ev]
  have hu (i : σ) : IsUnit (constantCoeff (Φ i)) := (hΦ₀ i).symm ▸ isUnit_one
  have h := natCast_mul_coeff_prod_pow_mul_det
    (fun i ↦ (isUnit_iff_constantCoeff.2 (hu i)).unit) p k
  simp only [IsUnit.unit_spec] at h
  have h' := congrArg ev ((mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hk))
  rw [← coeff_map, map_mul, map_prod, RingHom.map_det, RingHom.mapMatrix_apply,
    map_lagrangeGoodMatrix ev hu, map_zero] at h'
  simpa only [map_pow, hmap] using h'

/-- **The constant term identity** `[Xᵖ] φᵖ det (δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ) = δ_{p, 0}`. -/
private theorem coeff_prod_pow_mul_det (u : σ → (MvPowerSeries σ R)ˣ) (p : σ →₀ ℕ) :
    coeff p ((∏ i, (u i : MvPowerSeries σ R) ^ p i) *
      (lagrangeGoodMatrix fun i ↦ (u i : MvPowerSeries σ R)).det) = if p = 0 then 1 else 0 := by
  split_ifs with hp
  · simp [hp]
  -- divide each `φᵢ` by its constant coefficient `cᵢ`
  let c : σ → Rˣ := fun i ↦ Units.map (constantCoeff (σ := σ) (R := R)).toMonoidHom (u i)
  have h := coeff_prod_pow_mul_det_of_constantCoeff_eq_one
    (φ := fun i ↦ C (↑(c i)⁻¹ : R) * (u i : MvPowerSeries σ R)) (fun i ↦ by
      rw [map_mul, constantCoeff_C]
      exact (c i).inv_mul) hp
  simp_rw [lagrangeGoodMatrix_C_mul (fun i ↦ (c i)⁻¹), mul_pow, prod_mul_distrib, ← map_pow,
    ← map_prod, mul_assoc, coeff_C_mul] at h
  exact ((IsUnit.prod_univ_iff.2 fun i ↦ (c i)⁻¹.isUnit.pow _).mul_right_eq_zero).1 h

end ConstantTerm

/-! ### The Lagrange–Good formula -/

section Good

/-- **Change of variables.** For `gᵢ = Xᵢ / φᵢ` and every power series `F`,
`[Xⁿ] F(g) φⁿ det (δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ) = [Xⁿ] F`. For `F = Xᵐ` this is the constant term
identity for the exponent `n - m`. -/
private theorem coeff_subst_X_mul_inv_mul [Fintype σ] [DecidableEq σ]
    (u : σ → (MvPowerSeries σ R)ˣ) (F : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (F.subst (fun i ↦ X i * (↑(u i)⁻¹ : MvPowerSeries σ R)) *
      ((∏ i, (u i : MvPowerSeries σ R) ^ n i) *
        (lagrangeGoodMatrix fun i ↦ (u i : MvPowerSeries σ R)).det)) = coeff n F := by
  set g : σ → MvPowerSeries σ R := fun i ↦ X i * (↑(u i)⁻¹ : MvPowerSeries σ R) with hg
  set W := (∏ i, (u i : MvPowerSeries σ R) ^ n i) *
    (lagrangeGoodMatrix fun i ↦ (u i : MvPowerSeries σ R)).det with hW
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero fun i ↦ by simp [hg]
  have hgd (d : σ →₀ ℕ) : (d.prod fun i e ↦ g i ^ e) =
      monomial d 1 * ∏ i, (↑(u i)⁻¹ : MvPowerSeries σ R) ^ d i := by
    rw [monomial_one_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
      Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, ← prod_mul_distrib]
    simp only [hg, mul_pow]
  -- the case `F = Xᵈ`
  have hmon {d : σ →₀ ℕ} (hd : d ≤ n) :
      coeff n ((d.prod fun i e ↦ g i ^ e) * W) = if d = n then 1 else 0 := by
    have hpow : (∏ i, (↑(u i)⁻¹ : MvPowerSeries σ R) ^ d i) * ∏ i, (u i : MvPowerSeries σ R) ^ n i =
        ∏ i, (u i : MvPowerSeries σ R) ^ (n - d) i := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [Finsupp.tsub_apply, ← Nat.add_sub_of_le (hd i), pow_add, ← mul_assoc, ← mul_pow,
        Units.inv_mul, one_pow, one_mul, Nat.add_sub_cancel_left]
    rw [hgd, hW, mul_assoc, coeff_monomial_mul, ite_eq_left hd, one_mul, ← mul_assoc, hpow,
      coeff_prod_pow_mul_det]
    exact if_congr (tsub_eq_zero_iff_le.trans ⟨hd.antisymm, fun h ↦ h.ge⟩) rfl rfl
  -- only the monomials `Xᵈ` of `F` with `d ≤ n` contribute
  have hF {e : σ →₀ ℕ} (he : e ≤ n) : coeff e (F.subst g) =
      ∑ d ∈ Iic n, coeff d F * coeff e (d.prod fun i e ↦ g i ^ e) := by
    rw [coeff_subst hgs]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Function.mem_support, hgd, coeff_monomial_mul] at hd
    rw [coe_Iic, Set.mem_Iic]
    by_contra h
    exact hd (by rw [ite_eq_right fun hde ↦ h (hde.trans he), smul_zero])
  calc coeff n (F.subst g * W)
      = ∑ d ∈ Iic n, coeff d F * coeff n ((d.prod fun i e ↦ g i ^ e) * W) := by
        simp_rw [coeff_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x hx ↦ ?_
        rw [hF (mem_antidiagonal.1 hx ▸ le_self_add), sum_mul]
        simp_rw [mul_assoc]
    _ = ∑ d ∈ Iic n, if d = n then coeff d F else 0 :=
        sum_congr rfl fun d hd ↦ by rw [hmon (mem_Iic.1 hd), mul_ite, mul_one, mul_zero]
    _ = coeff n F := by simp

/-- **The Lagrange–Good formula** (Goulden–Jackson, Theorem 1.2.9(1); Good, Theorems 9 and 10), over
a commutative ring. Let `φᵢ` be power series in the finitely many variables `Xⱼ` whose constant
coefficients are units, and let `f` be the solution of `fᵢ = Xᵢ φᵢ(f)`. Then for every power
series `H` and every multi-index `n`,
`[Xⁿ] H(f) = [Xⁿ] H ∏ᵢ φᵢ ^ nᵢ det (δᵢⱼ - (Xⱼ / φᵢ) ∂φᵢ/∂Xⱼ)`. -/
theorem coeff_subst_lagrangeSolution [Fintype σ] [DecidableEq σ] {φ : σ → MvPowerSeries σ R}
    (hφ : ∀ i, IsUnit (constantCoeff (φ i))) (H : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (H.subst (lagrangeSolution φ)) =
      coeff n (H * (∏ i, φ i ^ n i) * (lagrangeGoodMatrix φ).det) := by
  lift φ to σ → (MvPowerSeries σ R)ˣ using fun i ↦ isUnit_iff_constantCoeff.2 (hφ i)
  have hg : HasSubst fun i ↦ X i * (↑(φ i)⁻¹ : MvPowerSeries σ R) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp
  rw [← coeff_subst_X_mul_inv_mul φ (H.subst _), subst_comp_subst_apply (.lagrangeSolution _) hg,
    funext (subst_X_mul_lagrangeSolution_of_mul_eq_one fun i ↦ (φ i).mul_inv), subst_self, id,
    mul_assoc]

end Good

end MvPowerSeries

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- **The Lagrange–Good formula in one variable**: if the constant coefficient of `φ` is a unit
and `f = X φ(f)`, then `[Xⁿ] H(f) = [Xⁿ] H φⁿ (1 - X φ' / φ)` for every power series `H` and
every `n`. -/
theorem coeff_subst_lagrangeSolution {φ : R⟦X⟧} (hφ : IsUnit (constantCoeff φ)) (H : R⟦X⟧)
    (n : ℕ) : coeff n (H.subst (lagrangeSolution φ)) =
      coeff n (H * φ ^ n * (1 - X * Ring.inverse φ * d⁄dX φ)) := by
  have h := MvPowerSeries.coeff_subst_lagrangeSolution (φ := fun _ : Unit ↦ φ) (fun _ ↦ hφ) H
    (Finsupp.single () n)
  have hf : MvPowerSeries.lagrangeSolution (fun _ : Unit ↦ φ) = fun _ ↦ lagrangeSolution φ :=
    funext fun i ↦ MvPowerSeries.lagrangeSolution_unit _ i
  rw [hf, Fintype.prod_unique, Matrix.det_unique, MvPowerSeries.lagrangeGoodMatrix_apply,
    ite_eq_left rfl, Finsupp.single_eq_same] at h
  -- `R⟦X⟧` is `MvPowerSeries Unit R`, with its variable, coefficients and derivative
  rw [subst_def, X_apply, derivative]
  exact h

end PowerSeries
