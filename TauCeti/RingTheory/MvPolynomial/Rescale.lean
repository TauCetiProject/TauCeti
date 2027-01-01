/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Rename

/-!
# Rescaling the variables of a multivariate polynomial

For `a : σ → R`, `MvPolynomial.rescale a` is the `R`-algebra endomorphism of `MvPolynomial σ R`
sending each variable `X i` to `a i * X i`. It multiplies the coefficient of the monomial `X^n`
by `∏ i, a i ^ n i`, so supports can only shrink, and it is the polynomial counterpart of
Mathlib's `MvPowerSeries.rescale`. When every `a i` is a unit, rescaling by `a` is an algebra
automorphism with inverse the rescaling by the inverses, `MvPolynomial.rescaleEquiv`; then
contracting an ideal along `rescale a` is the same as extending it along the inverse rescaling.

Such diagonal changes of variables relate algebra maps `X i ↦ f i` and `X i ↦ a i * f i`
(`MvPolynomial.aeval_rescale`), for instance a presentation of a subalgebra by generators to the
presentation by rescaled generators.

For a nonempty family of variables, an algebra map taking every `a * X i * X j` to
`b * X i * X j` exists exactly when `b = a * r ^ 2` for some `r`. For unit coefficients,
an automorphism does this exactly when the coefficients have the same square class.
This criterion compares polynomial presentations of the quadric cone.

## Main declarations

* `MvPolynomial.rescale`: the endomorphism `X i ↦ a i * X i`.
* `MvPolynomial.coeff_rescale`: the coefficient of `X^n` is multiplied by `∏ i, a i ^ n i`.
* `MvPolynomial.aeval_rescale`: evaluating a rescaled polynomial at `x` is evaluating it at
  `a i • x i`.
* `MvPolynomial.IsHomogeneous.rescale_const`: rescaling every variable by the same `a` multiplies a
  homogeneous polynomial of degree `n` by `a ^ n`.
* `MvPolynomial.pderiv_rescale`: the chain rule for a rescaling.
* `MvPolynomial.rescale_mul`: rescalings compose multiplicatively.
* `MvPolynomial.rescale_rename`: rescaling commutes with renaming the variables.
* `MvPolynomial.rename_killCompl`, `MvPolynomial.rename_castSucc_aeval_snoc_zero`: discarding the
  variables outside the range of an injective renaming, for instance the last of `n + 1` variables,
  is rescaling them by `0`.
* `MvPolynomial.eval_rescale_rename_map_rescale`: evaluating a polynomial after rescaling, a change
  of coefficients along a ring isomorphism, renaming and rescaling again.
* `MvPolynomial.map_rescale`: rescaling commutes with a change of coefficients, which is applied to
  the scaling factors.
* `MvPolynomial.rescaleEquiv`: for units `u`, rescaling by `u` as an algebra automorphism, with
  inverse `MvPolynomial.rescaleEquiv u⁻¹`.
* `MvPolynomial.comap_rescale`, `MvPolynomial.comap_mapAlgHom_rescale`: contraction along the
  rescaling by `a` (and its coefficientwise lift to polynomials) is extension along the rescaling
  by an inverse family `b`.
* `TauCeti.exists_algHom_C_mul_X_mul_X_iff` characterizes changes of the common coefficient
  of quadratic coordinates by algebra maps.
* `Units.exists_algEquiv_C_mul_X_mul_X_iff` gives the square class criterion for automorphisms.
-/

public section

open scoped Polynomial

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The `R`-algebra endomorphism of `MvPolynomial σ R` rescaling the variables, `X i ↦ a i * X i`.
It sends `p(X)` to `p(a X)`. -/
noncomputable def rescale (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ C (a i) * X i

theorem rescale_eq_aeval (a : σ → R) : rescale a = aeval fun i ↦ C (a i) * X i :=
  (rfl)

@[simp]
theorem rescale_X (a : σ → R) (i : σ) : rescale a (X i) = C (a i) * X i :=
  aeval_X _ _

/-- Evaluating a rescaled polynomial at `x` is evaluating the polynomial at `a i • x i`. -/
theorem aeval_rescale {S : Type*} [CommSemiring S] [Algebra R S] (a : σ → R) (x : σ → S)
    (p : MvPolynomial σ R) : aeval x (rescale a p) = aeval (fun i ↦ a i • x i) p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  simp [Algebra.smul_def]

/-- Rescaling the monomial `r X^n` multiplies its coefficient by `∏ i, a i ^ n i`. -/
@[simp]
theorem rescale_monomial (a : σ → R) (n : σ →₀ ℕ) (r : R) :
    rescale a (monomial n r) = monomial n ((n.prod fun i k ↦ a i ^ k) * r) := by
  simp only [rescale_eq_aeval, monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod,
    map_prod, map_pow, aeval_X, mul_pow, Finset.prod_mul_distrib]
  ring

/-- Rescaling multiplies the coefficient of `X^n` by `∏ i, a i ^ n i`. -/
@[simp]
theorem coeff_rescale (a : σ → R) (p : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (rescale a p).coeff n = (n.prod fun i k ↦ a i ^ k) * p.coeff n := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    classical
    rw [rescale_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => simp [hp, hq, mul_add]

theorem support_rescale_subset (a : σ → R) (p : MvPolynomial σ R) :
    (rescale a p).support ⊆ p.support := by
  intro n hn
  rw [mem_support_iff, coeff_rescale] at hn
  exact mem_support_iff.2 (right_ne_zero_of_mul hn)

/-- Rescaling every variable by `a` multiplies a homogeneous polynomial of degree `n` by `a ^ n`. -/
theorem IsHomogeneous.rescale_const {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (a : R) : rescale (fun _ ↦ a) p = a ^ n • p := by
  have h : (fun i ↦ C a * X i : σ → MvPolynomial σ R) = a • X :=
    _root_.funext fun i ↦ (smul_eq_C_mul (X i) a).symm
  rw [rescale_eq_aeval, h, hp.aeval_smul, aeval_X_left_apply]

/-- **The chain rule for a rescaling**: `∂/∂Xⱼ (p(a X)) = aⱼ · (∂p/∂Xⱼ)(a X)`. -/
@[simp]
theorem pderiv_rescale (a : σ → R) (j : σ) (p : MvPolynomial σ R) :
    pderiv j (rescale a p) = C (a j) * rescale a (pderiv j p) := by
  classical
  rw [rescale_eq_aeval, pderiv_aeval_of_vars_subset _ _ (Finset.subset_insert j p.vars),
    Finset.sum_eq_single_of_mem j (Finset.mem_insert_self j _) fun i _ hij ↦ by
      rw [pderiv_C_mul, pderiv_X_of_ne hij, mul_zero, mul_zero],
    pderiv_C_mul, pderiv_X_self, mul_one, mul_comm]

@[simp]
theorem rescale_one : rescale (1 : σ → R) = AlgHom.id R (MvPolynomial σ R) :=
  algHom_ext fun i ↦ by simp

theorem rescale_rescale (a b : σ → R) (p : MvPolynomial σ R) :
    rescale b (rescale a p) = rescale (a * b) p := by
  ext n
  simp only [coeff_rescale, Pi.mul_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
  ring

theorem rescale_mul (a b : σ → R) : rescale (a * b) = (rescale b).comp (rescale a) :=
  AlgHom.ext fun p ↦ (rescale_rescale a b p).symm

/-- Evaluating a rescaled polynomial at `x` is evaluating the polynomial at `a i * x i`. -/
theorem eval_rescale (a : σ → R) (x : σ → R) (p : MvPolynomial σ R) :
    eval x (rescale a p) = eval (fun i ↦ a i * x i) p := by
  simpa only [aeval_eq_eval, smul_eq_mul] using aeval_rescale a x p

/-- Evaluating a polynomial obtained from `p` by rescaling by `c`, mapping the coefficients along a
ring isomorphism `φ`, renaming by `f` and rescaling by `t` at `ζ` is `φ` of `p` evaluated at
`i ↦ c i * φ⁻¹ (t (f i) * ζ (f i))`. -/
theorem eval_rescale_rename_map_rescale {S τ : Type*} [CommSemiring S] (φ : R ≃+* S)
    (f : σ → τ) (c : σ → R) (t ζ : τ → S) (p : MvPolynomial σ R) :
    eval ζ (rescale t (rename f (map (φ : R →+* S) (rescale c p)))) =
      φ (eval (fun i ↦ c i * φ.symm (t (f i) * ζ (f i))) p) := by
  have hg : (fun j ↦ t j * ζ j) ∘ f =
      (φ : R →+* S) ∘ fun i ↦ φ.symm (t (f i) * ζ (f i)) := by
    funext i
    simp
  rw [eval_rescale, eval_rename, hg, ← map_eval, eval_rescale, RingHom.coe_coe]

/-- Rescaling commutes with renaming: rescaling `rename e p` by `a` is renaming the rescaling of
`p` by `a ∘ e`. -/
theorem rescale_rename {τ : Type*} (e : σ → τ) (a : τ → R) (p : MvPolynomial σ R) :
    rescale a (rename e p) = rename e (rescale (a ∘ e) p) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  exact DFunLike.congr_fun (algHom_ext fun i ↦ by simp) p

/-- Discarding the variables outside the range of an injective renaming, and renaming back, is
rescaling these variables by `0`. -/
theorem rename_killCompl {τ : Type*} {f : τ → σ} (hf : Function.Injective f)
    [DecidablePred (· ∈ Set.range f)] (p : MvPolynomial σ R) :
    rename f (killCompl hf p) = rescale (fun i ↦ if i ∈ Set.range f then 1 else 0) p := by
  rw [← AlgHom.comp_apply]
  refine DFunLike.congr_fun (algHom_ext fun i ↦ ?_) p
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    simp
  · simp [killCompl_X_of_notMem_range hf hi, hi]

/-- Setting the last of `n + 1` variables to `0`, and regarding the result as a polynomial in all of
them, is rescaling the last variable by `0`. -/
theorem rename_castSucc_aeval_snoc_zero {n : ℕ} (p : MvPolynomial (Fin (n + 1)) R) :
    rename Fin.castSucc (aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0) p) =
      rescale (fun i ↦ if i = Fin.last n then 0 else 1) p := by
  classical
  rw [aeval_snoc_X_zero_eq_killCompl, rename_killCompl]
  congr 2
  ext i
  induction i using Fin.lastCases <;> simp

/-- Rescaling commutes with a change of coefficients `φ`: applying `φ` to the coefficients of the
rescaling of `p` by `a` is rescaling `map φ p` by the images `φ (a i)`. -/
theorem map_rescale {S : Type*} [CommSemiring S] (φ : R →+* S) (a : σ → R)
    (p : MvPolynomial σ R) : map φ (rescale a p) = rescale (fun i ↦ φ (a i)) (map φ p) := by
  ext n
  simp [coeff_map, Finsupp.prod]

/-- Rescaling by `a` and then by `b` is the identity when `a i * b i = 1` for every `i`. -/
theorem rescale_rescale_of_mul_eq_one {a b : σ → R} (h : ∀ i, a i * b i = 1)
    (p : MvPolynomial σ R) : rescale b (rescale a p) = p := by
  have hab : a * b = 1 := funext fun i ↦ by rw [Pi.mul_apply, Pi.one_apply, h]
  rw [rescale_rescale, hab, rescale_one, AlgHom.id_apply]

/-- Rescaling by a family of units is an algebra automorphism, whose inverse rescales by the
inverse units. -/
noncomputable def rescaleEquiv (u : σ → Rˣ) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (rescale fun i ↦ (u i : R)) (rescale fun i ↦ ((u i)⁻¹ : Rˣ))
    (AlgHom.ext <| rescale_rescale_of_mul_eq_one fun i ↦ (u i).inv_mul)
    (AlgHom.ext <| rescale_rescale_of_mul_eq_one fun i ↦ (u i).mul_inv)

@[simp]
theorem rescaleEquiv_apply (u : σ → Rˣ) (p : MvPolynomial σ R) :
    rescaleEquiv u p = rescale (fun i ↦ (u i : R)) p :=
  (rfl)

@[simp]
theorem toAlgHom_rescaleEquiv (u : σ → Rˣ) :
    (rescaleEquiv u : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) = rescale fun i ↦ (u i : R) :=
  (rfl)

@[simp]
theorem rescaleEquiv_symm (u : σ → Rˣ) :
    (rescaleEquiv u).symm = rescaleEquiv (R := R) u⁻¹ :=
  (rfl)

/-- If `a i * b i = 1` for every `i`, then the contraction of an ideal along the rescaling by `a`
is its extension along the rescaling by `b`. -/
theorem comap_rescale {a b : σ → R} (h : ∀ i, a i * b i = 1) (I : Ideal (MvPolynomial σ R)) :
    I.comap (rescale a) = I.map (rescale b : MvPolynomial σ R →+* MvPolynomial σ R) := by
  have h' (i : σ) : b i * a i = 1 := by rw [mul_comm, h]
  exact le_antisymm (Ideal.comap_le_map_of_inverse _ _ _ (rescale_rescale_of_mul_eq_one h))
    (Ideal.map_le_comap_of_inverse _ _ _ (rescale_rescale_of_mul_eq_one h'))

/-- If `a i * b i = 1` for every `i`, then contracting an ideal of `(MvPolynomial σ R)[X]` along
the coefficientwise rescaling by `a` equals extending it along the coefficientwise rescaling by
`b`. -/
theorem comap_mapAlgHom_rescale {a b : σ → R} (h : ∀ i, a i * b i = 1)
    (I : Ideal (MvPolynomial σ R)[X]) :
    I.comap (Polynomial.mapAlgHom (rescale a)) =
      I.map (Polynomial.mapAlgHom (rescale b) :
        (MvPolynomial σ R)[X] →+* (MvPolynomial σ R)[X]) := by
  have hinv {a' b' : σ → R} (hab : ∀ i, a' i * b' i = 1) (p : (MvPolynomial σ R)[X]) :
      Polynomial.mapAlgHom (rescale b') (Polynomial.mapAlgHom (rescale a') p) = p := by
    ext n
    simp [rescale_rescale_of_mul_eq_one hab]
  exact le_antisymm (Ideal.comap_le_map_of_inverse _ _ _ (hinv h))
    (Ideal.map_le_comap_of_inverse _ _ _ (hinv fun i ↦ by rw [mul_comm, h]))

end MvPolynomial

/-! ## Changing quadratic coordinates by a square factor -/

open MvPolynomial

variable {σ R : Type*}

private theorem rescale_C_mul_X_mul_X [CommSemiring R] (a r : R) (i j : σ) :
    rescale (fun _ ↦ r) (C a * X i * X j) = C (a * r ^ 2) * X i * X j := by
  simp only [map_mul, algHom_C, rescale_X, pow_two, algebraMap_eq]
  simp only [mul_left_comm, mul_comm]

variable [Nonempty σ]

/-- An algebra map taking each quadratic coordinate `a * X i * X j` to the
corresponding coordinate with coefficient `b` exists exactly when `b = a * r ^ 2` for some `r`. -/
theorem TauCeti.exists_algHom_C_mul_X_mul_X_iff [CommSemiring R] (a b : R) :
    (∃ f : MvPolynomial σ R →ₐ[R] MvPolynomial σ R, ∀ i j : σ,
      f (C a * X i * X j) = C b * X i * X j) ↔ ∃ r : R, b = a * r ^ 2 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨i⟩ := ‹Nonempty σ›
    refine ⟨eval (fun _ ↦ 1) (f (X i)), ?_⟩
    simpa [map_mul, algHom_C, pow_two, mul_assoc] using
      congrArg (eval (fun _ ↦ 1)) (hf i i).symm
  · rintro ⟨r, rfl⟩
    exact ⟨rescale (fun _ ↦ r), rescale_C_mul_X_mul_X a r⟩

/-- For unit coefficients a change of quadratic coordinates exists precisely within
one square class. Uniform rescaling realizes the change by an automorphism. -/
theorem Units.exists_algEquiv_C_mul_X_mul_X_iff [CommSemiring R] (a b : Rˣ) :
    (∃ e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R, ∀ i j : σ,
      e (C (a : R) * X i * X j) = C (b : R) * X i * X j) ↔
      ∃ r : Rˣ, b = a * r ^ 2 := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨r, hr⟩ := (TauCeti.exists_algHom_C_mul_X_mul_X_iff (σ := σ) (a : R) b).mp
      ⟨e.toAlgHom, he⟩
    have hu : IsUnit r := by
      simpa only [hr, Units.isUnit_units_mul, isUnit_pow_iff two_ne_zero] using b.isUnit
    refine ⟨hu.unit, Units.ext ?_⟩
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec] using hr
  · rintro ⟨r, rfl⟩
    refine ⟨rescaleEquiv (fun _ ↦ r), fun i j ↦ ?_⟩
    rw [rescaleEquiv_apply, Units.val_mul, Units.val_pow_eq_pow_val]
    exact rescale_C_mul_X_mul_X (a : R) (r : R) i j
