/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HookContent
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega
import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum

/-!
# The stable principal specialization

The principal specialization of a symmetric function `x` in `d` variables is the polynomial
`x(1, q, …, q^(d-1))`. As `d` grows, these polynomials agree in ever higher degrees: setting the
last variable `q^d` to zero changes only the coefficients of `q^k` with `k ≥ d`. Their limit is
the **stable principal specialization** `ps_q(x) = x(1, q, q², …)`, a formal power series in `q`.
It is an algebra homomorphism from the symmetric functions to `R⟦q⟧`, over every commutative
semiring `R`.

Over every commutative semiring, the values on the generators satisfy the recursions

* `ps_q(h_(r+1)) = ps_q(h_r) + q^(r+1) ps_q(h_(r+1))`,
* `ps_q(e_(r+1)) = q^(r+1) ps_q(e_(r+1)) + q^r ps_q(e_r)`,
* `ps_q(p_r) = 1 + q^r ps_q(p_r)` for `r ≥ 1`.

Over a commutative ring, solving them gives the values

* `ps_q(h_r) · ∏_(i=1)^r (1 - q^i) = 1`,
* `ps_q(e_r) · ∏_(i=1)^r (1 - q^i) = q^(r(r-1)/2)`, where `r(r-1)/2` is written `r.choose 2`,
* `ps_q(p_r) · (1 - q^r) = 1` for `r ≥ 1`,
* `ps_q(s_λ) · ∏_(u ∈ λ) (1 - q^(h(u))) = q^(n(λ))` for every Young diagram `λ`, where `h(u)` is
  the hook length of the cell `u` and `n(λ) = ∑_((i, j) ∈ λ) i`.

The last is the limit of the hook-content formula
`TauCeti.aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength` in `d` variables: once the
`q`-integers are multiplied out, its right side differs from `q^(n(λ))` by factors
`1 - q^(d + j - i)`, which change no coefficient of `q^k` with `k + ℓ(λ) ≤ d`, where `ℓ(λ)` is the
number of rows of `λ`.

The first of these characterizes `ps_q`: it is the only algebra homomorphism from the symmetric
functions to `R⟦q⟧` with these values on the `h_r`, since the `h_r` generate.

## Main definitions

* `TauCeti.SymmetricFunction.stablePrincipalSpecialization R`: the algebra homomorphism `ps_q`
  from the symmetric functions over `R` to `R⟦q⟧`.

## Main results

* `TauCeti.SymmetricFunction.coeff_stablePrincipalSpecialization`: for `k < d`, the coefficient of
  `q^k` in `ps_q(x)` is the coefficient of `q^k` in `x(1, q, …, q^(d-1))`.
* `TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stableHsymm_succ`,
  `TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stableEsymm_succ`,
  `TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stablePsum_eq`: the recursions for
  the values on `h_r`, `e_r` and `p_r`, over any commutative semiring.
* `TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stableHsymm_mul_prod`,
  `TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stableEsymm_mul_prod`,
  `TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stablePsum_mul`: the values on
  `h_r`, `e_r` and `p_r`, over a commutative ring.
* `TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stableSchur_mul_prod`: the value on
  the Schur function `s_λ`, `ps_q(s_λ) · ∏_(u ∈ λ) (1 - q^(h(u))) = q^(n(λ))`, over a commutative
  ring.
* `TauCeti.SymmetricFunction.eq_stablePrincipalSpecialization_iff`: `ps_q` is the unique algebra
  homomorphism with `φ(h_r) · ∏_(i=1)^r (1 - q^i) = 1` for every `r`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Sections 2 and 3, Examples: the specialization `x_i = q^(i-1)`.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.8, Proposition 7.8.3: the principal
  specializations of `e_r`, `h_r` and `p_r`, and §7.21 for the value on `s_λ`.
-/

public section

namespace TauCeti

namespace SymmetricFunction

open MvPolynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The principal specialization in `d` variables, `x ↦ x(1, q, …, q^(d-1))`. -/
private noncomputable def finPrincipal (d : ℕ) : SymmetricFunction R →ₐ[R] Polynomial R :=
  (aeval fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ)).comp (specialization R d)

private theorem finPrincipal_apply (d : ℕ) (x : SymmetricFunction R) :
    finPrincipal d x =
      aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ)) (specialization R d x) :=
  (rfl)

/-- Passing from `d` to `d + 1` variables changes no coefficient of `q^k` with `k < d`, since it
only replaces the value `0` of the last variable by `q^d`. -/
private theorem coeff_finPrincipal_succ (x : SymmetricFunction R) {d k : ℕ} (hk : k < d) :
    (finPrincipal (d + 1) x).coeff k = (finPrincipal d x).coeff k := by
  -- Two values of the last variable that agree below degree `d` give values of any polynomial
  -- that agree below degree `d`.
  have key (a : Fin d → Polynomial R) (p : MvPolynomial (Fin (d + 1)) R) : ∀ k < d,
      (aeval (Fin.snoc a (Polynomial.X ^ d)) p).coeff k = (aeval (Fin.snoc a 0) p).coeff k := by
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => intro k hk; simp [hp k hk, hq k hk]
    | mul_X p i hp =>
      intro k hk
      induction i using Fin.lastCases with
      | last => simp [Polynomial.coeff_mul_X_pow', not_le.mpr hk]
      | cast j =>
        simp only [map_mul, aeval_X, Fin.snoc_castSucc, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun uv huv => ?_
        rw [hp uv.1 (by have := Finset.mem_antidiagonal.mp huv; omega)]
  have hpow : (fun i : Fin (d + 1) => (Polynomial.X : Polynomial R) ^ (i : ℕ)) =
      Fin.snoc (fun i : Fin d => Polynomial.X ^ (i : ℕ)) (Polynomial.X ^ d) := by
    funext i
    induction i using Fin.lastCases <;> simp
  have hzero : (fun i : Fin (d + 1) => aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^
      (i : ℕ)) ((Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0 :
        Fin (d + 1) → MvPolynomial (Fin d) R) i)) =
      Fin.snoc (fun i : Fin d => Polynomial.X ^ (i : ℕ)) 0 := by
    funext i
    induction i using Fin.lastCases <;> simp
  rw [finPrincipal_apply, finPrincipal_apply, ← aeval_snoc_zero_specialization d x,
    comp_aeval_apply, hzero, hpow]
  exact key _ _ k hk

private theorem coeff_finPrincipal_of_le (x : SymmetricFunction R) {d e k : ℕ} (hk : k < d)
    (hde : d ≤ e) : (finPrincipal e x).coeff k = (finPrincipal d x).coeff k := by
  induction e, hde using Nat.le_induction with
  | base => rfl
  | succ e hde ih => rw [coeff_finPrincipal_succ x (hk.trans_le hde), ih]

variable (R) in
/-- **The stable principal specialization** `ps_q(x) = x(1, q, q², …)`: the coefficient of `q^k`
is the coefficient of `q^k` in `x(1, q, …, q^(d-1))` for any `d > k`
(`TauCeti.SymmetricFunction.coeff_stablePrincipalSpecialization`). -/
noncomputable def stablePrincipalSpecialization : SymmetricFunction R →ₐ[R] PowerSeries R where
  toFun x := PowerSeries.mk fun k => (finPrincipal (k + 1) x).coeff k
  map_one' := by
    ext k
    simp [PowerSeries.coeff_one, Polynomial.coeff_one]
  map_mul' x y := by
    ext k
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, map_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have huv := Finset.mem_antidiagonal.mp huv
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      coeff_finPrincipal_of_le x (Nat.lt_succ_self uv.1) (by omega),
      coeff_finPrincipal_of_le y (Nat.lt_succ_self uv.2) (by omega)]
  map_zero' := by
    ext k
    simp
  map_add' x y := by
    ext k
    simp
  commutes' r := by
    ext k
    simp [PowerSeries.coeff_C, Polynomial.coeff_C]

private theorem stablePrincipalSpecialization_apply (x : SymmetricFunction R) :
    stablePrincipalSpecialization R x = PowerSeries.mk fun k => (finPrincipal (k + 1) x).coeff k :=
  (rfl)

private theorem coeff_stablePrincipalSpecialization_eq_finPrincipal (x : SymmetricFunction R)
    {k d : ℕ} (hk : k < d) :
    PowerSeries.coeff k (stablePrincipalSpecialization R x) = (finPrincipal d x).coeff k := by
  rw [coeff_finPrincipal_of_le x (Nat.lt_succ_self k) (Nat.succ_le_of_lt hk),
    stablePrincipalSpecialization_apply, PowerSeries.coeff_mk]

/-- **The stable principal specialization is the limit of the principal specializations**: for
`k < d`, the coefficient of `q^k` in `ps_q(x)` is the coefficient of `q^k` in the value
`x(1, q, …, q^(d-1))` of the specialization of `x` to `d` variables. -/
theorem coeff_stablePrincipalSpecialization (x : SymmetricFunction R) {k d : ℕ} (hk : k < d) :
    PowerSeries.coeff k (stablePrincipalSpecialization R x) =
      (aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ))
        (specialization R d x)).coeff k :=
  coeff_stablePrincipalSpecialization_eq_finPrincipal x hk

/-- A linear relation `x(1, q, …, q^d) = ∑ⱼ cⱼ · yⱼ(1, q, …, q^(d-1))` with polynomial
coefficients, holding for every `d`, passes to the limit. -/
private theorem stablePrincipalSpecialization_eq_sum {ι : Type*} (s : Finset ι)
    (c : ι → Polynomial R) (y : ι → SymmetricFunction R) (x : SymmetricFunction R)
    (h : ∀ d, finPrincipal (d + 1) x = ∑ j ∈ s, c j * finPrincipal d (y j)) :
    stablePrincipalSpecialization R x =
      ∑ j ∈ s, (c j : PowerSeries R) * stablePrincipalSpecialization R (y j) := by
  ext k
  rw [coeff_stablePrincipalSpecialization_eq_finPrincipal x (by omega : k < k + 2), h, map_sum,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun uv huv => ?_
  have huv := Finset.mem_antidiagonal.mp huv
  rw [Polynomial.coeff_coe, coeff_stablePrincipalSpecialization_eq_finPrincipal _
    (by omega : uv.2 < k + 1)]

/-- The values at `q, q², …, q^d` of a symmetric function of degree `n` are `q^n` times its values
at `1, q, …, q^(d-1)`. -/
private theorem aeval_succ_specialization_of {n : ℕ} (d : ℕ) (f : stableSymmetricSubmodule R n) :
    aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ ((i.succ : Fin (d + 1)) : ℕ))
        (specialization R d (DirectSum.of _ n f)) =
      Polynomial.X ^ n * finPrincipal d (DirectSum.of _ n f) := by
  have hshift : (fun i : Fin d => (Polynomial.X : Polynomial R) ^ ((i.succ : Fin (d + 1)) : ℕ)) =
      (Polynomial.X : Polynomial R) • fun i : Fin d => Polynomial.X ^ (i : ℕ) :=
    funext fun i => by rw [Pi.smul_apply, smul_eq_mul, Fin.val_succ, pow_succ']
  have hf := (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).property).2
  rw [hshift, finPrincipal_apply, specialization_of, hf.aeval_smul_of_algebra, smul_eq_mul]

/-- Splitting off the first of `d + 1` variables: `h_r(1, q, …, q^d) = ∑_(j ≤ r) q^j h_j(1, q, …,
q^(d-1))`. -/
private theorem finPrincipal_succ_hsymm (d r : ℕ) :
    finPrincipal (d + 1) (DirectSum.of _ r (stableHsymm R r)) =
      ∑ j ∈ Finset.range (r + 1),
        Polynomial.X ^ j * finPrincipal d (DirectSum.of _ j (stableHsymm R j)) := by
  have hone (b : ℕ) : aeval (fun _ : Unit => (1 : Polynomial R)) (hsymm Unit R b) = 1 := by
    simp [hsymm, map_multiset_prod, Multiset.map_map]
  rw [finPrincipal_apply, specialization_of, coe_stableSymmetricProj_stableHsymm,
    ← rename_hsymm (R := R) (n := r)
      (e := ((finSuccEquiv d).trans (Equiv.optionEquivSumPUnit (Fin d)) :
        Fin (d + 1) ≃ Fin d ⊕ Unit).symm),
    aeval_rename, hsymm_sum_type, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, aeval_rename, Function.comp_def, Equiv.symm_trans_apply,
    Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, finSuccEquiv_symm_some,
    finSuccEquiv_symm_none, Fin.val_zero, pow_zero, hone, mul_one]
  rw [← coe_stableSymmetricProj_stableHsymm R j d, ← specialization_of,
    aeval_succ_specialization_of]

/-- Splitting off the first of `d + 1` variables: `e_(r+1)(1, q, …, q^d) = q^(r+1) e_(r+1)(1, q,
…, q^(d-1)) + q^r e_r(1, q, …, q^(d-1))`. -/
private theorem finPrincipal_succ_esymm (d r : ℕ) :
    finPrincipal (d + 1) (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))) =
      ∑ j ∈ Finset.range 2,
        Polynomial.X ^ (r + j) *
          finPrincipal d (DirectSum.of _ (r + j) (stableEsymm R (r + j))) := by
  rw [finPrincipal_apply, specialization_of, coe_stableSymmetricProj_stableEsymm,
    ← rename_esymm (R := R) (n := r + 1) (e := (finSuccEquiv d).symm), aeval_rename,
    esymm_option_succ, map_add, map_mul, aeval_rename, aeval_rename, aeval_X]
  simp only [Function.comp_def, finSuccEquiv_symm_some, finSuccEquiv_symm_none, Fin.val_zero,
    pow_zero, one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]
  rw [← coe_stableSymmetricProj_stableEsymm R (r + 1) d,
    ← coe_stableSymmetricProj_stableEsymm R r d, ← specialization_of, ← specialization_of,
    aeval_succ_specialization_of, aeval_succ_specialization_of, add_comm]

/-- Splitting off the first of `d + 1` variables: `p_r(1, q, …, q^d) = 1 + q^r p_r(1, q, …,
q^(d-1))`, written as a sum over the powers `p_r^0` and `p_r^1`. -/
private theorem finPrincipal_succ_psum {r : ℕ} (hr : r ≠ 0) (d : ℕ) :
    finPrincipal (d + 1) (DirectSum.of _ r (stablePsum R hr)) =
      ∑ j ∈ Finset.range 2,
        Polynomial.X ^ (r * j) * finPrincipal d (DirectSum.of _ r (stablePsum R hr) ^ j) := by
  simp only [finPrincipal_apply, map_pow, specialization_of, coe_stableSymmetricProj_stablePsum,
    psum, map_sum, map_add, aeval_X, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero,
    one_pow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one,
    Finset.mul_sum, pow_succ', mul_pow]

/-- **The recursion for `ps_q(h_r)`** over any commutative semiring:
`ps_q(h_(r+1)) = ps_q(h_r) + q^(r+1) ps_q(h_(r+1))`. -/
theorem stablePrincipalSpecialization_of_stableHsymm_succ (r : ℕ) :
    stablePrincipalSpecialization R (DirectSum.of _ (r + 1) (stableHsymm R (r + 1))) =
      stablePrincipalSpecialization R (DirectSum.of _ r (stableHsymm R r)) +
        PowerSeries.X ^ (r + 1) *
          stablePrincipalSpecialization R (DirectSum.of _ (r + 1) (stableHsymm R (r + 1))) := by
  have h (r : ℕ) := stablePrincipalSpecialization_eq_sum (Finset.range (r + 1))
    (fun j => (Polynomial.X : Polynomial R) ^ j) _ _ (fun d => finPrincipal_succ_hsymm d r)
  simp only [Polynomial.coe_pow, Polynomial.coe_X] at h
  have h' := h (r + 1)
  rwa [Finset.sum_range_succ, ← h r] at h'

/-- **The recursion for `ps_q(e_r)`** over any commutative semiring:
`ps_q(e_(r+1)) = q^(r+1) ps_q(e_(r+1)) + q^r ps_q(e_r)`. -/
theorem stablePrincipalSpecialization_of_stableEsymm_succ (r : ℕ) :
    stablePrincipalSpecialization R (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))) =
      PowerSeries.X ^ (r + 1) *
          stablePrincipalSpecialization R (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))) +
        PowerSeries.X ^ r *
          stablePrincipalSpecialization R (DirectSum.of _ r (stableEsymm R r)) := by
  have h := stablePrincipalSpecialization_eq_sum (Finset.range 2)
    (fun j => (Polynomial.X : Polynomial R) ^ (r + j)) _ _ (fun d => finPrincipal_succ_esymm d r)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, Polynomial.coe_pow,
    Polynomial.coe_X] at h
  exact h.trans (add_comm _ _)

/-- **The fixed-point equation for `ps_q(p_r)`** over any commutative semiring:
`ps_q(p_r) = 1 + q^r ps_q(p_r)` for `r ≥ 1`. -/
theorem stablePrincipalSpecialization_of_stablePsum_eq {r : ℕ} (hr : r ≠ 0) :
    stablePrincipalSpecialization R (DirectSum.of _ r (stablePsum R hr)) =
      1 + PowerSeries.X ^ r *
        stablePrincipalSpecialization R (DirectSum.of _ r (stablePsum R hr)) := by
  have h := stablePrincipalSpecialization_eq_sum (Finset.range 2)
    (fun j => (Polynomial.X : Polynomial R) ^ (r * j)) _ _ (finPrincipal_succ_psum hr)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one, pow_zero,
    pow_one, map_pow, Polynomial.coe_pow, Polynomial.coe_X] at h
  exact h

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **The stable principal specialization of `h_r`**: `ps_q(h_r) · ∏_(i=1)^r (1 - q^i) = 1`. -/
theorem stablePrincipalSpecialization_of_stableHsymm_mul_prod (r : ℕ) :
    stablePrincipalSpecialization R (DirectSum.of _ r (stableHsymm R r)) *
      ∏ i ∈ Finset.range r, (1 - PowerSeries.X ^ (i + 1)) = 1 := by
  induction r with
  | zero => simp [stableHsymm_zero, of_stableSymmetricOne]
  | succ r ih =>
    rw [Finset.prod_range_succ]
    linear_combination (∏ i ∈ Finset.range r, (1 - PowerSeries.X ^ (i + 1) : PowerSeries R)) *
      stablePrincipalSpecialization_of_stableHsymm_succ (R := R) r + ih

/-- **The stable principal specialization of `e_r`**:
`ps_q(e_r) · ∏_(i=1)^r (1 - q^i) = q^(r(r-1)/2)`, with `r(r-1)/2 = r.choose 2`. -/
theorem stablePrincipalSpecialization_of_stableEsymm_mul_prod (r : ℕ) :
    stablePrincipalSpecialization R (DirectSum.of _ r (stableEsymm R r)) *
      ∏ i ∈ Finset.range r, (1 - PowerSeries.X ^ (i + 1)) = PowerSeries.X ^ r.choose 2 := by
  induction r with
  | zero => simp [stableEsymm_zero, of_stableSymmetricOne]
  | succ r ih =>
    rw [Finset.prod_range_succ, Nat.choose_succ_succ', Nat.choose_one_right, pow_add]
    linear_combination (∏ i ∈ Finset.range r, (1 - PowerSeries.X ^ (i + 1) : PowerSeries R)) *
      stablePrincipalSpecialization_of_stableEsymm_succ (R := R) r + PowerSeries.X ^ r * ih

/-- **The stable principal specialization of `p_r`**: `ps_q(p_r) · (1 - q^r) = 1` for `r ≥ 1`. -/
theorem stablePrincipalSpecialization_of_stablePsum_mul {r : ℕ} (hr : r ≠ 0) :
    stablePrincipalSpecialization R (DirectSum.of _ r (stablePsum R hr)) *
      (1 - PowerSeries.X ^ r) = 1 := by
  linear_combination stablePrincipalSpecialization_of_stablePsum_eq (R := R) hr

/-- **`ps_q` is determined by its values on the `h_r`**: an algebra homomorphism `φ` from the
symmetric functions to `R⟦q⟧` is the stable principal specialization exactly when
`φ(h_r) · ∏_(i=1)^r (1 - q^i) = 1` for every `r`. -/
theorem eq_stablePrincipalSpecialization_iff (φ : SymmetricFunction R →ₐ[R] PowerSeries R) :
    φ = stablePrincipalSpecialization R ↔ ∀ r, φ (DirectSum.of _ r (stableHsymm R r)) *
      ∏ i ∈ Finset.range r, (1 - PowerSeries.X ^ (i + 1)) = 1 := by
  refine ⟨fun h r => h ▸ stablePrincipalSpecialization_of_stableHsymm_mul_prod r, fun h => ?_⟩
  refine algHom_ext_of_stableHsymm fun r => left_inv_eq_right_inv (h (r + 1)) ?_
  rw [mul_comm]
  exact stablePrincipalSpecialization_of_stableHsymm_mul_prod (r + 1)

/-- **The stable principal specialization of `s_λ`**: for a Young diagram `λ`,
`ps_q(s_λ) · ∏_(u ∈ λ) (1 - q^(h(u))) = q^(n(λ))`, where `h(u)` is the hook length of the cell `u`
and `n(λ) = ∑_((i, j) ∈ λ) i`. -/
theorem stablePrincipalSpecialization_of_stableSchur_mul_prod (μ : YoungDiagram) :
    stablePrincipalSpecialization R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) *
        ∏ c ∈ μ.cells, (1 - PowerSeries.X ^ μ.hookLength c) =
      PowerSeries.X ^ (∑ c ∈ μ.cells, c.1) := by
  ext k
  -- In `n = k + 1 + ℓ(λ)` variables every factor `1 - q^(n + j - i)` of the hook-content formula
  -- is `1` below degree `k + 1`.
  set n := k + 1 + μ.colLen 0
  set P := aeval (fun i : Fin n => (Polynomial.X : Polynomial R) ^ (i : ℕ))
    (diagramSchurPoly n R μ)
  set Q := ∏ c ∈ μ.cells, (1 - (Polynomial.X : Polynomial R) ^ μ.hookLength c)
  have hpoly : P * Q = Polynomial.X ^ (∑ c ∈ μ.cells, c.1) *
      ∏ c ∈ μ.cells, (1 - Polynomial.X ^ (n + c.2 - c.1)) := by
    have h := congrArg (· * ∏ _c ∈ μ.cells, (1 - (Polynomial.X : Polynomial R)))
      (aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength (R := R) n μ Polynomial.X)
    simpa only [mul_assoc, ← Finset.prod_mul_distrib, QCrys.qInteger_eq_sum, geom_sum_mul_neg]
      using h
  -- modulo `X^(k+1)` every factor `1 - X^(n + j - i)` is `1`, since `i < ℓ(λ)`
  obtain ⟨G, hG⟩ : (Polynomial.X : Polynomial R) ^ (k + 1) ∣
      ∏ c ∈ μ.cells, (1 - Polynomial.X ^ (n + c.2 - c.1)) - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_one, map_prod]
    refine Finset.prod_eq_one fun c hc => ?_
    have hc' : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
    have := μ.colLen_anti 0 c.2 (Nat.zero_le _)
    rw [map_sub, map_one, sub_eq_self, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ (by omega)
  have hQ : (∏ c ∈ μ.cells, (1 - PowerSeries.X ^ μ.hookLength c) : PowerSeries R) = Q := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hQ, PowerSeries.coeff_mul, PowerSeries.coeff_X_pow]
  have hcoeff : ∀ ab ∈ Finset.antidiagonal k,
      PowerSeries.coeff ab.1 (stablePrincipalSpecialization R
          (DirectSum.of _ μ.card (stableSchur R (shapePartition μ)))) *
        PowerSeries.coeff ab.2 (Q : PowerSeries R) = P.coeff ab.1 * Q.coeff ab.2 := by
    intro ab hab
    have := Finset.mem_antidiagonal.mp hab
    rw [coeff_stablePrincipalSpecialization _ (by omega : ab.1 < n), specialization_of,
      coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition, Polynomial.coeff_coe]
  have hsplit : Polynomial.X ^ (∑ c ∈ μ.cells, c.1) *
      ∏ c ∈ μ.cells, (1 - (Polynomial.X : Polynomial R) ^ (n + c.2 - c.1)) =
      Polynomial.X ^ (∑ c ∈ μ.cells, c.1) +
        Polynomial.X ^ ((∑ c ∈ μ.cells, c.1) + (k + 1)) * G := by
    rw [pow_add, mul_assoc, ← hG]
    ring
  have hk : ¬(∑ c ∈ μ.cells, c.1) + (k + 1) ≤ k := by omega
  rw [Finset.sum_congr rfl hcoeff, ← Polynomial.coeff_mul, hpoly, hsplit]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', hk]

end CommRing

end SymmetricFunction

end TauCeti
