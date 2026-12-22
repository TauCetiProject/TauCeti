/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Limits of principal specializations

The principal specialization of a polynomial `p` in the variables `x_0, …, x_(d-1)` is the
polynomial `p(1, q, …, q^(d-1))` in one variable `q`. Setting the last variable `x_d` of a
polynomial in `d + 1` variables to zero instead of `q^d` changes no coefficient of `q^k` with
`k < d` (`TauCeti.coeff_aeval_pow_aeval_snoc_zero`).

Consequently, for a family of polynomials `p_d` in the alphabets `Fin d` that is compatible under
setting the last variable to zero, the coefficient of `q^k` in `p_d(1, q, …, q^(d-1))` does not
depend on `d > k`. These stable coefficients form a power series, the limit
`p(1, q, q², …)`. For a family of algebra homomorphisms `φ_d` from an `R`-algebra `A` to the
polynomials in `Fin d`, compatible in the same way, the limits form an algebra homomorphism
`A →ₐ[R] R⟦q⟧` (`TauCeti.limitPrincipalSpecialization`). The specializations of symmetric and of
quasisymmetric functions to the finite alphabets are such families, and this is how their stable
principal specializations are built.

When the family is a sum of monomials `x_(f s)` indexed by functions `f : P → Fin d` subject to a
condition on the natural-number values of `f`, the stable coefficient of `q^k` counts the functions
`g : P → ℕ` with `∑_s g s = k` satisfying the condition (`TauCeti.coeff_aeval_pow_sum_prod_X`):
in the degrees below `d`, no such function takes a value outside `Fin d`.

## Main definitions

* `TauCeti.limitPrincipalSpecialization φ hφ`: the algebra homomorphism `A →ₐ[R] R⟦q⟧` taking
  `x` to the limit of the principal specializations of the `φ_d x`.

## Main results

* `TauCeti.coeff_aeval_pow_aeval_snoc_zero`: setting the last variable to zero does not change the
  principal specialization below degree `d`.
* `TauCeti.coeff_aeval_pow_eq_of_le`: the coefficients of the principal specializations of a
  compatible family are stable.
* `TauCeti.coeff_limitPrincipalSpecialization`: the coefficient of `q^k` in the limit is that of
  the principal specialization in any alphabet `Fin d` with `k < d`.
* `TauCeti.coeff_aeval_pow_sum_prod_X`: the principal specialization of a sum of monomials of
  functions, counted below degree `d`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, Example 2: the specialization `x_i = q^(i-1)` of symmetric functions.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.8: the principal specialization
  `ps_q(x) = x(1, q, q², …)`.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- **Setting the last variable to zero does not change the principal specialization below degree
`d`**: for `k < d`, the coefficient of `q^k` in `p(1, q, …, q^d)` is that in
`p(1, q, …, q^(d-1), 0)`. -/
theorem coeff_aeval_pow_aeval_snoc_zero {d k : ℕ} (hk : k < d) (p : MvPolynomial (Fin (d + 1)) R) :
    (aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ))
        (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p)).coeff k =
      (aeval (fun i : Fin (d + 1) => (Polynomial.X : Polynomial R) ^ (i : ℕ)) p).coeff k := by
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
  rw [comp_aeval_apply, hzero, hpow]
  exact (key _ p k hk).symm

/-- **The principal specializations of a compatible family are stable**: if setting the last
variable of `p (d + 1)` to zero gives `p d` for every `d`, then for `k < d ≤ e` the coefficient of
`q^k` in `p e (1, q, …, q^(e-1))` is that in `p d (1, q, …, q^(d-1))`. -/
theorem coeff_aeval_pow_eq_of_le {p : ∀ d, MvPolynomial (Fin d) R}
    (hp : ∀ d, aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (p (d + 1)) = p d)
    {d e k : ℕ} (hk : k < d) (hde : d ≤ e) :
    (aeval (fun i : Fin e => (Polynomial.X : Polynomial R) ^ (i : ℕ)) (p e)).coeff k =
      (aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ)) (p d)).coeff k := by
  induction e, hde using Nat.le_induction with
  | base => rfl
  | succ e hde ih =>
    rw [← ih, ← coeff_aeval_pow_aeval_snoc_zero (hk.trans_le hde), hp]

variable {A : Type*} [Semiring A] [Algebra R A]

/-- **The limit of the principal specializations** of a family of algebra homomorphisms
`φ_d : A →ₐ[R] R[x_0, …, x_(d-1)]` that is compatible under setting the last variable to zero: the
algebra homomorphism to `R⟦q⟧` whose coefficient of `q^k` is the coefficient of `q^k` in
`φ_d x (1, q, …, q^(d-1))` for any `d > k` (`TauCeti.coeff_limitPrincipalSpecialization`). -/
noncomputable def limitPrincipalSpecialization (φ : ∀ d, A →ₐ[R] MvPolynomial (Fin d) R)
    (hφ : ∀ d x, aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (φ (d + 1) x) = φ d x) :
    A →ₐ[R] PowerSeries R where
  toFun x := PowerSeries.mk fun k =>
    (aeval (fun i : Fin (k + 1) => (Polynomial.X : Polynomial R) ^ (i : ℕ)) (φ (k + 1) x)).coeff k
  map_one' := by
    ext k
    simp [PowerSeries.coeff_one, Polynomial.coeff_one]
  map_mul' x y := by
    ext k
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, map_mul, map_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have huv := Finset.mem_antidiagonal.mp huv
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      coeff_aeval_pow_eq_of_le (p := (φ · x)) (hφ · x) (Nat.lt_succ_self uv.1) (by omega),
      coeff_aeval_pow_eq_of_le (p := (φ · y)) (hφ · y) (Nat.lt_succ_self uv.2) (by omega)]
  map_zero' := by
    ext k
    simp
  map_add' x y := by
    ext k
    simp
  commutes' r := by
    ext k
    simp [PowerSeries.coeff_C, Polynomial.coeff_C]

private theorem limitPrincipalSpecialization_apply {φ : ∀ d, A →ₐ[R] MvPolynomial (Fin d) R}
    (hφ : ∀ d x, aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (φ (d + 1) x) = φ d x)
    (x : A) :
    limitPrincipalSpecialization φ hφ x = PowerSeries.mk fun k =>
      (aeval (fun i : Fin (k + 1) => (Polynomial.X : Polynomial R) ^ (i : ℕ)) (φ (k + 1) x)).coeff
        k :=
  (rfl)

/-- **The limit of the principal specializations is computed in any large alphabet**: for `k < d`,
the coefficient of `q^k` in the limit at `x` is the coefficient of `q^k` in
`φ_d x (1, q, …, q^(d-1))`. -/
theorem coeff_limitPrincipalSpecialization {φ : ∀ d, A →ₐ[R] MvPolynomial (Fin d) R}
    (hφ : ∀ d x, aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (φ (d + 1) x) = φ d x)
    (x : A) {k d : ℕ} (hk : k < d) :
    PowerSeries.coeff k (limitPrincipalSpecialization φ hφ x) =
      (aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ)) (φ d x)).coeff k := by
  rw [limitPrincipalSpecialization_apply, PowerSeries.coeff_mk,
    coeff_aeval_pow_eq_of_le (p := (φ · x)) (hφ · x) (Nat.lt_succ_self k) (Nat.succ_le_of_lt hk)]

open Finset in
/-- **The principal specialization of a sum of monomials of functions**: for a condition `Q` on
the functions `P → ℕ` and `k < d`, the coefficient of `q^k` in the principal specialization of
`∑_f ∏_s x_(f s)`, the sum over the `f : P → Fin d` whose values satisfy `Q`, is the number of
`g : P → ℕ` with `∑_s g s = k` that satisfy `Q`. -/
theorem coeff_aeval_pow_sum_prod_X {P : Type*} [Fintype P] [DecidableEq P]
    (Q : (P → ℕ) → Prop) [DecidablePred Q] {d k : ℕ} (hk : k < d) :
    (aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ))
        (∑ f : P → Fin d with Q (Fin.val ∘ f), ∏ s, (X (f s) : MvPolynomial (Fin d) R))).coeff k =
      (#{g ∈ piAntidiag univ k | Q g} : R) := by
  simp only [map_sum, map_prod, aeval_X, prod_pow_eq_pow_sum, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow, sum_boole, filter_filter]
  congr 1
  -- a function of size `k < d` takes its values in `Fin d`
  have hlt (g : P → ℕ) (hg : ∑ s, g s = k) (s : P) : g s < d :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ s)).trans_lt (hg ▸ hk)
  have hval (g : P → ℕ) (hg : ∑ s, g s = k) :
      Fin.val ∘ (fun s => (⟨g s % d, Nat.mod_lt _ (by omega)⟩ : Fin d)) = g :=
    funext fun s => Nat.mod_eq_of_lt (hlt g hg s)
  refine card_nbij' (Fin.val ∘ ·) (fun g s => ⟨g s % d, Nat.mod_lt _ (by omega)⟩)
    (fun f hf => ?_) (fun g hg => ?_) (fun f _ => ?_) (fun g hg => ?_)
  · rw [mem_coe, mem_filter] at hf
    rw [mem_coe, mem_filter, mem_piAntidiag]
    exact ⟨⟨hf.2.2.symm, by simp⟩, hf.2.1⟩
  · rw [mem_coe, mem_filter, mem_piAntidiag] at hg
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [hval g hg.1.1]
      exact hg.2
    · exact hg.1.1.symm.trans (sum_congr rfl fun s _ => (congrFun (hval g hg.1.1) s).symm)
  · exact funext fun s => Fin.ext (Nat.mod_eq_of_lt (f s).isLt)
  · rw [mem_coe, mem_filter, mem_piAntidiag] at hg
    exact hval g hg.1.1

end TauCeti
