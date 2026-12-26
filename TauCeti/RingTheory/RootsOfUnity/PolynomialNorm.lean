/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.RingTheory.Polynomial.CyclicInvariants.Basic

/-!
# The norm of a polynomial under the `e`-th roots of unity

Let `ζ` be a primitive `e`-th root of unity in a domain `R` and let `p ∈ R[X]`. The product
`N(p) = ∏_{k < e} p(ζᵏ X)` is invariant under `X ↦ ζ X` (this needs only `ζᵉ = 1`, over any
commutative semiring), so its coefficients vanish outside the
multiples of `e`, and `N(p) = Q(Xᵉ)` for `Q = contract e N(p)`. When `e ≠ 0` and
`N(p) = Q(Xᵉ)`, the value `p(u)` divides `Q(uᵉ)`, since `p(u)` is the factor `k = 0` of `N(p)(u)`.
Over a commutative ring `K`, if `Xᵉ - w` is prime, `ζ ≠ 0`, `deg p < e` and `Q(w) = 0`, then
`p = 0`: the prime `Xᵉ - w` divides `Q(Xᵉ) = N(p)`, so it divides some factor `p(ζᵏ X)`, of degree
less than `e`. Such a ring `K` is a domain, since it embeds in the domain `K[X] / (Xᵉ - w)`.

Stepanov's method for `y^e = f(x)` uses this norm in place of the squaring of the case `e = 2`.

## Main results

* `Polynomial.prod_comp_C_mul_X_comp_C_mul_X`: if `ζᵉ = 1`, then `∏_{k < e} p(ζᵏ X)` is invariant
  under `X ↦ ζ X`.
* `Polynomial.coeff_prod_comp_C_mul_X_eq_zero`: the coefficients of `∏_{k < e} p(ζᵏ X)` vanish
  outside the multiples of `e`.
* `Polynomial.expand_contract_prod_comp_C_mul_X`: `∏_{k < e} p(ζᵏ X)` is `Q(Xᵉ)` for its
  contraction `Q`.
* `IsPrimitiveRoot.exists_natDegree_le_forall_eval_eq_prod_evalEval`: on the curve `zᵉ = w(x)`, the
  norm `∏_{k < e} p(x, ζᵏ z)` of a bivariate polynomial is a polynomial in `x`, with a degree bound.
* `Polynomial.eval_dvd_eval_pow_of_prod_comp_C_mul_X_eq_expand`: if `e ≠ 0` and
  `∏_{k < e} p(ζᵏ X) = Q(Xᵉ)`, then `p(u) ∣ Q(uᵉ)`.
* `Polynomial.eq_zero_of_prod_comp_C_mul_X_eq_expand`: if `Xᵉ - w` is prime, `ζ ≠ 0`,
  `deg p < e`, `∏_{k < e} p(ζᵏ X) = Q(Xᵉ)` and `Q(w) = 0`, then `p = 0`.
-/

public section

open Polynomial

namespace Polynomial

/-- Over a commutative semiring, if `ζᵉ = 1`, the norm `∏_{k < e} p(ζᵏ X)` is invariant under
`X ↦ ζ X`: the substitution maps the factor `k` to the factor `k + 1`, and the factor `e` is the
factor `0`. For `e = 0` the norm is the empty product `1`. -/
theorem prod_comp_C_mul_X_comp_C_mul_X {R : Type*} [CommSemiring R] {ζ : R} {e : ℕ}
    (hζ : ζ ^ e = 1) (p : R[X]) :
    (∏ k ∈ Finset.range e, p.comp (C (ζ ^ k) * X)).comp (C ζ * X) =
      ∏ k ∈ Finset.range e, p.comp (C (ζ ^ k) * X) := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [Finset.range_zero, Finset.prod_empty, one_comp]
  have hstep : ∀ k, (p.comp (C (ζ ^ k) * X)).comp (C ζ * X) = p.comp (C (ζ ^ (k + 1)) * X) :=
    fun k ↦ by simp only [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, pow_succ]
  rw [prod_comp]
  simp_rw [hstep]
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by lia⟩
  rw [he', Finset.prod_range_succ, Finset.prod_range_succ' (fun k ↦ p.comp (C (ζ ^ k) * X))]
  congr 1
  rw [← he', hζ, pow_zero]

section Domain

variable {R : Type*} [CommSemiring R] [IsDomain R]

/-- For a primitive `e`-th root of unity `ζ` in a domain, the coefficients of the norm
`∏_{k < e} p(ζᵏ X)` vanish outside the multiples of `e`, since the norm is invariant under
`X ↦ ζ X`. -/
theorem coeff_prod_comp_C_mul_X_eq_zero {ζ : R} {e : ℕ} (hζ : IsPrimitiveRoot ζ e) (p : R[X])
    {n : ℕ} (hn : ¬e ∣ n) : (∏ k ∈ Finset.range e, p.comp (C (ζ ^ k) * X)).coeff n = 0 :=
  (comp_C_mul_X_eq_self_iff _ hζ).1 (prod_comp_C_mul_X_comp_C_mul_X hζ.pow_eq_one p) n hn

/-- For a primitive `e`-th root of unity `ζ` in a domain, the norm `∏_{k < e} p(ζᵏ X)` is
`Q(Xᵉ)` for its contraction `Q = contract e (∏_{k < e} p(ζᵏ X))`. -/
theorem expand_contract_prod_comp_C_mul_X {ζ : R} {e : ℕ} (hζ : IsPrimitiveRoot ζ e) (p : R[X]) :
    expand R e (contract e (∏ k ∈ Finset.range e, p.comp (C (ζ ^ k) * X))) =
      ∏ k ∈ Finset.range e, p.comp (C (ζ ^ k) * X) :=
  expand_contract_of_comp_C_mul_X_eq_self _ hζ (prod_comp_C_mul_X_comp_C_mul_X hζ.pow_eq_one p)

/-- **The norm on the curve `zᵉ = w(x)`.** Let `ζ` be a primitive `e`-th root of unity in a domain,
`p(x, z)` a bivariate polynomial of total degree at most `d`, and `w` a polynomial of degree at most
`e`. Then there is a polynomial `P` of degree at most `e d` with `P(x) = ∏_{k < e} p(x, ζᵏ z)` at
all points with `zᵉ = w(x)`. -/
theorem _root_.IsPrimitiveRoot.exists_natDegree_le_forall_eval_eq_prod_evalEval {ζ : R} {e d : ℕ}
    (hζ : IsPrimitiveRoot ζ e) {p : R[X][X]} (hp : ∀ j, (p.coeff j).degree + j ≤ d) {w : R[X]}
    (hw : w.natDegree ≤ e) :
    ∃ P : R[X], P.natDegree ≤ e * d ∧ ∀ x z : R, z ^ e = w.eval x →
      P.eval x = ∏ k ∈ Finset.range e, p.evalEval x (ζ ^ k * z) := by
  rcases e.eq_zero_or_pos with rfl | he
  · exact ⟨1, by simp, by simp⟩
  set N : R[X][X] := ∏ k ∈ Finset.range e, p.comp (C (C ζ ^ k) * X) with hN
  have hNdeg (j : ℕ) : (N.coeff j).degree + j ≤ (e * d : ℕ) := by
    have h := degree_coeff_prod_add_le_of_le (Finset.range e)
      (fun k ↦ p.comp (C (C ζ ^ k) * X)) (a := fun _ ↦ d) (fun k _ i ↦ ?_) j
    · rwa [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
    · refine le_trans ?_ (hp i)
      gcongr
      rw [comp_C_mul_X_coeff, ← C_pow, ← C_pow]
      exact (degree_mul_le _ _).trans (add_le_of_nonpos_right degree_C_le)
  refine ⟨(contract e N).eval w, ?_, fun x z hz ↦ ?_⟩
  · rw [eval_eq_sum_range]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    rw [coeff_contract he.ne']
    refine natDegree_le_of_degree_le ((degree_mul_le _ _).trans (le_trans ?_ (hNdeg (k * e))))
    gcongr
    exact degree_le_of_natDegree_le (natDegree_pow_le_of_le k hw)
  · -- At a fixed `x`, `N(x, Z)` is the norm of `p(x, Z)`, so it is `(contract e N)(x, Zᵉ)`.
    have hNx : N.map (evalRingHom x) =
        ∏ k ∈ Finset.range e, (p.map (evalRingHom x)).comp (C (ζ ^ k) * X) := by
      simp [hN, Polynomial.map_prod, Polynomial.map_comp]
    calc ((contract e N).eval w).eval x
        = ((contract e N).map (evalRingHom x)).eval (z ^ e) := by
          rw [hz, eval_map, ← coe_evalRingHom, eval₂_hom]
      _ = (N.map (evalRingHom x)).eval z := by
          rw [← expand_eval, map_contract he.ne', hNx, expand_contract_prod_comp_C_mul_X hζ]
      _ = ∏ k ∈ Finset.range e, p.evalEval x (ζ ^ k * z) := by
          simp [hNx, eval_prod, eval_comp, map_evalRingHom_eval]

end Domain

/-- If `∏_{k < e} p(ζᵏ X) = Q(Xᵉ)` with `e ≠ 0`, then `p(u)` divides `Q(uᵉ)`: it is the factor
`k = 0` of the product at `u`. -/
theorem eval_dvd_eval_pow_of_prod_comp_C_mul_X_eq_expand {R : Type*} [CommSemiring R] {e : ℕ}
    (he : e ≠ 0) {ζ : R} {p Q : R[X]}
    (hNQ : ∏ k ∈ Finset.range e, p.comp (C (ζ ^ k) * X) = expand R e Q) (u : R) :
    p.eval u ∣ Q.eval (u ^ e) := by
  rw [← expand_eval, ← hNQ, eval_prod]
  have h0 : (p.comp (C (ζ ^ 0) * X)).eval u = p.eval u := by
    rw [pow_zero, C_1, one_mul, comp_X]
  rw [← h0]
  exact Finset.dvd_prod_of_mem (fun k ↦ (p.comp (C (ζ ^ k) * X)).eval u)
    (Finset.mem_range.2 (Nat.pos_of_ne_zero he))

/-- Over a commutative ring `K`, if `Xᵉ - w` is prime, `ζ ≠ 0`, `deg p < e` and
`∏_{k < e} p(ζᵏ X) = Q(Xᵉ)` with `Q(w) = 0`, then `p = 0`. The hypotheses make `K` a domain. -/
theorem eq_zero_of_prod_comp_C_mul_X_eq_expand {K : Type*} [CommRing K] {e : ℕ}
    {w ζ : K} (hprime : Prime (X ^ e - C w)) (hζ : ζ ≠ 0) {p Q : K[X]} (hpdeg : p.natDegree < e)
    (hNQ : ∏ k ∈ Finset.range e, p.comp (C (ζ ^ k) * X) = expand K e Q) (hQ : Q.eval w = 0) :
    p = 0 := by
  -- `K` is a domain: it embeds in the domain `K[X] / (Xᵉ - w)`, as `Xᵉ - w` is monic of
  -- degree `e > 0`.
  have : Nontrivial K := nontrivial_iff.1 (nontrivial_of_ne _ _ hprime.ne_zero)
  have he : 0 < e := Nat.zero_lt_of_lt hpdeg
  have := AdjoinRoot.isDomain_of_prime hprime
  have : IsDomain K := Function.Injective.isDomain _
    (AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C w he.ne')
      (by rw [degree_X_pow_sub_C he]; exact_mod_cast he))
  -- `X - w` divides `Q`, so the prime `Xᵉ - w` divides `Q(Xᵉ)`, hence some factor `p(ζᵏ X)`.
  have hdvd : X ^ e - C w ∣ expand K e Q := by
    simpa using _root_.map_dvd (expand K e) (dvd_iff_isRoot.2 hQ)
  rw [← hNQ] at hdvd
  obtain ⟨k, -, hk⟩ := hprime.exists_mem_finset_dvd hdvd
  rw [← comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hζ))]
  refine eq_zero_of_dvd_of_natDegree_lt hk ?_
  rw [natDegree_X_pow_sub_C]
  exact (natDegree_comp_C_mul_X_le _ _).trans_lt hpdeg

end Polynomial
