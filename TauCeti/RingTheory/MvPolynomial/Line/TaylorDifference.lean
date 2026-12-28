/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ForwardDiff.List
public import TauCeti.RingTheory.MvPolynomial.Line.IteratedDerivation
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Taylor differences of multivariate polynomials

For an increment `h : σ → R`, the Taylor difference of a polynomial `p` is
`p(X + h) - p(X) = MvPolynomial.taylor h p - p`. It represents the forward difference
`a ↦ p(a + h) - p(a)` of the polynomial function of `p`, and to first order it is the derivative
`∂_h p = MvPolynomial.lineDerivation h p` in the direction `h`: the first-order Taylor remainder
`p(X + h) - p(X) - ∂_h p` has degree at most `deg p - 2`. Consequently each Taylor difference
lowers a bound on the degree by one and acts on the homogeneous component in the bounding degree as
`∂_h`, and iterating along a list `ys` of increments acts on that component as the iterated
directional derivative `MvPolynomial.iteratedLineDerivation ys`.

## Main results

* `MvPolynomial.taylor_sub_sub_lineDerivation_mem_totalDegreeLE`: the first-order Taylor remainder
  `p(X + h) - p(X) - ∂_h p` of a polynomial of degree at most `j` has degree at most `j - 2`.
* `MvPolynomial.totalDegree_taylor_sub_le`, `MvPolynomial.homogeneousComponent_taylor_sub`: the
  difference `p(X + h) - p(X)` of a polynomial of degree at most `m + 1` has degree at most `m`,
  and its component of degree `m` is the derivative in the direction `h` of the component of degree
  `m + 1` of `p`.
* `MvPolynomial.eval_foldr_taylor_sub`, `MvPolynomial.totalDegree_foldr_taylor_sub_le`,
  `MvPolynomial.homogeneousComponent_foldr_taylor_sub`: iterating the Taylor difference along a
  list `ys` of increments represents the iterated forward difference `TauCeti.fwdDiffList`, lowers
  a bound on the degree by the length of `ys`, and acts on the component in the bounding degree as
  the iterated directional derivative `MvPolynomial.iteratedLineDerivation ys`.
-/

public section

namespace MvPolynomial

open TauCeti

variable {σ R : Type*} [CommRing R]

/-- The case of a monomial of `MvPolynomial.taylor_sub_sub_lineDerivation_mem_totalDegreeLE`. -/
private theorem taylor_monomial_sub_sub_mem_totalDegreeLE (h : σ → R) (s : σ →₀ ℕ)
    (a : R) : ∀ j : ℤ, monomial s a ∈ totalDegreeLE R j →
    taylor h (monomial s a) - monomial s a - lineDerivation h (monomial s a) ∈
      totalDegreeLE R (j - 2) := by
  classical
  refine induction_on_monomial (fun a ↦ by simp) (fun p i ih j hj ↦ ?_) s a
  have hp : p ∈ totalDegreeLE R (j - 1) := by
    rw [mem_totalDegreeLE] at hj ⊢
    intro d hd
    have := hj (d + Finsupp.single i 1) (by simpa [support_mul_X] using hd)
    rw [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one] at this
    omega
  have hr := ih _ hp
  have hD := lineDerivation_mem_totalDegreeLE hp h
  have hsplit : taylor h (p * X i) - p * X i - lineDerivation h (p * X i) =
      X i * (taylor h p - p - lineDerivation h p) +
        h i • ((taylor h p - p - lineDerivation h p) + lineDerivation h p) := by
    simp only [map_mul, taylor_X, Derivation.leibniz, lineDerivation_X, smul_eq_mul, smul_eq_C_mul]
    ring
  rw [hsplit]
  refine add_mem (totalDegreeLE_mono (by omega) (X_mul_mem_totalDegreeLE hr i))
    (Submodule.smul_mem _ _ (add_mem (totalDegreeLE_mono (by omega) hr)
      (totalDegreeLE_mono (by omega) hD)))

/-- The first-order Taylor remainder `p(X + h) - p(X) - ∂_h p` of a polynomial of degree at most `j`
has degree at most `j - 2`. -/
theorem taylor_sub_sub_lineDerivation_mem_totalDegreeLE (h : σ → R) {p : MvPolynomial σ R}
    {j : ℤ} (hp : p ∈ totalDegreeLE R j) :
    taylor h p - p - lineDerivation h p ∈ totalDegreeLE R (j - 2) := by
  conv in taylor h p - p - lineDerivation h p => rw [p.as_sum]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs ↦ taylor_monomial_sub_sub_mem_totalDegreeLE h s _ j ?_
  rw [mem_totalDegreeLE] at hp ⊢
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  exact hp s hs

/-- The difference `p(X + h) - p(X)` of a polynomial of degree at most `m + 1` has degree at
most `m`. -/
theorem totalDegree_taylor_sub_le {m : ℕ} {p : MvPolynomial σ R} (hp : p.totalDegree ≤ m + 1)
    (h : σ → R) : (taylor h p - p).totalDegree ≤ m := by
  rw [← mem_totalDegreeLE_natCast] at hp ⊢
  have hmem := add_mem (totalDegreeLE_mono (k := m) (by omega)
      (taylor_sub_sub_lineDerivation_mem_totalDegreeLE h hp))
    (totalDegreeLE_mono (k := m) (by omega) (lineDerivation_mem_totalDegreeLE hp h))
  rwa [sub_add_cancel] at hmem

/-- The component of degree `m` of the difference `p(X + h) - p(X)` of a polynomial of degree at
most `m + 1` is the derivative in the direction `h` of the component of degree `m + 1` of `p`. -/
theorem homogeneousComponent_taylor_sub {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ m + 1) (h : σ → R) :
    homogeneousComponent m (taylor h p - p) =
      lineDerivation h (homogeneousComponent (m + 1) p) := by
  have hr := taylor_sub_sub_lineDerivation_mem_totalDegreeLE h (mem_totalDegreeLE_natCast.2 hp)
  rw [mem_totalDegreeLE] at hr
  rw [← homogeneousComponent_lineDerivation, ← sub_eq_zero, ← map_sub]
  refine homogeneousComponent_eq_zero' _ _ fun d hd ↦ ?_
  have := hr d hd
  push_cast at this
  omega

/-- The polynomial `Δ_{y¹} ⋯ Δ_{yᵏ} p`, built from Taylor shifts, represents the iterated
forward difference of the polynomial function of `p`. -/
theorem eval_foldr_taylor_sub (ys : List (σ → R)) (p : MvPolynomial σ R) (a : σ → R) :
    eval a (ys.foldr (fun h q ↦ taylor h q - q) p) = fwdDiffList ys (fun a ↦ eval a p) a := by
  induction ys generalizing a with
  | nil => simp
  | cons h ys ih =>
    simp only [List.foldr_cons, map_sub, eval_taylor, ih, fwdDiffList_cons, fwdDiff, add_comm]

/-- The iterated Taylor difference along `ys` of a polynomial of degree at most `m + ys.length` has
degree at most `m`. -/
theorem totalDegree_foldr_taylor_sub_le (ys : List (σ → R)) {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ m + ys.length) :
    (ys.foldr (fun h q ↦ taylor h q - q) p).totalDegree ≤ m := by
  induction ys generalizing m with
  | nil => exact hp
  | cons h ys ih =>
    exact totalDegree_taylor_sub_le (ih (by rw [List.length_cons] at hp; omega)) h

/-- The component of degree `m` of the iterated Taylor difference along `ys` of a polynomial of
degree at most `m + ys.length` is the iterated directional derivative along `ys` of its component
of degree `m + ys.length`. -/
theorem homogeneousComponent_foldr_taylor_sub (ys : List (σ → R)) {m : ℕ}
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ m + ys.length) :
    homogeneousComponent m (ys.foldr (fun h q ↦ taylor h q - q) p) =
      iteratedLineDerivation ys (homogeneousComponent (m + ys.length) p) := by
  induction ys generalizing m with
  | nil => simp
  | cons h ys ih =>
    have hp' : p.totalDegree ≤ m + 1 + ys.length := by rw [List.length_cons] at hp; omega
    rw [List.foldr_cons, homogeneousComponent_taylor_sub (totalDegree_foldr_taylor_sub_le ys hp'),
      ih hp', iteratedLineDerivation_cons_apply, List.length_cons, Nat.add_right_comm,
      Nat.add_assoc]

end MvPolynomial
