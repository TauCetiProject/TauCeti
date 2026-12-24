/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
public import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Polynomial.Div
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import TauCeti.RingTheory.AdjoinRoot.Charpoly

/-!
# Traces in the algebra of an adjoined root

Let `g` be a monic polynomial of degree `e` over a commutative ring `R`. The algebra
`AdjoinRoot g = R[X] ⧸ (g)` is free of rank `e` over `R`, and multiplication by its root `α` has
characteristic polynomial `g`. Over a field in which `g` splits, the trace of `f(α)` is therefore
the sum `∑ f(β)` over the roots `β` of `g`, counted with multiplicity, and the traces
`p_j = Tr(α ^ j)` are the power sums of those roots. This file proves the consequences of that
description directly over `R`, through the characteristic polynomial, without choosing roots:

* the trace is additive along products, `Tr_{gh}(f) = Tr_g(f) + Tr_h(f)` for monic `g` and `h`,
  because multiplication by the root of `g h` and the direct sum of the multiplications by the
  roots of `g` and of `h` have the same characteristic polynomial `g h`;
* `Tr_{X - c}(f) = f(c)`;
* **Newton's identities** determine `p_r` from the coefficients of `X ^ (e - 1), …, X ^ (e - r)` in
  `g`, and `p_r` depends on the last of them through the term `-r · g_(e - r)`. So if two monic
  polynomials of degree `e` agree in the coefficients of `X ^ (e - i)` for `0 < i < r`, their
  traces `p_j` agree for `j < r`, and their traces `p_r` differ by `-r` times the difference of
  their coefficients of `X ^ (e - r)`.

The last statement is what makes the sums of an additive character over the traces `Tr_g(f)`,
for `g` running through the monic polynomials of a fixed large degree, vanish when the degree of
`f` is prime to the characteristic: changing one coefficient of `g` translates the trace.

Over a field `K`, the traces on `K[X]/(f)`, for any `f`, are also read off the remainder of `f' g`
modulo `f`: the coefficient of `Xⁱ` in that remainder is `∑ₐ f_{i + a + 1} Tr(g Xᵃ)`, the sum over
`a < deg f`, and `lc(f) Tr(g)` is its coefficient of `X ^ (deg f - 1)`. These polynomial identities
are proved in an algebraic closure, from the partial fractions of `f' g / f`. For nonconstant `f`,
the invertibility of the Horner matrix identifies the traces `Tr(g Xᵃ)`, for `a < deg f`, with
the coefficients of `X⁻ᵃ⁻¹` in `f' g / f` at infinity. The general Laurent-coefficient statement
for all `a` is given by Basu–Pollack–Roy, Proposition 4.55 (p. 129). These identities relate
Hermite's matrix of the traces `Tr(g Xʲ⁺ᵏ)` to the Bézout matrix of `f` and `f' g % f`.

## Main results

* `AdjoinRoot.trace_mk_eq_trace_aeval_companion` computes the trace using the companion matrix.
* `AdjoinRoot.map_trace_mk_eq_sum_roots_of_splits` sums the values at the roots in a splitting
  domain, with multiplicity.
* `AdjoinRoot.algebraMap_trace_mk_eq_sum_aroots_of_splits`: the same over a field, for a modulus
  that need not be monic.
* `AdjoinRoot.trace_algebraMap`: `Tr_g(x) = deg g · x` for a scalar `x`.
* `AdjoinRoot.trace_mk_eq_sum`: `Tr_g(f) = ∑ f_i p_i`.
* `AdjoinRoot.trace_root_pow_mul`, `AdjoinRoot.trace_mk_mul`: additivity along products of monic
  polynomials.
* `AdjoinRoot.trace_mk_X_sub_C`: `Tr_{X - c}(f) = f(c)`.
* `AdjoinRoot.trace_mk_multiset_prod_X_sub_C`: `Tr_g(f) = ∑ f(a)` for `g = ∏ (X - a)`, over a
  multiset of roots.
* `AdjoinRoot.traceForm_toMatrix_rootPowBasis`: the Gram matrix of the trace form in the basis
  `1, root, …, root ^ (n - 1)` is the matrix of traces `Tr(root ^ (i + j))`.
* `AdjoinRoot.trace_root_pow_sub_trace_root_pow`, `AdjoinRoot.trace_mk_sub_trace_mk`: the change
  of the traces under a change of the coefficient of `X ^ (e - r)`.
* `AdjoinRoot.coeff_derivative_mul_mod_eq_sum_trace`: over a field, the coefficients of
  `f' g % f` are `∑ₐ f_{i + a + 1} Tr(g Xᵃ)`.
* `AdjoinRoot.leadingCoeff_mul_trace_mk_eq_coeff_derivative_mul_mod`: over a field,
  `lc(f) Tr(g)` is the coefficient of `X ^ (deg f - 1)` in `f' g % f`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. I,
  §2 (Newton's identities).
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), Proposition 4.55 (p. 129).
-/

public section

open Polynomial Finset

namespace AdjoinRoot

variable {R : Type*} [CommRing R]

/-- The trace of a polynomial modulo monic `g` is the matrix trace of that polynomial
evaluated at the companion matrix of `g`. -/
theorem trace_mk_eq_trace_aeval_companion {g : R[X]} (hg : g.Monic) (f : R[X]) :
    Algebra.trace R (AdjoinRoot g) (mk g f) = (aeval g.companion f).trace := by
  rw [Algebra.trace_eq_matrix_trace (powerBasis' hg).basis, ← aeval_eq,
    ← aeval_algHom_apply, Polynomial.leftMulMatrix_root_eq_companion hg]
  -- The power basis of a monic polynomial has dimension g.natDegree by definition, so
  -- its trace and the companion trace sum over the same finite index type.
  rfl

/-- In any domain where the monic modulus splits, the trace is the sum of the values of
the polynomial at the roots of the modulus, counted with multiplicity. -/
theorem map_trace_mk_eq_sum_roots_of_splits {S : Type*} [CommRing S] [IsDomain S]
    (φ : R →+* S) {g : R[X]} (hg : g.Monic) (hs : (g.map φ).Splits) (f : R[X]) :
    φ (Algebra.trace R (AdjoinRoot g) (mk g f)) = ((g.map φ).roots.map (f.map φ).eval).sum := by
  have hc : (g.companion.map φ).charpoly = g.map φ := by
    rw [Matrix.charpoly_map, Polynomial.charpoly_companion hg]
  rw [trace_mk_eq_trace_aeval_companion hg, AddMonoidHom.map_trace, ← Matrix.aeval_map,
    Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits (hc ▸ hs), hc]

/-- Over a field `K`, the trace of `f` in `AdjoinRoot g` is, in any domain `L` over `K` in which
`g` splits, the sum of the values of `f` at the roots of `g` in `L`, counted with multiplicity.
Unlike `AdjoinRoot.map_trace_mk_eq_sum_roots_of_splits`, the modulus need not be monic: a nonzero
`g` generates the same ideal as the monic `g / lc(g)`. For `g = 0` both sides vanish, as
`AdjoinRoot 0` is `K[X]`, which is not finite over `K`. -/
theorem algebraMap_trace_mk_eq_sum_aroots_of_splits {K L : Type*} [Field K] [CommRing L]
    [IsDomain L] [Algebra K L] {g : K[X]} (hs : (g.map (algebraMap K L)).Splits) (f : K[X]) :
    algebraMap K L (Algebra.trace K (AdjoinRoot g) (mk g f)) =
      ((g.aroots L).map fun α ↦ aeval α f).sum := by
  rcases eq_or_ne g 0 with rfl | hg
  · -- `AdjoinRoot 0` maps onto `K[X]`, which is not finite over `K`, so it has no finite basis.
    have h0 : Algebra.trace K (AdjoinRoot (0 : K[X])) = 0 := by
      refine Algebra.trace_eq_zero_of_not_exists_basis K ?_
      rintro ⟨s, ⟨b⟩⟩
      have := Module.Finite.of_basis b
      let φ := liftAlgHom (0 : K[X]) (Algebra.ofId K K[X]) X (by simp)
      refine Polynomial.not_finite (R := K) (Module.Finite.of_surjective φ.toLinearMap ?_)
      exact fun p ↦ ⟨mk 0 p, by simp [φ, liftAlgHom_mk]⟩
    simp [h0]
  -- `g` and the monic `g * C lc(g)⁻¹` are associated, so their quotients are isomorphic.
  have hu : IsUnit (C g.leadingCoeff⁻¹) := isUnit_C.2 (by simpa using hg)
  let e := algEquivOfAssociated K g (g * C g.leadingCoeff⁻¹) (associated_mul_unit_right g _ hu)
  have he : e (mk g f) = mk (g * C g.leadingCoeff⁻¹) f := by
    rw [← aeval_eq, ← aeval_algHom_apply, algEquivOfAssociated_root, aeval_eq]
  have hmap : (g * C g.leadingCoeff⁻¹).map (algebraMap K L) =
      C (algebraMap K L g.leadingCoeff⁻¹) * g.map (algebraMap K L) := by
    rw [Polynomial.map_mul, map_C, mul_comm]
  have hc : algebraMap K L g.leadingCoeff⁻¹ ≠ 0 := by simpa using hg
  rw [← Algebra.trace_eq_of_algEquiv e, he,
    map_trace_mk_eq_sum_roots_of_splits _ (monic_mul_leadingCoeff_inv hg) (hmap ▸ hs.C_mul _),
    hmap, roots_C_mul _ hc]
  simp [aroots_def, eval_map_algebraMap]

/-- For monic `g`, the trace of a scalar `x` in `AdjoinRoot g` is `deg g · x`, since `AdjoinRoot g`
is free of rank `deg g`. -/
theorem trace_algebraMap {g : R[X]} (hg : g.Monic) (x : R) :
    Algebra.trace R (AdjoinRoot g) (algebraMap R (AdjoinRoot g) x) = g.natDegree • x := by
  nontriviality R
  have := hg.free_adjoinRoot
  rw [Algebra.trace_algebraMap, (powerBasis' hg).finrank, powerBasis'_dim]

/-- The trace of `f` in `AdjoinRoot g` is `∑ i, f_i · Tr(α ^ i)`, for any bound `N` on the number
of coefficients of `f`. -/
theorem trace_mk_eq_sum (g : R[X]) {f : R[X]} {N : ℕ} (hN : f.natDegree < N) :
    Algebra.trace R (AdjoinRoot g) (mk g f) =
      ∑ i ∈ range N, f.coeff i * Algebra.trace R (AdjoinRoot g) (root g ^ i) := by
  rw [← aeval_eq, aeval_eq_sum_range' hN, map_sum]
  simp [smul_eq_mul]

/-- The traces of the powers of the adjoined root are additive along products of monic
polynomials: `Tr_{gh}(α ^ j) = Tr_g(α ^ j) + Tr_h(α ^ j)`. -/
theorem trace_root_pow_mul {g h : R[X]} (hg : g.Monic) (hh : h.Monic) (j : ℕ) :
    Algebra.trace R (AdjoinRoot (g * h)) (root (g * h) ^ j) =
      Algebra.trace R (AdjoinRoot g) (root g ^ j) +
        Algebra.trace R (AdjoinRoot h) (root h ^ j) := by
  have := hg.free_adjoinRoot
  have := hg.finite_adjoinRoot
  have := hh.free_adjoinRoot
  have := hh.finite_adjoinRoot
  have := (hg.mul hh).free_adjoinRoot
  have := (hg.mul hh).finite_adjoinRoot
  -- Multiplication by the root of `g * h` and the direct sum `A ⊕ B` of the multiplications by the
  -- roots of `g` and of `h` both have characteristic polynomial `g * h`, so the traces of their
  -- powers agree.
  set A := Algebra.lmul R (AdjoinRoot g) (root g)
  set B := Algebra.lmul R (AdjoinRoot h) (root h)
  have hchar : (Algebra.lmul R (AdjoinRoot (g * h)) (root (g * h))).charpoly =
      (A.prodMap B).charpoly := by
    rw [LinearMap.charpoly_prodMap, charpoly_lmul_root hg, charpoly_lmul_root hh,
      charpoly_lmul_root (hg.mul hh)]
  simp only [Algebra.trace_apply, map_pow]
  rw [LinearMap.trace_pow_eq_of_charpoly_eq hchar j, Module.End.prodMap_pow,
    LinearMap.trace_prodMap']

/-- **Additivity of the trace along products.** For monic `g` and `h`, the trace of `f` in
`AdjoinRoot (g * h)` is the sum of its traces in `AdjoinRoot g` and in `AdjoinRoot h`. -/
theorem trace_mk_mul {g h : R[X]} (hg : g.Monic) (hh : h.Monic) (f : R[X]) :
    Algebra.trace R (AdjoinRoot (g * h)) (mk (g * h) f) =
      Algebra.trace R (AdjoinRoot g) (mk g f) + Algebra.trace R (AdjoinRoot h) (mk h f) := by
  simp only [trace_mk_eq_sum _ (Nat.lt_succ_self f.natDegree), trace_root_pow_mul hg hh, mul_add,
    sum_add_distrib]

/-- The trace of `f` in `AdjoinRoot (X - C c) ≅ R` is `f(c)`. -/
@[simp]
theorem trace_mk_X_sub_C (c : R) (f : R[X]) :
    Algebra.trace R (AdjoinRoot (X - C c)) (mk (X - C c) f) = f.eval c := by
  nontriviality R
  have hmk : mk (X - C c) f = algebraMap R (AdjoinRoot (X - C c)) (f.eval c) := by
    rw [algebraMap_eq, ← mk_C, mk_eq_mk]
    exact X_sub_C_dvd_sub_C_eval
  rw [hmk, trace_algebraMap (monic_X_sub_C c), natDegree_X_sub_C, one_smul]

/-- The trace of `f` modulo a product `∏ (X - a)` of linear factors, over a multiset `s` of roots,
is the sum `∑ f(a)` of the values of `f` at the roots, counted with multiplicity. -/
theorem trace_mk_multiset_prod_X_sub_C (s : Multiset R) (f : R[X]) :
    Algebra.trace R (AdjoinRoot (s.map fun a ↦ X - C a).prod)
        (mk (s.map fun a ↦ X - C a).prod f) = (s.map f.eval).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    -- Rewrite the modulus first to transport the quotient's algebra instances together.
    rw [Multiset.map_zero, Multiset.prod_zero]
    simp [mk_eq_zero.mpr (one_dvd f)]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      trace_mk_mul (monic_X_sub_C a) (monic_multiset_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b),
      trace_mk_X_sub_C, ih, Multiset.map_cons, Multiset.sum_cons]

/-- The Gram matrix of the trace form of `AdjoinRoot g` in the basis `1, root, …, root ^ (n - 1)`
of `AdjoinRoot.rootPowBasis` is the matrix of traces `Tr (root ^ (i + j))`. -/
theorem traceForm_toMatrix_rootPowBasis {g : R[X]} (hg : g.Monic) {n : ℕ}
    (hn : g.natDegree = n) (i j : Fin n) :
    (Algebra.traceForm R (AdjoinRoot g)).toMatrix (rootPowBasis hg hn) i j =
      Algebra.trace R (AdjoinRoot g) (mk g (X ^ ((i : ℕ) + j))) := by
  rw [LinearMap.BilinForm.toMatrix_apply, rootPowBasis_apply, rootPowBasis_apply,
    Algebra.traceForm_apply, ← pow_add, map_pow (mk g), mk_X]

/-- **Newton's identities** for the traces `p_j = Tr(α ^ j)` in `AdjoinRoot g`, `g` monic of degree
`e`: for `0 < r ≤ e`, the coefficients of `X ^ (e - i)` in `g` satisfy
`r · g_(e - r) = -(g_(e - r + 1) p_1 + ⋯ + g_(e - 1) p_(r - 1) + p_r)`. -/
theorem mul_coeff_natDegree_sub_eq_neg_sum_trace {g : R[X]} (hg : g.Monic) {r : ℕ}
    (hr : r ≤ g.natDegree) :
    (r : R) * g.coeff (g.natDegree - r) =
      -∑ j ∈ range r, g.coeff (g.natDegree - (r - (j + 1))) *
        Algebra.trace R (AdjoinRoot g) (root g ^ (j + 1)) := by
  have := hg.free_adjoinRoot
  have := hg.finite_adjoinRoot
  have h := LinearMap.mul_coeff_reverse_charpoly_eq_neg_sum
    (Algebra.lmul R (AdjoinRoot g) (root g)) r
  simp only [charpoly_lmul_root hg, coeff_reverse, revAt_le hr, ← map_pow,
    ← Algebra.trace_apply] at h
  rw [h]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [revAt_le (by omega)]

/-- **The variation of the traces of the powers of the root.** Let `g` and `g'` be monic of the
same degree `e`, and `r ≤ e`. If they have the same coefficients of `X ^ (e - i)` for `0 < i < r`,
then `Tr_{g'}(α ^ r) - Tr_g(α ^ r) = -r (g'_(e - r) - g_(e - r))`. In particular the traces of
`α ^ j` agree for `j < r`. -/
theorem trace_root_pow_sub_trace_root_pow {g g' : R[X]} (hg : g.Monic) (hg' : g'.Monic)
    (hdeg : g'.natDegree = g.natDegree) {r : ℕ} (hr : r ≤ g.natDegree)
    (hcoeff : ∀ i, 0 < i → i < r → g'.coeff (g.natDegree - i) = g.coeff (g.natDegree - i)) :
    Algebra.trace R (AdjoinRoot g') (root g' ^ r) - Algebra.trace R (AdjoinRoot g) (root g ^ r) =
      -r * (g'.coeff (g.natDegree - r) - g.coeff (g.natDegree - r)) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  obtain _ | s := r
  · -- `Tr(1)` is the rank `e` in both algebras.
    rw [pow_zero, pow_zero, ← map_one (algebraMap R (AdjoinRoot g')),
      ← map_one (algebraMap R (AdjoinRoot g)), trace_algebraMap hg', trace_algebraMap hg, hdeg]
    simp
  -- The traces of `α ^ (j + 1)`, `j < s`, agree by induction, and so do the coefficients of
  -- `X ^ (e - (s - j))` in Newton's identity of degree `s + 1`; its last term is `p_(s + 1)`.
  have hlow : ∀ j ∈ range s, g'.coeff (g.natDegree - (s + 1 - (j + 1))) *
      Algebra.trace R (AdjoinRoot g') (root g' ^ (j + 1)) =
      g.coeff (g.natDegree - (s + 1 - (j + 1))) *
        Algebra.trace R (AdjoinRoot g) (root g ^ (j + 1)) := by
    intro j hj
    have hj := mem_range.1 hj
    have hrec := ih (j + 1) (by omega) (by omega) fun i hi hij ↦ hcoeff i hi (by omega)
    rw [hcoeff (j + 1) (by omega) (by omega), sub_self, mul_zero, sub_eq_zero] at hrec
    rw [hrec, hcoeff (s + 1 - (j + 1)) (by omega) (by omega)]
  have h := mul_coeff_natDegree_sub_eq_neg_sum_trace hg hr
  have h' := mul_coeff_natDegree_sub_eq_neg_sum_trace hg' (hdeg ▸ hr)
  rw [hdeg, sum_range_succ, sum_congr rfl hlow] at h'
  rw [sum_range_succ] at h
  simp only [Nat.sub_self, Nat.sub_zero, ← hdeg, coeff_natDegree, hg'.leadingCoeff] at h'
  simp only [Nat.sub_self, Nat.sub_zero, coeff_natDegree, hg.leadingCoeff] at h
  rw [hdeg] at h'
  linear_combination h' - h

/-- **The variation of the trace of `f`.** Let `g` and `g'` be monic of the same degree `e`, let
`n ≤ e`, and let `f` have degree at most `n`. If `g` and `g'` have the same coefficients of
`X ^ (e - i)` for `0 < i < n`, then
`Tr_{g'}(f) - Tr_g(f) = -(n f_n) (g'_(e - n) - g_(e - n))`. -/
theorem trace_mk_sub_trace_mk {g g' : R[X]} (hg : g.Monic) (hg' : g'.Monic)
    (hdeg : g'.natDegree = g.natDegree) {f : R[X]} {n : ℕ} (hn : n ≤ g.natDegree)
    (hf : f.natDegree ≤ n)
    (hcoeff : ∀ i, 0 < i → i < n → g'.coeff (g.natDegree - i) = g.coeff (g.natDegree - i)) :
    Algebra.trace R (AdjoinRoot g') (mk g' f) - Algebra.trace R (AdjoinRoot g) (mk g f) =
      -(n * f.coeff n) * (g'.coeff (g.natDegree - n) - g.coeff (g.natDegree - n)) := by
  have hN : f.natDegree < n + 1 := Nat.lt_succ_of_le hf
  rw [trace_mk_eq_sum g' hN, trace_mk_eq_sum g hN, ← sum_sub_distrib, sum_range_succ,
    sum_eq_zero fun i hi ↦ ?_]
  · rw [← mul_sub, trace_root_pow_sub_trace_root_pow hg hg' hdeg hn hcoeff]
    ring
  · have hi := mem_range.1 hi
    rw [← mul_sub, trace_root_pow_sub_trace_root_pow hg hg' hdeg (by omega)
      fun j hj hji ↦ hcoeff j hj (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · rw [hcoeff i hi0 hi, sub_self, mul_zero, mul_zero]

section Field

variable {K : Type*} [Field K]

/-- **The remainder of `f' g` modulo `f` and the traces of `g Xᵃ`.** Over a field `K`, the
coefficient of `Xⁱ` in the remainder of `f' g` modulo `f` is `∑ₐ f_{i + a + 1} Tr(g Xᵃ)`, the sum
over `a < deg f`, with `Tr` the trace of `K[X]/(f)` over `K`. For `i < deg f` the coefficients
`f_{i + a + 1}` form row `i` of the Hankel matrix `(f_{i + a + 1})_{i, a < deg f}` of the Horner
polynomials of `f`. For nonconstant `f`, the invertibility of this matrix identifies `Tr(g Xᵃ)`,
for `a < deg f`, with the coefficient of `X⁻ᵃ⁻¹` in the expansion of `f' g / f` at infinity
(cf. Basu–Pollack–Roy, Proposition 4.55, p. 129, for the statement for all `a`). -/
theorem coeff_derivative_mul_mod_eq_sum_trace (f g : K[X]) (i : ℕ) :
    (derivative f * g % f).coeff i = ∑ a ∈ range f.natDegree,
      f.coeff (i + a + 1) * Algebra.trace K (AdjoinRoot f) (mk f (g * X ^ a)) := by
  -- In an algebraic closure `L`, the remainder is `∑ g(α) · f / (X - α)` over the roots `α`, the
  -- traces are power sums over the same roots, and `f / (X - α)` has the coefficients
  -- `∑ₐ αᵃ f_{i + a + 1}`.
  let L := AlgebraicClosure K
  have hs : (f.map (algebraMap K L)).Splits := IsAlgClosed.splits _
  apply (algebraMap K L).injective
  rw [← coeff_map, map_mod, Polynomial.map_mul, ← derivative_map,
    hs.derivative_mul_mod_eq_sum_roots, map_sum]
  simp_rw [(algebraMap K L).map_mul, algebraMap_trace_mk_eq_sum_aroots_of_splits hs, aroots_def,
    ← Multiset.sum_map_mul_left]
  rw [← Multiset.sum_map_sum, ← lcoeff_apply, map_multiset_sum, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ ?_)
  simp only [Function.comp_apply, lcoeff_apply, coeff_C_mul, coeff_divByMonic_X_sub_C_eq_sum_range,
    natDegree_map, mul_sum, map_mul, map_pow, aeval_X, eval_map_algebraMap, coeff_map]
  exact sum_congr rfl fun a _ ↦ by ring

/-- **The trace on `K[X]/(f)` as the `X⁻¹` coefficient at infinity.** Over a field `K`,
`lc(f) Tr(g)` is the coefficient of `X ^ (deg f - 1)` in the remainder of `f' g` modulo `f`.
This polynomial identity holds for every `f`: for a constant `f` both sides vanish.
For nonconstant `f`, it identifies `Tr(g)` with the coefficient of `X⁻¹` in the expansion of
`f' g / f` at infinity. -/
theorem leadingCoeff_mul_trace_mk_eq_coeff_derivative_mul_mod (f g : K[X]) :
    f.leadingCoeff * Algebra.trace K (AdjoinRoot f) (mk f g) =
      (derivative f * g % f).coeff (f.natDegree - 1) := by
  rcases Nat.eq_zero_or_pos f.natDegree with hn | hn
  · -- `f` is a constant `c`: `f' = 0`, and `f` has no roots, so the trace vanishes.
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hn
    have h : Algebra.trace K (AdjoinRoot (C c)) (mk (C c) g) = 0 := by
      apply (algebraMap K (AlgebraicClosure K)).injective
      rw [algebraMap_trace_mk_eq_sum_aroots_of_splits (IsAlgClosed.splits _), aroots_C]
      simp
    simp [h]
  rw [coeff_derivative_mul_mod_eq_sum_trace, sum_eq_single 0]
  · rw [add_zero, Nat.sub_add_cancel hn, pow_zero, mul_one, coeff_natDegree]
  · intro a _ ha
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · simp [hn.ne']

end Field

end AdjoinRoot
