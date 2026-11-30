/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.MvPowerSeries.Evaluation
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPowerSeries.LinearTopology

/-!
# Evaluation of power series and division by `X - C c`

Mathlib evaluates a power series over `R` at a topologically nilpotent point `a` of a complete,
separated, linearly topologized `R`-algebra `S` through `PowerSeries.aeval`. This file records the
values of that evaluation on the generators, `X ↦ a` and `C r ↦ algebraMap R S r`, expands it as
the series `∑ c n • aⁿ` when the coefficients come from a scalar ring acting on `R` and `S`, shows
that a series without constant term evaluates to a multiple of `a`, and performs division by a
linear factor over a ring `A` in which power series can be evaluated at `c`:

```text
f = (X - C c) * divXSubC hc f + C (f(c)),
```

where the quotient `PowerSeries.divXSubC hc f` is the explicit series whose `n`-th coefficient is
the value at `c` of the tail `∑ₖ f_{n+1+k} X^k` of `f`, that is `∑ₖ f_{n+1+k} c^k`. The identity
is checked coefficientwise from the recursion `tailₙ(c) = fₙ + c * tailₙ₊₁(c)`, which is
`PowerSeries.aeval` applied to `tailₙ = X * tailₙ₊₁ + C fₙ`. The divisibility criterion

```text
(X - C c) ∣ f  ↔  f(c) = 0
```

follows: one direction is that `X - C c` evaluates to zero, and the other reads off the
factorization once the remainder `f(c)` vanishes. This is the special case of Weierstrass division
by `X - C c` that a complete local ring such as `ℤ_[p]` uses at a point `c` of its maximal ideal;
the explicit quotient makes the general division theorem unnecessary here.

The evaluability hypothesis `HasEval c` is where the topology enters: it is what makes the tails
of `f` evaluable at `c`, and it already excludes the units. For a unit `c` the series `X - C c`
is a unit of `A⟦X⟧`, so it divides everything, while `f(c)` need not vanish; and a unit is
topologically nilpotent only in the zero ring.

A fixed series is also continuous in a continuously varying admissible argument under a linear
topology; `PowerSeries.continuous_eval₂_of_continuous` specializes the multivariate result.

## Main results

* `PowerSeries.continuous_eval₂_of_continuous`: continuity in the admissible evaluation point.
* `PowerSeries.eval₂_map`, `PowerSeries.eval₂_C_X`,
  `PowerSeries.hasEval_C_pow_mul_one_add_X_sub_one`,
  `PowerSeries.eval₂CPowMulOneAddXSubOneHom`,
  `PowerSeries.eval₂CPowMulOneAddXSubOneHom_apply`,
  `PowerSeries.eval₂CPowMulOneAddXSubOneHom_C`,
  `PowerSeries.eval₂CPowMulOneAddXSubOneHom_X`,
  `PowerSeries.eval₂CPowMulOneAddXSubOneHom_one_add_X`,
  `PowerSeries.continuous_eval₂CPowMulOneAddXSubOneHom`: evaluation of a mapped power
  series, evaluating a power series at `X` through `PowerSeries.C`, and admissibility, bundled
  ring homomorphism, evaluation formulas, and continuity for translated arguments
  `C (ζ ^ i) * (1 + X) - 1` when `ζ - 1` is topologically nilpotent.
* `PowerSeries.algHom_coe_eq_aeval`: any algebra map out of `A⟦X⟧`, continuous or not, restricts
  on polynomials to the polynomial evaluation at the image of `X`.
* `PowerSeries.constantCoeff_polynomial_aeval`: the constant coefficient of a polynomial evaluated
  at a power series `f` is the polynomial evaluated at the constant coefficient of `f`.
* `PowerSeries.aeval_taylor_comp_X_pow_mul`: evaluating the shifted Taylor polynomial
  `(P.taylor b)(X ^ N * Y)` at `g` equals evaluating `P` at `b + X ^ N * g`.
* `PowerSeries.X_pow_dvd_coeff_zero_of_aeval_eq_zero`: if `aeval g T = 0` and `X ^ m` divides
  `T.coeff k` for all `k ≥ 1`, then `X ^ m` divides `T.coeff 0`.
* `PowerSeries.aeval_X`, `PowerSeries.aeval_C`: the values of evaluation on the generators.
* `PowerSeries.hasSum_smul_pow_aeval`: the series expansion of the evaluation of a power series
  whose coefficients come from a scalar ring.
* `PowerSeries.exists_aeval_eq_mul_of_constantCoeff_eq_zero`,
  `PowerSeries.isTopologicallyNilpotent_aeval_of_constantCoeff_eq_zero`: a series without
  constant term evaluates at `a` to a multiple of `a`, hence to a topologically nilpotent element.
* `PowerSeries.aeval_mem_of_constantCoeff_eq_zero`: a series without constant term evaluates at a
  point of an ideal to an element of that ideal.
* `PowerSeries.aeval_rescale`: the rescaled series `f(r X)` evaluates at `a` to `f(r • a)`.
* `PowerSeries.divXSubC`: the quotient of a power series on division by `X - C c`, with its
  coefficients `PowerSeries.coeff_divXSubC` and their series expansion
  `PowerSeries.hasSum_coeff_divXSubC`.
* `PowerSeries.X_sub_C_mul_divXSubC_add_C_aeval`: the division `f = (X - C c) * q + C (f(c))`.
* `PowerSeries.X_sub_C_mul_divXSubC`: the factorization `f = (X - C c) * q` when `f(c) = 0`.
* `PowerSeries.X_sub_C_dvd_iff_aeval_eq_zero`: divisibility by `X - C c` is vanishing at `c`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, Proposition 7.2 (Weierstrass division).
-/

public section

namespace PowerSeries

/-- A fixed power series is continuous in a continuously varying admissible argument.
No common ideal of definition for the arguments is required. -/
theorem continuous_eval₂_of_continuous {R S X : Type*} [CommRing R] [UniformSpace R]
    [IsTopologicalSemiring R] [IsUniformAddGroup R] [CommRing S] [UniformSpace S]
    [IsUniformAddGroup S] [CompleteSpace S] [T2Space S] [IsTopologicalRing S]
    [IsLinearTopology S S] [TopologicalSpace X] {φ : R →+* S} (hφ : Continuous φ)
    {a : X → S} (ha : Continuous a) (heval : ∀ x, HasEval (a x)) (f : PowerSeries R) :
    Continuous (fun x ↦ eval₂ φ (a x) f) := by
  simp only [eval₂]
  exact MvPowerSeries.continuous_eval₂_of_continuous hφ (fun _ ↦ ha)
    (fun x ↦ hasEval (heval x)) f

/-- Evaluating a mapped power series `f.map ψ` via `φ` at `a` equals evaluating `f` via
`φ.comp ψ` at `a`. -/
theorem eval₂_map {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]
    [UniformSpace A] [UniformSpace B] [UniformSpace S]
    [IsUniformAddGroup A] [IsTopologicalSemiring A]
    [IsUniformAddGroup B] [IsTopologicalSemiring B]
    [IsUniformAddGroup S] [T2Space S] [CompleteSpace S] [IsTopologicalRing S]
    [IsLinearTopology S S]
    {ψ : A →+* B} {φ : B →+* S} (hφ : Continuous φ) (hφψ : Continuous (φ.comp ψ))
    {a : S} (ha : HasEval a) (f : A⟦X⟧) :
    eval₂ φ a (f.map ψ) = eval₂ (φ.comp ψ) a f := by
  have hsum : HasSum (fun d : ℕ ↦ (φ.comp ψ) (coeff d f) * a ^ d) (eval₂ φ a (f.map ψ)) := by
    simpa [coeff_map] using hasSum_eval₂ hφ ha (f.map ψ)
  exact hsum.unique (hasSum_eval₂ hφψ ha f)

open scoped PowerSeries.WithPiTopology in
/-- Evaluating a power series `f ∈ R⟦X⟧` at `X` through `PowerSeries.C` recovers `f`. -/
@[simp]
theorem eval₂_C_X {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [T2Space R] [CompleteSpace R] [IsTopologicalRing R] [IsLinearTopology R⟦X⟧ R⟦X⟧]
    (f : R⟦X⟧) :
    eval₂ C (X : R⟦X⟧) f = f := by
  have hsum : HasSum (fun d : ℕ ↦ monomial d (coeff d f)) (eval₂ C (X : R⟦X⟧) f) := by
    simpa only [← monomial_eq_C_mul_X_pow] using
      hasSum_eval₂ WithPiTopology.continuous_C HasEval.X f
  exact hsum.unique (hasSum_of_monomials_self f)

section AffineEval

open scoped PowerSeries.WithPiTopology

/-- In a linearly topologized commutative ring `S`, if `ζ - 1` is topologically nilpotent then
`C (ζ ^ i) * (1 + X) - 1 : S⟦X⟧` is admissible for topological evaluation. -/
theorem hasEval_C_pow_mul_one_add_X_sub_one
    {S : Type*} [CommRing S] [TopologicalSpace S] [IsLinearTopology S S]
    {ζ : S} (hζ_nil : IsTopologicallyNilpotent (ζ - 1)) (i : ℕ) :
    HasEval (C (ζ ^ i) * (1 + X) - 1 : S⟦X⟧) := by
  apply MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff
  simpa only [← constantCoeff_eq, map_sub, map_mul, constantCoeff_C,
    map_add, map_one, constantCoeff_X, add_zero, mul_one, ← geom_sum_mul ζ i] using
    HasEval.mul_left (∑ j ∈ Finset.range i, ζ ^ j) hζ_nil

/-- Topological evaluation `S⟦X⟧ →+* S⟦X⟧` at `C (ζ ^ i) * (1 + X) - 1` for `ζ - 1`
topologically nilpotent. -/
noncomputable def eval₂CPowMulOneAddXSubOneHom
    {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ_nil : IsTopologicallyNilpotent (ζ - 1)) (i : ℕ) : S⟦X⟧ →+* S⟦X⟧ :=
  eval₂Hom PowerSeries.WithPiTopology.continuous_C
    (hasEval_C_pow_mul_one_add_X_sub_one hζ_nil i)

/-- Applying `eval₂CPowMulOneAddXSubOneHom` evaluates via
`eval₂ C (C (ζ ^ i) * (1 + X) - 1)`. -/
theorem eval₂CPowMulOneAddXSubOneHom_apply
    {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ_nil : IsTopologicallyNilpotent (ζ - 1)) (i : ℕ) (f : S⟦X⟧) :
    eval₂CPowMulOneAddXSubOneHom hζ_nil i f =
      eval₂ C (C (ζ ^ i) * (1 + X) - 1) f :=
  congrFun (coe_eval₂Hom PowerSeries.WithPiTopology.continuous_C
    (hasEval_C_pow_mul_one_add_X_sub_one hζ_nil i)) f

/-- Evaluating a constant series `C a` via `eval₂CPowMulOneAddXSubOneHom` returns `C a`. -/
@[simp]
theorem eval₂CPowMulOneAddXSubOneHom_C
    {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ_nil : IsTopologicallyNilpotent (ζ - 1)) (i : ℕ) (a : S) :
    eval₂CPowMulOneAddXSubOneHom hζ_nil i (C a) = C a := by
  rw [eval₂CPowMulOneAddXSubOneHom_apply, eval₂_C]

/-- Evaluating `X` via `eval₂CPowMulOneAddXSubOneHom` gives `C (ζ ^ i) * (1 + X) - 1`. -/
@[simp]
theorem eval₂CPowMulOneAddXSubOneHom_X
    {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ_nil : IsTopologicallyNilpotent (ζ - 1)) (i : ℕ) :
    eval₂CPowMulOneAddXSubOneHom hζ_nil i X = C (ζ ^ i) * (1 + X) - 1 := by
  rw [eval₂CPowMulOneAddXSubOneHom_apply, eval₂_X]

/-- Evaluating `1 + X` via `eval₂CPowMulOneAddXSubOneHom` gives `C (ζ ^ i) * (1 + X)`. -/
theorem eval₂CPowMulOneAddXSubOneHom_one_add_X
    {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ_nil : IsTopologicallyNilpotent (ζ - 1)) (i : ℕ) :
    eval₂CPowMulOneAddXSubOneHom hζ_nil i (1 + X) = C (ζ ^ i) * (1 + X) := by
  simp

/-- `eval₂CPowMulOneAddXSubOneHom` is continuous for the coefficientwise topology on
`S⟦X⟧`. -/
theorem continuous_eval₂CPowMulOneAddXSubOneHom
    {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [T2Space S]
    [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    {ζ : S} (hζ_nil : IsTopologicallyNilpotent (ζ - 1)) (i : ℕ) :
    Continuous (eval₂CPowMulOneAddXSubOneHom hζ_nil i) := by
  simp_rw [funext (eval₂CPowMulOneAddXSubOneHom_apply hζ_nil i)]
  exact continuous_eval₂ PowerSeries.WithPiTopology.continuous_C
    (hasEval_C_pow_mul_one_add_X_sub_one hζ_nil i)

end AffineEval

section AlgHom

variable {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- An `A`-algebra map out of `A⟦X⟧` restricts on polynomials to evaluation at the image of `X`.
No continuity is assumed. -/
theorem algHom_coe_eq_aeval (φ : A⟦X⟧ →ₐ[A] B) (f : Polynomial A) :
    φ (f : A⟦X⟧) = Polynomial.aeval (φ X) f := by
  have : φ.comp (Polynomial.coeToPowerSeries.algHom A) = Polynomial.aeval (φ X) :=
    Polynomial.algHom_ext (by simp)
  exact DFunLike.congr_fun this f

/-- Evaluating a polynomial at a power series `f` and taking the constant coefficient is
evaluating it at the constant coefficient of `f`. -/
@[simp]
theorem constantCoeff_polynomial_aeval (f : A⟦X⟧) (p : Polynomial A) :
    constantCoeff (Polynomial.aeval f p) = p.eval (constantCoeff f) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, algebraMap_eq, constantCoeff_comp_C,
    Polynomial.eval₂_id]

/-- Evaluating `P(b + X ^ N * g)` at `g` via the shifted Taylor polynomial
`T = (P.taylor b)(X ^ N * Y)`. -/
theorem aeval_taylor_comp_X_pow_mul {R : Type*} [CommSemiring R] (P : Polynomial (Polynomial R))
    (b : Polynomial R) (N : ℕ) (g : R⟦X⟧) :
    Polynomial.aeval g ((P.taylor b).comp (Polynomial.C (Polynomial.X ^ N) * Polynomial.X)) =
      Polynomial.aeval ((b : R⟦X⟧) + X ^ N * g) P := by
  have hcomp :
      Polynomial.aeval g ((P.taylor b).comp (Polynomial.C (Polynomial.X ^ N) * Polynomial.X)) =
      Polynomial.aeval (Polynomial.aeval g (Polynomial.C (Polynomial.X ^ N) * Polynomial.X))
        (P.taylor b) :=
    Polynomial.aeval_comp g
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_polynomial_powerSeries,
    Polynomial.coe_pow, Polynomial.coe_X] at hcomp
  rw [hcomp, Polynomial.taylor_apply, Polynomial.aeval_comp, map_add, Polynomial.aeval_X,
    Polynomial.aeval_C, algebraMap_polynomial_powerSeries, add_comm]

/-- From `aeval g T = 0` and divisibility of `T.coeff k` for `k ≥ 1` by `X ^ m`, deduce that
`X ^ m` divides `T.coeff 0`. -/
theorem X_pow_dvd_coeff_zero_of_aeval_eq_zero {R : Type*} [CommSemiring R]
    {T : Polynomial (Polynomial R)} {g : R⟦X⟧} {m : ℕ} (hT : Polynomial.aeval g T = 0)
    (hdvd : ∀ k, 1 ≤ k → Polynomial.X ^ m ∣ T.coeff k) :
    Polynomial.X ^ m ∣ T.coeff 0 := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  have hev := congrArg (coeff i) hT
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_zero] at hev
  have hrest : ∀ k ∈ Finset.range (T.natDegree + 1), k ≠ 0 →
      coeff i (algebraMap (Polynomial R) R⟦X⟧ (T.coeff k) * g ^ k) = 0 := by
    intro k _ hk0
    obtain ⟨q, hq⟩ := hdvd k (Nat.pos_of_ne_zero hk0)
    rw [algebraMap_polynomial_powerSeries, hq, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, mul_assoc, coeff_X_pow_mul', ite_eq_right (not_le.mpr hi)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos T.natDegree)),
    Finset.sum_eq_zero (fun k hk ↦ by
      simp only [Algebra.smul_def]
      exact hrest k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1),
    add_zero, Algebra.smul_def, pow_zero, mul_one, algebraMap_polynomial_powerSeries,
    Polynomial.coeff_coe] at hev
  exact hev

end AlgHom

section Aeval

variable {R S : Type*} [CommRing R] [CommRing S] [UniformSpace R] [UniformSpace S]
  [IsUniformAddGroup R] [IsTopologicalSemiring R] [IsUniformAddGroup S] [T2Space S]
  [CompleteSpace S] [IsTopologicalRing S] [IsLinearTopology S S] [Algebra R S]
  [ContinuousSMul R S] {a : S}

/-- Evaluation at `a` sends `X` to `a`. -/
@[simp]
theorem aeval_X (ha : HasEval a) : aeval ha (X : R⟦X⟧) = a := by
  rw [← Polynomial.coe_X, aeval_coe, Polynomial.aeval_X]

/-- Evaluation at `a` sends a constant to its image in `S`. -/
@[simp]
theorem aeval_C (ha : HasEval a) (r : R) : aeval ha (C r) = algebraMap R S r := by
  rw [← Polynomial.coe_C, aeval_coe, Polynomial.aeval_C]

/-- A power series whose coefficients are the images `algebraMap A R (c n)` of scalars from a ring
`A` acting compatibly on `R` and `S` evaluates at `a` to the sum of the series `∑ c n • aⁿ`. -/
theorem hasSum_smul_pow_aeval {A : Type*} [CommSemiring A] [Algebra A R] [Module A S]
    [IsScalarTower A R S] (ha : HasEval a) {f : R⟦X⟧} {c : ℕ → A}
    (hc : ∀ n, coeff n f = algebraMap A R (c n)) :
    HasSum (fun n ↦ c n • a ^ n) (aeval ha f) := by
  convert hasSum_aeval ha f using 2 with n
  rw [hc, algebraMap_smul]

/-- A power series without constant term evaluates at `a` to a multiple of `a`. -/
theorem exists_aeval_eq_mul_of_constantCoeff_eq_zero (ha : HasEval a) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : ∃ c : S, aeval ha f = a * c := by
  obtain ⟨g, rfl⟩ := X_dvd_iff.2 hf
  exact ⟨_, by rw [map_mul, aeval_X]⟩

/-- A power series without constant term evaluates at a point `a` of an ideal `I` to an element
of `I`. -/
theorem aeval_mem_of_constantCoeff_eq_zero (ha : HasEval a) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) {I : Ideal S} (haI : a ∈ I) : aeval ha f ∈ I := by
  obtain ⟨c, hc⟩ := exists_aeval_eq_mul_of_constantCoeff_eq_zero ha hf
  exact hc ▸ I.mul_mem_right c haI

/-- A power series without constant term evaluates at a topologically nilpotent `a` to a
topologically nilpotent element. -/
theorem isTopologicallyNilpotent_aeval_of_constantCoeff_eq_zero (ha : HasEval a) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : IsTopologicallyNilpotent (aeval ha f) := by
  obtain ⟨c, hc⟩ := exists_aeval_eq_mul_of_constantCoeff_eq_zero ha hf
  exact hc ▸ IsTopologicallyNilpotent.mul_right ha c

/-- Evaluating the rescaled series `f(r X)` at `a` is evaluating `f` at `r • a`. -/
theorem aeval_rescale (ha : HasEval a) (r : R) (hra : HasEval (r • a)) (f : R⟦X⟧) :
    aeval ha (rescale r f) = aeval hra f := by
  refine (hasSum_aeval ha (rescale r f)).unique ?_
  convert hasSum_aeval hra f using 2 with d
  rw [coeff_rescale, smul_pow, smul_smul, mul_comm]

end Aeval

section LinearFactor

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [T2Space A] [CompleteSpace A] [IsLinearTopology A A] {c : A}

/-- The quotient of a power series `f` on division by `X - C c`, at a point `c` where power series
can be evaluated: its `n`-th coefficient is the value at `c` of the tail `∑ₖ f_{n+1+k} X^k` of `f`.
The remainder is the constant `f(c)`; see `PowerSeries.X_sub_C_mul_divXSubC_add_C_aeval`. -/
noncomputable def divXSubC (hc : HasEval c) (f : A⟦X⟧) : A⟦X⟧ :=
  mk fun n ↦ aeval hc (mk fun k ↦ coeff (n + 1 + k) f)

/-- The `n`-th coefficient of the quotient is the value at `c` of the shifted tail
`∑ₖ f_{n+1+k} X^k` of `f`. -/
@[simp]
theorem coeff_divXSubC (hc : HasEval c) (f : A⟦X⟧) (n : ℕ) :
    coeff n (divXSubC hc f) = aeval hc (mk fun k ↦ coeff (n + 1 + k) f) :=
  coeff_mk _ _

/-- The coefficients of the quotient by `X - C c` are the explicit series
`∑ₖ f_{n+1+k} c^k`. -/
theorem hasSum_coeff_divXSubC (hc : HasEval c) (f : A⟦X⟧) (n : ℕ) :
    HasSum (fun k ↦ coeff (n + 1 + k) f * c ^ k) (coeff n (divXSubC hc f)) := by
  simpa [smul_eq_mul] using hasSum_aeval hc (mk fun k ↦ coeff (n + 1 + k) f)

/-- The value at `c` of the tail `∑ₖ f_{n+k} X^k` of `f` is `fₙ + c * (∑ₖ f_{n+1+k} X^k)(c)`. -/
theorem aeval_mk_coeff_add (hc : HasEval c) (f : A⟦X⟧) (n : ℕ) :
    aeval hc (mk fun k ↦ coeff (n + k) f) =
      coeff n f + c * aeval hc (mk fun k ↦ coeff (n + 1 + k) f) := by
  have htail :
      (mk fun k ↦ coeff (n + k) f) = X * (mk fun k ↦ coeff (n + 1 + k) f) + C (coeff n f) := by
    refine (eq_X_mul_shift_add_const _).trans ?_
    simp [add_assoc, add_comm 1]
  simpa [add_comm] using congrArg (aeval hc) htail

/-- **Division by `X - C c`.** At a point `c` where power series can be evaluated,
`f = (X - C c) * q + C (f(c))` with `q = divXSubC hc f`. -/
@[simp]
theorem X_sub_C_mul_divXSubC_add_C_aeval (hc : HasEval c) (f : A⟦X⟧) :
    (X - C c) * divXSubC hc f + C (aeval hc f) = f := by
  have hf : (mk fun k ↦ coeff (0 + k) f) = f := by ext; simp
  ext (_ | n)
  · have h := aeval_mk_coeff_add hc f 0
    rw [hf] at h
    simp [sub_mul, divXSubC, h]
  · simp [sub_mul, aeval_mk_coeff_add hc f (n + 1)]

/-- A power series vanishing at `c` factors as `f = (X - C c) * divXSubC hc f`. -/
theorem X_sub_C_mul_divXSubC (hc : HasEval c) {f : A⟦X⟧} (hf : aeval hc f = 0) :
    (X - C c) * divXSubC hc f = f := by
  simpa [hf] using X_sub_C_mul_divXSubC_add_C_aeval hc f

/-- **Divisibility by a linear factor is vanishing at its root.** At a point `c` where power
series can be evaluated, a power series is divisible by `X - C c` exactly when its value at `c` is
zero; the quotient is `PowerSeries.divXSubC hc f`. -/
theorem X_sub_C_dvd_iff_aeval_eq_zero (hc : HasEval c) (f : A⟦X⟧) :
    (X - C c) ∣ f ↔ aeval hc f = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp
  · exact fun hf ↦ ⟨_, (X_sub_C_mul_divXSubC hc hf).symm⟩

end LinearFactor

end PowerSeries
