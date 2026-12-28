/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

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
* `PowerSeries.eval₂_map` and `PowerSeries.eval₂_C_X`: evaluation of a mapped power series and
  evaluating a power series at `X` through `PowerSeries.C`.
* `PowerSeries.algHom_coe_eq_aeval`: any algebra map out of `A⟦X⟧`, continuous or not, restricts
  on polynomials to the polynomial evaluation at the image of `X`.
* `PowerSeries.mk_coe_eq_aeval`: in particular the quotient map by an ideal sends a polynomial to
  its value at the class of `X`.
* `PowerSeries.constantCoeff_polynomial_aeval`: the constant coefficient of a polynomial evaluated
  at a power series `f` is the polynomial evaluated at the constant coefficient of `f`.
* `PowerSeries.aeval_taylor_comp_X_pow_mul`: evaluating the shifted Taylor polynomial
  `(P.taylor b)(X ^ N * Y)` at `g` equals evaluating `P` at `b + X ^ N * g`.
* `PowerSeries.X_pow_dvd_coeff_zero_of_aeval_eq_zero`: if `aeval g T = 0` and `X ^ m` divides
  `T.coeff k` for all `k ≥ 1`, then `X ^ m` divides `T.coeff 0`.
* `PowerSeries.aeval_X`, `PowerSeries.aeval_C`: the values of evaluation on the generators.
* `PowerSeries.hasSum_smul_pow_aeval`: the series expansion of the evaluation of a power series
  whose coefficients come from a scalar ring.
* `PowerSeries.exists_aeval_eq_aeval_trunc_add_pow_mul`: a series evaluates at `a` to the value of
  its truncation below `n`, up to a multiple of `a ^ n`.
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
* `PowerSeries.X_sub_C_mul_divXSubC_eq_iff_aeval_eq_zero`: the factorization `f = (X - C c) * q`
  holds exactly when `f(c) = 0`.
* `PowerSeries.X_sub_C_dvd_iff_aeval_eq_zero`: divisibility by `X - C c` is vanishing at `c`.
* `PowerSeries.ringHom_coe_eq_eval₂`, `PowerSeries.ringHom_ext_of_mem`: a ring homomorphism out of
  `R⟦X⟧` is polynomial evaluation on polynomials, and it is determined by the constants and the
  image of `X` when that image lies in an ideal for which the target is Hausdorff.
* `PowerSeries.subset_range_of_forall_exists`: successive approximation, for the image of a ring
  homomorphism out of `R⟦X⟧`.
* `PowerSeries.adicEval₂Hom`: evaluation along `φ : R →+* S` at a point `a` of an ideal `I` for
  which `S` is complete, with no topology in its statement; `PowerSeries.eq_adicEval₂Hom` says it
  is the only ring homomorphism with `C r ↦ φ r` and `X ↦ a`,
  `PowerSeries.comp_adicEval₂Hom` that it commutes with ring homomorphisms, and
  `PowerSeries.adicEval₂Hom_sub_sum_mem` that modulo `I ^ n` it is the value of the truncation
  below degree `n`.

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
/-- For a Hausdorff uniform ring `R`, evaluating a power series `f ∈ R⟦X⟧` at `X` through
`PowerSeries.C`, with `R⟦X⟧` carrying the coefficientwise topology, recovers `f`. The ring `R`
need not be complete or a topological ring. -/
@[simp]
theorem eval₂_C_X {R : Type*} [CommRing R] [UniformSpace R] [T2Space R] (f : R⟦X⟧) :
    eval₂ C (X : R⟦X⟧) f = f := by
  have hC : (C : R →+* R⟦X⟧) = MvPowerSeries.C := RingHom.ext fun _ ↦ C_apply
  have hX : (fun _ : Unit ↦ (X : R⟦X⟧)) = MvPowerSeries.X := funext fun _ ↦ X_apply
  rw [eval₂, hC, hX]
  exact MvPowerSeries.eval₂_C_X f

section AlgHom

variable {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- An `A`-algebra map out of `A⟦X⟧` restricts on polynomials to evaluation at the image of `X`.
No continuity is assumed. -/
theorem algHom_coe_eq_aeval (φ : A⟦X⟧ →ₐ[A] B) (f : Polynomial A) :
    φ (f : A⟦X⟧) = Polynomial.aeval (φ X) f := by
  have : φ.comp (Polynomial.coeToPowerSeries.algHom A) = Polynomial.aeval (φ X) :=
    Polynomial.algHom_ext (by simp)
  exact DFunLike.congr_fun this f

/-- The quotient map of `A⟦X⟧` by an ideal `J` sends a polynomial `f` to its value at the class
of `X`. -/
theorem mk_coe_eq_aeval {A : Type*} [CommRing A] (J : Ideal A⟦X⟧) (f : Polynomial A) :
    Ideal.Quotient.mk J (f : A⟦X⟧) = Polynomial.aeval (Ideal.Quotient.mk J X) f := by
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using algHom_coe_eq_aeval (Ideal.Quotient.mkₐ A J) f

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

/-- A power series evaluates at `a` to the value of its truncation below `n`, up to a multiple of
`a ^ n`. -/
theorem exists_aeval_eq_aeval_trunc_add_pow_mul (ha : HasEval a) (f : R⟦X⟧) (n : ℕ) :
    ∃ c : S, aeval ha f = Polynomial.aeval a (trunc n f) + a ^ n * c := by
  refine ⟨aeval ha (mk fun i ↦ coeff (i + n) f), ?_⟩
  conv_lhs => rw [f.eq_X_pow_mul_shift_add_trunc n]
  rw [map_add, map_mul, map_pow, aeval_X, aeval_coe, add_comm]

/-- A power series without constant term evaluates at `a` to a multiple of `a`. -/
theorem exists_aeval_eq_mul_of_constantCoeff_eq_zero (ha : HasEval a) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : ∃ c : S, aeval ha f = a * c := by
  simpa [aeval_trunc, hf] using exists_aeval_eq_aeval_trunc_add_pow_mul ha f 1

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

/-- A power series factors as `f = (X - C c) * divXSubC hc f` exactly when it vanishes at `c`.
This is the power-series analogue of Mathlib's `Polynomial.mul_divByMonic_eq_iff_isRoot`. -/
theorem X_sub_C_mul_divXSubC_eq_iff_aeval_eq_zero (hc : HasEval c) (f : A⟦X⟧) :
    (X - C c) * divXSubC hc f = f ↔ aeval hc f = 0 := by
  refine ⟨fun h ↦ ?_, fun hf ↦ by simpa [hf] using X_sub_C_mul_divXSubC_add_C_aeval hc f⟩
  rw [← h]
  simp

/-- **Divisibility by a linear factor is vanishing at its root.** At a point `c` where power
series can be evaluated, a power series is divisible by `X - C c` exactly when its value at `c` is
zero; the quotient is `PowerSeries.divXSubC hc f`. -/
theorem X_sub_C_dvd_iff_aeval_eq_zero (hc : HasEval c) (f : A⟦X⟧) :
    (X - C c) ∣ f ↔ aeval hc f = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp
  · exact fun hf ↦ ⟨_, ((X_sub_C_mul_divXSubC_eq_iff_aeval_eq_zero hc f).2 hf).symm⟩

end LinearFactor

section AdicComplete

/-! ### Evaluation in an adically complete ring

Let `S` be complete for the `I`-adic filtration of an ideal `I`. A power series can be evaluated
along a ring homomorphism `φ : R →+* S` at any `a ∈ I`, without choosing topologies: this is
`PowerSeries.eval₂` for the discrete topology on `R` and the `I`-adic topology on `S`. The result
is the unique ring homomorphism with `C r ↦ φ r` and `X ↦ a`, and uniqueness holds among all ring
homomorphisms, continuous or not, as soon as the target is `I`-adically Hausdorff. -/

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- A ring homomorphism out of `R⟦X⟧` restricts on polynomials to evaluation at the image of `X`
along its restriction to the constants. No continuity is assumed. -/
theorem ringHom_coe_eq_eval₂ (ψ : R⟦X⟧ →+* S) (f : Polynomial R) :
    ψ (f : R⟦X⟧) = f.eval₂ (ψ.comp C) (ψ X) := by
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂]

/-- **Ring homomorphisms out of `R⟦X⟧` are determined by the constants and `X`** when `X` goes to
an ideal `I` for which the target is Hausdorff. No continuity is assumed. -/
theorem ringHom_ext_of_mem {I : Ideal S} [IsHausdorff I S] {ψ χ : R⟦X⟧ →+* S}
    (hC : ψ.comp C = χ.comp C) (hX : ψ X = χ X) (hI : ψ X ∈ I) : ψ = χ :=
  MvPowerSeries.ringHom_ext_of_mem (σ := Unit) hC (fun _ ↦ hX) fun _ ↦ hI

/-- **Successive approximation by power series.** Let `S` be Hausdorff for the ideal generated by
`ψ X`, where `ψ : R⟦X⟧ →+* S`. If every element of `T ⊆ S` is the image of a constant up to
`ψ X` times an element of `T`, then `T` lies in the image of `ψ`. No continuity is assumed. -/
theorem subset_range_of_forall_exists (ψ : R⟦X⟧ →+* S) [IsHausdorff (Ideal.span {ψ X}) S]
    {T : Set S} (h : ∀ y ∈ T, ∃ r, ∃ z ∈ T, y = ψ (C r) + ψ X * z) : T ⊆ Set.range ψ := by
  choose! r z hz hy using h
  -- the coefficients of the series attached to `y` are the constants of the successive remainders
  let g (y : S) : R⟦X⟧ := mk fun n ↦ r (z^[n] y)
  have hg (y : S) : g y = C (r y) + X * g (z y) := by
    ext n
    cases n <;> simp [g, coeff_succ_X_mul, Function.iterate_succ_apply]
  have hdvd (n : ℕ) : ∀ y ∈ T, ψ X ^ n ∣ y - ψ (g y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hyT
      obtain ⟨t, ht⟩ := ih (z y) (hz y hyT)
      refine ⟨t, ?_⟩
      have hyz := hy y hyT
      rw [hg y, map_add, map_mul]
      linear_combination hyz + ψ X * ht
  refine fun y hyT ↦ ⟨g y, (sub_eq_zero.mp (IsHausdorff.haus (I := Ideal.span {ψ X}) ‹_› _
    fun n ↦ ?_)).symm⟩
  rw [SModEq.zero, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton]
  exact hdvd n y hyT

/-- **Evaluation of power series in an adically complete ring.** For `S` complete for the
`I`-adic filtration, `φ : R →+* S` and `a ∈ I`, the ring homomorphism `R⟦X⟧ →+* S` sending
`∑ rₙ Xⁿ` to the `I`-adically convergent sum `∑ φ(rₙ) aⁿ`. It is characterized by
`C r ↦ φ r` and `X ↦ a` (`PowerSeries.eq_adicEval₂Hom`). It is `PowerSeries.eval₂Hom` for the
discrete topology on `R` and the `I`-adic topology on `S`; no topology appears in its
statement. -/
noncomputable def adicEval₂Hom (φ : R →+* S) (I : Ideal S) [IsAdicComplete I S] {a : S}
    (ha : a ∈ I) : R⟦X⟧ →+* S :=
  letI : WithIdeal S := ⟨I⟩
  letI : UniformSpace R := ⊥
  haveI : CompleteSpace S := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp ‹_›).1
  haveI : T2Space S := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp ‹_›).2
  eval₂Hom (φ := φ) continuous_of_discreteTopology
    (WithIdeal.isTopologicallyNilpotent_of_mem ha)

variable (φ : R →+* S) (I : Ideal S) [IsAdicComplete I S] {a : S} (ha : a ∈ I)

/-- On polynomials, evaluation in an adically complete ring is polynomial evaluation. -/
@[simp]
theorem adicEval₂Hom_coe (f : Polynomial R) : adicEval₂Hom φ I ha (f : R⟦X⟧) = f.eval₂ φ a := by
  simp [adicEval₂Hom, coe_eval₂Hom]

/-- Evaluation in an adically complete ring sends `C r` to `φ r`. -/
@[simp]
theorem adicEval₂Hom_C (r : R) : adicEval₂Hom φ I ha (C r) = φ r := by
  simpa using adicEval₂Hom_coe φ I ha (Polynomial.C r)

/-- Evaluation in an adically complete ring restricts to `φ` on the constants. -/
theorem adicEval₂Hom_comp_C : (adicEval₂Hom φ I ha).comp C = φ :=
  RingHom.ext (adicEval₂Hom_C φ I ha)

/-- Evaluation in an adically complete ring at `a` sends `X` to `a`. -/
@[simp]
theorem adicEval₂Hom_X : adicEval₂Hom φ I ha X = a := by
  simpa using adicEval₂Hom_coe φ I ha Polynomial.X

/-- **Uniqueness of evaluation.** A ring homomorphism `R⟦X⟧ →+* S` restricting to `φ` on the
constants and sending `X` to `a ∈ I` is evaluation at `a`. No continuity is assumed. -/
theorem eq_adicEval₂Hom {ψ : R⟦X⟧ →+* S} (hC : ψ.comp C = φ) (hX : ψ X = a) :
    ψ = adicEval₂Hom φ I ha :=
  ringHom_ext_of_mem (I := I) (by rw [hC, adicEval₂Hom_comp_C]) (by rw [hX, adicEval₂Hom_X])
    (hX ▸ ha)

/-- Evaluation commutes with ring homomorphisms: for `ψ : S →+* T` with `T` complete for the
`J`-adic filtration and `ψ a ∈ J`, applying `ψ` to the value at `a` along `φ` is the value at
`ψ a` along `ψ.comp φ`. No compatibility of `ψ` with `I` and `J` is needed. -/
theorem comp_adicEval₂Hom (ψ : S →+* T) (J : Ideal T) [IsAdicComplete J T] (hψa : ψ a ∈ J) :
    ψ.comp (adicEval₂Hom φ I ha) = adicEval₂Hom (ψ.comp φ) J hψa :=
  eq_adicEval₂Hom _ J hψa (by rw [RingHom.comp_assoc, adicEval₂Hom_comp_C])
    (by rw [RingHom.comp_apply, adicEval₂Hom_X])

/-- **Truncation of evaluation.** Modulo `I ^ n`, the value at `a ∈ I` of a power series is the
value of its truncation below degree `n`. -/
theorem adicEval₂Hom_sub_sum_mem (f : R⟦X⟧) (n : ℕ) :
    adicEval₂Hom φ I ha f - ∑ i ∈ Finset.range n, φ (coeff i f) * a ^ i ∈ I ^ n := by
  have h := congrArg (adicEval₂Hom φ I ha) (eq_X_pow_mul_shift_add_trunc n f)
  rw [map_add, map_mul, map_pow, adicEval₂Hom_X, adicEval₂Hom_coe,
    eval₂_trunc_eq_sum_range] at h
  rw [h, add_sub_cancel_right]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ha n)

end AdicComplete

end PowerSeries
