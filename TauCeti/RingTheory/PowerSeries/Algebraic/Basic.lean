/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Algebra.Polynomial.CommonXPower
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.LinearAlgebra.Dual.DoubleDual
import TauCeti.RingTheory.HahnSeries.PowerSeries
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Closure properties of algebraic power series

A power series `g` over a commutative ring `R` is *algebraic* if `P(X, g) = 0` for some nonzero
polynomial `P` with coefficients in `R[X]`, in Mathlib's terms `IsAlgebraic R[X] g`. Over a domain,
the algebraic series form a subalgebra, Mathlib's `Subalgebra.algebraicClosure R[X] R⟦X⟧`. This file
shows that they contain the rational series, that they are also preserved by rescaling, inversion,
substitution and differentiation, and that algebraicity does not change when the coefficients are
extended.

The usual argument for the derivative differentiates `P(X, g) = 0` to `P_X(X, g) + P_Y(X, g) g' = 0`
and takes `P` of least degree, so that `P_Y(X, g) ≠ 0` in characteristic `0`. Here the
characteristic is arbitrary: over a perfect field, an equation with `P_X = P_Y = 0` is the `p`-th
power of a smaller one.

## Main results

* `PowerSeries.isAlgebraic_of_mul_eq`: a rational series, `f * Q = P` for polynomials `P` and
  `Q ≠ 0`, is algebraic, over any commutative ring.
* `PowerSeries.isAlgebraic_coe_iff`: over a field, a series is algebraic over `K(X)` in `K⸨X⸩` if
  and only if it is algebraic over `K[X]`.
* `PowerSeries.isAlgebraic_map_algebraMap_iff`: for a nontrivial torsion-free algebra `S` over a
  domain `R`, a series over `R` is algebraic over `S[X]` if and only if it is algebraic over `R[X]`.
* `PowerSeries.isAlgebraic_rescale`: `g(a X)` is algebraic if `g` is, over any commutative ring.
* `PowerSeries.isAlgebraic_inv`: `g⁻¹` is algebraic if `g` is, over a field.
* `PowerSeries.isAlgebraic_subst`: `g(h)` is algebraic if `g` and `h` are and `h` has zero constant
  coefficient, over a domain.
* `PowerSeries.exists_aeval_eq_zero_aeval_derivative_ne_zero_of_isAlgebraic`: over every field, an
  algebraic series `f` is a root of some `P` with `P_Y(X, f) ≠ 0`.
* `PowerSeries.isAlgebraic_derivative`: `d⁄dX g` is algebraic if `g` is, over any domain.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, 2nd ed., Cambridge University Press, 2024,
  Definition 6.1.1 and the algebraicity of rational series, p. 174, (6.12) and the proof of
  Theorem 6.3.3.
* M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Theorem 6.3.

Adapted in part from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
`COMB/DFinite/RationalHadamard.lean` and `COMB/DFinite/Algebraic.lean`, where the coefficients are
in a field, of characteristic `0` for the derivative.
-/

public section

open scoped Polynomial LaurentSeries RatFunc

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- A rational series is algebraic: if `f * Q = P` for polynomials `P` and `Q ≠ 0` over a
commutative ring, then `f` is algebraic, since it is a root of the nonzero polynomial `Q Y - P`.
The constant coefficient of `Q` may be zero. -/
theorem isAlgebraic_of_mul_eq {f : R⟦X⟧} {P Q : R[X]} (hQ : Q ≠ 0) (h : f * (Q : R⟦X⟧) = P) :
    IsAlgebraic R[X] f := by
  refine ⟨Polynomial.C Q * Polynomial.X - Polynomial.C P, fun h0 ↦ hQ ?_, ?_⟩
  · simpa [Polynomial.coeff_C] using congrArg (fun p : R[X][X] ↦ p.coeff 1) h0
  · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      algebraMap_polynomial_powerSeries, algebraMap_polynomial_powerSeries, ← h, mul_comm, sub_self]

/-- A power series over a field `K` is algebraic over the field `K(X)`, inside the field `K⸨X⸩` of
Laurent series, if and only if it is algebraic over `K[X]`. -/
@[simp]
theorem isAlgebraic_coe_iff {K : Type*} [Field K] {f : K⟦X⟧} :
    IsAlgebraic K⟮X⟯ (f : K⸨X⸩) ↔ IsAlgebraic K[X] f :=
  (IsFractionRing.isAlgebraic_iff K[X] K⟮X⟯ K⸨X⸩).symm.trans
    (isAlgebraic_algebraMap_iff (IsFractionRing.injective K⟦X⟧ K⸨X⸩))

/-! ### Coefficient rings -/

/-- Let `P(X, Y)` be a polynomial over `S` and `g` a series with coefficients in `R`. Applying an
`R`-linear map `l : S → A` to the coefficients of `P` gives a polynomial `Q(X, Y)` over `A`, and
the coefficients of `Q(X, g)` are the images under `l` of those of `P(X, g)`. -/
private theorem exists_coeff_aeval_map_eq {S A : Type*} [CommRing S] [Algebra R S]
    [CommRing A] [Algebra R A] (l : S →ₗ[R] A) (g : R⟦X⟧) (P : S[X][X]) :
    ∃ Q : A[X][X], (∀ i n, (Q.coeff i).coeff n = l ((P.coeff i).coeff n)) ∧
      ∀ n, coeff n (Polynomial.aeval (map (algebraMap R A) g) Q) =
        l (coeff n (Polynomial.aeval (map (algebraMap R S) g) P)) := by
  -- Apply `l` to the coefficients of the coefficients of `P`, through `PolynomialModule.map`.
  let Φ : S[X] →ₗ[R] A[X] := PolynomialModule.equivPolynomial.toLinearMap ∘ₗ
    PolynomialModule.map R l ∘ₗ PolynomialModule.equivPolynomial.symm.toLinearMap
  let Q : A[X][X] := PolynomialModule.equivPolynomial
    (PolynomialModule.map R Φ (PolynomialModule.equivPolynomial.symm P))
  have hQ (i n : ℕ) : (Q.coeff i).coeff n = l ((P.coeff i).coeff n) := rfl
  have hQdeg : Q.natDegree < P.natDegree + 1 :=
    Nat.lt_succ_of_le <| Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ by
      ext n
      rw [hQ, Polynomial.coeff_eq_zero_of_natDegree_lt hi, Polynomial.coeff_zero, map_zero,
        Polynomial.coeff_zero]
  refine ⟨Q, hQ, fun n ↦ ?_⟩
  rw [Polynomial.aeval_eq_sum_range (p := P), Polynomial.aeval_eq_sum_range' hQdeg]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, ← map_pow, ← map_pow,
    algebraMap_polynomial_powerSeries, algebraMap_polynomial_powerSeries, coeff_mul, coeff_mul,
    map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, hQ, coeff_map, coeff_map, mul_comm,
    mul_comm _ (algebraMap R S _), ← Algebra.smul_def, ← Algebra.smul_def, map_smul]

/-- Applying a linear map `l` to the coefficients of an equation `P(X, g) = 0` over `S` gives an
equation for `g` over `A`. It is nonzero if `l` does not kill all the coefficients of `P`. -/
private theorem isAlgebraic_map_of_linearMap {S A : Type*} [CommRing S] [Algebra R S]
    [CommRing A] [Algebra R A] (l : S →ₗ[R] A) {g : R⟦X⟧} {P : S[X][X]}
    (hPg : Polynomial.aeval (map (algebraMap R S) g) P = 0) {i j : ℕ}
    (hl : l ((P.coeff i).coeff j) ≠ 0) : IsAlgebraic A[X] (map (algebraMap R A) g) := by
  obtain ⟨Q, hQ, hQg⟩ := exists_coeff_aeval_map_eq l g P
  refine ⟨Q, fun hQ0 ↦ hl ?_, ?_⟩
  · rw [← hQ i j, hQ0, Polynomial.coeff_zero, Polynomial.coeff_zero]
  · ext n
    rw [hQg, hPg, map_zero, map_zero, map_zero]

/-- **Algebraicity does not depend on the coefficient ring.** Let `R` be a domain and `S` a
nontrivial commutative `R`-algebra which is torsion-free as an `R`-module, for instance a field
extension of a field. A series with coefficients in `R` is algebraic over `S[X]` if and only if it
is algebraic over `R[X]`. The extension need not be algebraic. -/
theorem isAlgebraic_map_algebraMap_iff [IsDomain R] {S : Type*} [CommRing S] [Nontrivial S]
    [Algebra R S] [Module.IsTorsionFree R S] {g : R⟦X⟧} :
    IsAlgebraic S[X] (map (algebraMap R S) g) ↔ IsAlgebraic R[X] g := by
  refine ⟨fun ⟨P, hP, hPg⟩ ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨l, hl⟩ := TauCeti.Module.Dual.exists_linearMap_fractionRing_ne_zero (R := R)
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP))
    -- `g` is algebraic over `A[X]` for the fraction field `A` of `R`, which is algebraic over `R`.
    let A := FractionRing R
    have hA : IsAlgebraic A[X] (map (algebraMap R A) g) := isAlgebraic_map_of_linearMap l hPg hl
    have := IsLocalization.isAlgebraic A (nonZeroDivisors R)
    let : Algebra R[X] A[X] := Polynomial.algebra R A
    have : IsScalarTower R[X] A[X] A⟦X⟧ := .of_algebraMap_eq fun p ↦ by
      simp [Polynomial.algebraMap_def, algebraMap_apply']
    let φ : R⟦X⟧ →ₐ[R[X]] A⟦X⟧ :=
      { map (algebraMap R A) with commutes' := fun p ↦ by simp [algebraMap_apply'] }
    exact (isAlgebraic_algHom_iff φ (map_injective _ (FaithfulSMul.algebraMap_injective R A))).mp
      (hA.restrictScalars R[X])
  · exact hg.ringHom_of_comp_eq (Polynomial.mapRingHom (algebraMap R S)) (map (algebraMap R S))
      (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective R S))
      (RingHom.ext fun p ↦ by simp)

/-! ### Rescaling, inverses and substitution -/

/-- The rescaled series `g(a X)` of an algebraic series `g` is algebraic, for every `a`, over every
commutative ring. If `P(X, g) = 0` and not all coefficients of `P` are divisible by `X`, then
`P(a X, Y)` is a nonzero equation for `g(a X)`, also for `a = 0`. -/
theorem isAlgebraic_rescale (a : R) {g : R⟦X⟧} (hg : IsAlgebraic R[X] g) :
    IsAlgebraic R[X] (rescale a g) := by
  obtain ⟨P, hP, hPg⟩ := hg
  -- Divide `P` by the largest power of `X` that divides all coefficients.
  obtain ⟨m, q, hq, j, -, hj⟩ :=
    TauCeti.Polynomial.exists_common_X_pow_factor Set.univ P.coeff
      ⟨P.natDegree, Set.mem_univ _, Polynomial.leadingCoeff_ne_zero.mpr hP⟩
  let Q : R[X][X] := ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (q i)
  have hPQ : P = Polynomial.C (Polynomial.X ^ m) * Q := by
    conv_lhs => rw [P.as_sum_range]
    simp only [Q, Finset.mul_sum, Polynomial.C_mul_monomial]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hq i (Set.mem_univ i)]
  have hQg : Polynomial.aeval g Q = 0 := by
    rw [hPQ, map_mul, Polynomial.aeval_C, algebraMap_polynomial_powerSeries,
      Polynomial.coe_pow, Polynomial.coe_X] at hPg
    exact X_pow_mul_cancel (hPg.trans (mul_zero _).symm)
  have hQj : (Q.coeff j).coeff 0 ≠ 0 := by
    have h : Polynomial.X ^ m * Q.coeff j = Polynomial.X ^ m * q j := by
      rw [← hq j (Set.mem_univ j), ← Polynomial.coeff_C_mul, ← hPQ]
    rwa [(Polynomial.isRegular_X_pow m).left h]
  -- Transport the equation for `g` along `X ↦ a X`.
  let φ := Polynomial.compRingHom (Polynomial.C a * Polynomial.X)
  refine ⟨Q.map φ, fun h ↦ hQj ?_, ?_⟩
  · have h := congrArg (fun p : R[X][X] ↦ (p.coeff j).coeff 0) h
    simpa [φ, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp] using h
  · have h : (algebraMap R[X] R⟦X⟧).comp φ = (rescale a).comp (algebraMap R[X] R⟦X⟧) := by
      refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_ <;> simp [φ, rescale_X, rescale_C]
    rw [← Polynomial.map_aeval_eq_aeval_map h, hQg, map_zero]

/-- The inverse of an algebraic series over a field is algebraic. When the constant coefficient is
`0` this is Mathlib's junk value `g⁻¹ = 0`. -/
theorem isAlgebraic_inv {K : Type*} [Field K] {g : K⟦X⟧} (hg : IsAlgebraic K[X] g) :
    IsAlgebraic K[X] g⁻¹ := by
  by_cases h : constantCoeff g = 0
  · rw [PowerSeries.inv_eq_zero.mpr h]
    exact isAlgebraic_zero
  · let : Invertible g := ⟨g⁻¹, PowerSeries.inv_mul_cancel g h, PowerSeries.mul_inv_cancel g h⟩
    exact hg.invOf

/-- Substituting an algebraic series with zero constant coefficient into an algebraic series over a
domain gives an algebraic series. For `h ≠ 0` the series `g(h)` is algebraic over the ring of all
algebraic series, since `h` is transcendental over the constants; algebraicity is transitive. -/
theorem isAlgebraic_subst [IsDomain R] {g h : R⟦X⟧} (hg : IsAlgebraic R[X] g)
    (hh : IsAlgebraic R[X] h) (hh0 : constantCoeff h = 0) : IsAlgebraic R[X] (g.subst h) := by
  have hs : HasSubst h := .of_constantCoeff_zero' hh0
  rcases eq_or_ne h 0 with rfl | hne
  · have h0 : g.subst (0 : R⟦X⟧) = algebraMap R[X] R⟦X⟧ (Polynomial.C (constantCoeff g)) := by
      rw [subst_zero_eq_C_constantCoeff, Algebra.algebraMap_self, MvPowerSeries.map_id,
        RingHom.id_apply, ← C_apply, algebraMap_polynomial_powerSeries, Polynomial.coe_C]
    rw [h0]
    exact isAlgebraic_algebraMap _
  -- Polynomials in `h` are algebraic, and `p ↦ p(h)` is injective since `h` is transcendental.
  let A := Subalgebra.algebraicClosure R[X] R⟦X⟧
  let h' : A := ⟨h, hh⟩
  have hval (p : R[X]) : (Polynomial.aeval h' p : R⟦X⟧) = Polynomial.aeval h p :=
    Polynomial.aeval_algHom_apply (A.val.restrictScalars R) h' p |>.symm
  have hinj : Function.Injective (Polynomial.aeval (R := R) h') := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ ?_
    by_contra hp0
    exact transcendental_of_constantCoeff_eq_zero hh0 hne ⟨p, hp0, by rw [← hval, hp]; rfl⟩
  have key : IsAlgebraic A (substAlgHom hs g) :=
    hg.ringHom_of_comp_eq (Polynomial.aeval (R := R) h').toRingHom
      (substAlgHom (R := R) hs).toRingHom hinj <|
      RingHom.ext fun p ↦ by simp [hval, A, substAlgHom_coe]
  rw [coe_substAlgHom] at key
  exact key.restrictScalars R[X]

/-! ### Derivatives -/

/-- Over a perfect field, an algebraic series is a root of a polynomial whose derivative in `Y`
does not vanish at the series. Starting from any equation `P`, pass to its derivative in `Y`, to its
derivative in `X`, or, when both derivatives are zero, to its `p`-th root. -/
private theorem exists_aeval_derivative_ne_zero {K : Type*} [Field K] [PerfectField K] {g : K⟦X⟧}
    (P : K[X][X]) (hP : P ≠ 0) (hPg : Polynomial.aeval g P = 0) :
    ∃ Q : K[X][X], Polynomial.aeval g Q = 0 ∧
      Polynomial.aeval g (Polynomial.derivative Q) ≠ 0 := by
  by_cases h₁ : Polynomial.aeval g (Polynomial.derivative P) = 0
  swap
  · exact ⟨P, hPg, h₁⟩
  have hd : P.natDegree ≠ 0 := fun hd ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.aeval_C,
      algebraMap_polynomial_powerSeries, Polynomial.coe_eq_zero_iff] at hPg
    exact hP (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hPg, map_zero])
  by_cases h₂ : Polynomial.derivative P = 0
  swap
  · have := Polynomial.natDegree_derivative_lt hd
    exact exists_aeval_derivative_ne_zero _ h₂ h₁
  -- `Q` differentiates the coefficients of `P`; by the chain rule `Q(X, g) = 0`.
  have hQg := derivative_aeval_polynomial g P
  have hQ (i : ℕ) :
      (PolynomialModule.equivPolynomial (Polynomial.derivative'.mapCoeffs P)).coeff i =
        Polynomial.derivative (P.coeff i) := rfl
  generalize PolynomialModule.equivPolynomial (Polynomial.derivative'.mapCoeffs P) = Q at hQg hQ
  rw [hPg, h₁, zero_mul, add_zero, map_zero, eq_comm] at hQg
  have hQdeg : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    fun i hi ↦ by rw [hQ, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]
  by_cases h₃ : Q = 0
  swap
  · rcases hQdeg.lt_or_eq with _ | heq
    · exact exists_aeval_derivative_ne_zero Q h₃ hQg
    · have hlead : Q.leadingCoeff = Polynomial.derivative P.leadingCoeff := by
        rw [Polynomial.leadingCoeff, heq, hQ, Polynomial.leadingCoeff]
      have : Q.leadingCoeff.natDegree < P.leadingCoeff.natDegree := by
        rw [hlead]
        refine Polynomial.natDegree_derivative_lt fun h ↦ h₃ (Polynomial.leadingCoeff_eq_zero.mp ?_)
        rw [hlead, Polynomial.derivative_of_natDegree_zero h]
      exact exists_aeval_derivative_ne_zero Q h₃ hQg
  -- All coefficients of `P` have derivative `0`, so `P` is a `p`-th power.
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  swap
  · have := CharP.charP_to_charZero K
    exact absurd (Polynomial.derivative_eq_zero.mp h₂) hd
  have := Fact.mk hprime
  have hcoeff (i : ℕ) : ∃ b, b ^ p = P.coeff i :=
    Polynomial.exists_pow_eq_of_derivative_eq_zero p
      (by rw [← hQ, h₃, AddMonoidAlgebra.coeff_zero, zero_apply])
      fun j ↦ (PerfectRing.bijective_frobenius (R := K) (p := p)).surjective _
  obtain ⟨S, hS⟩ := Polynomial.exists_pow_eq_of_derivative_eq_zero p h₂ hcoeff
  rw [← hS, map_pow] at hPg
  have : S.natDegree < P.natDegree := by
    rw [← hS, Polynomial.natDegree_pow] at hd ⊢
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hd)) hprime.one_lt
  exact exists_aeval_derivative_ne_zero S (ne_zero_pow hprime.ne_zero (hS ▸ hP))
    (pow_eq_zero_iff hprime.ne_zero |>.mp hPg)
termination_by (P.natDegree, P.leadingCoeff.natDegree)
decreasing_by all_goals (simp only [Prod.lex_iff]; omega)

/-- **Algebraic series are simple roots**: over every field `K`, an algebraic series `f` is a root
of some `P(X, Y)` over `K` with `P_Y(X, f) ≠ 0`. In characteristic `p` this says that no algebraic
series is inseparable over `K(X)`. -/
theorem exists_aeval_eq_zero_aeval_derivative_ne_zero_of_isAlgebraic {K : Type*} [Field K]
    {f : K⟦X⟧} (hf : IsAlgebraic K[X] f) :
    ∃ P : K[X][X], Polynomial.aeval f P = 0 ∧
      Polynomial.aeval f (Polynomial.derivative P) ≠ 0 := by
  -- Find `P` over the algebraic closure `L`, which is perfect.
  let L := AlgebraicClosure K
  obtain ⟨P₀, hP₀, hP₀f⟩ := (isAlgebraic_map_algebraMap_iff (S := L)).mpr hf
  obtain ⟨P, hP, hP'⟩ := exists_aeval_derivative_ne_zero P₀ hP₀ hP₀f
  -- Apply to `P` a `K`-linear map `l : L → K` that does not kill `P_Y(X, f)`.
  obtain ⟨n, hn⟩ := exists_coeff_ne_zero_iff_ne_zero.mpr hP'
  obtain ⟨l, hl⟩ := not_forall.mp ((Module.forall_dual_apply_eq_zero_iff K _).not.mpr hn)
  obtain ⟨Q, hQ, hQf⟩ := exists_coeff_aeval_map_eq l f P
  obtain ⟨Q', hQ', hQ'f⟩ := exists_coeff_aeval_map_eq l f (Polynomial.derivative P)
  have hQQ' : Q' = Polynomial.derivative Q := by
    ext i j
    simp only [hQ', Polynomial.coeff_derivative, ← Nat.cast_succ, ← nsmul_eq_mul',
      AddMonoidAlgebra.coeff_smul_apply, hQ, map_nsmul]
  simp only [Algebra.algebraMap_self, map_id, id_eq] at hQf hQ'f
  refine ⟨Q, ?_, fun h ↦ hl ?_⟩
  · ext n
    rw [hQf, hP, map_zero, map_zero, map_zero]
  · rw [← hQ'f, hQQ', h, map_zero]

/-- The derivative of an algebraic series over a domain is algebraic, in every characteristic. In
characteristic `p` the equation `P(X, g) = 0` has to be chosen with `P_Y(X, g) ≠ 0`, which is
possible after extending the coefficients to a perfect field. -/
theorem isAlgebraic_derivative [IsDomain R] {g : R⟦X⟧} (hg : IsAlgebraic R[X] g) :
    IsAlgebraic R[X] (d⁄dX g) := by
  let L := AlgebraicClosure (FractionRing R)
  have := FaithfulSMul.trans R (FractionRing R) L
  rw [← isAlgebraic_map_algebraMap_iff (S := L)] at hg ⊢
  obtain ⟨P, hP, hPg⟩ := id hg
  obtain ⟨P, hPg, hP'⟩ := exists_aeval_derivative_ne_zero P hP hPg
  have hQ := derivative_aeval_polynomial (map (algebraMap R L) g) P
  rw [hPg, map_zero] at hQ
  -- `P_Y(g) g' = -Q(g)`, where `P_Y(g) ≠ 0` and `Q(g)` are algebraic.
  have halg (S : L[X][X]) : IsAlgebraic L[X] (Polynomial.aeval (map (algebraMap R L) g) S) :=
    Algebra.adjoin_le (S := Subalgebra.algebraicClosure L[X] L⟦X⟧)
      (Set.singleton_subset_iff.mpr hg) (Polynomial.aeval_mem_adjoin_singleton L[X] _)
  rw [← derivative_map]
  refine (halg _).of_mul (mem_nonZeroDivisors_of_ne_zero hP') ?_
  rw [eq_neg_of_add_eq_zero_right hQ.symm]
  exact (halg _).neg

end PowerSeries
