/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Data.Fintype.Order
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import TauCeti.RingTheory.MvPolynomial.TotalDegreeValuation
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Valuation.Integral.Basic

/-!
# Elements of bounded degree in a finite extension of a polynomial ring

Let `k` be a field and `k[X]` a polynomial ring in finitely many variables. The polynomials of total
degree at most `m` form a finite-dimensional `k`-vector space. This file extends this to a ring `B`
that is finite over `k[X]`: the elements of `B` that are roots of monic polynomials whose
coefficients have total degree at most `m` lie in a finite-dimensional `k`-subspace, when `k` is
perfect and `B` is reduced and torsion-free over `k[X]`.

Over the fraction field of `k[X]` and for a separable extension, the bound on the coefficients says
that the element has a pole of bounded order at infinity, so its products with the elements of an
integral basis have traces of bounded degree; the traces are coordinates. A general finite extension
reduces to its separable part by raising to a power of the characteristic exponent, and a reduced
ring embeds in the product of the fraction fields of its quotients by the minimal primes.

## Main results

* `MvPolynomial.exists_forall_totalDegree_coeff_le`: the coefficients of a polynomial over a
  multivariate polynomial ring have bounded total degree.
* `MvPolynomial.exists_totalDegree_le_algebraMap_eq_trace_mul`: the trace of a product of two
  integral elements of bounded degree is a polynomial of bounded total degree.
* `MvPolynomial.fg_span_of_forall_exists_monic_of_isFractionRing`: finiteness in a finite extension
  of the fraction field.
* `MvPolynomial.fg_span_of_forall_exists_monic`: finiteness in a reduced ring, finite and
  torsion-free over the polynomial ring.
-/

public section

open Module nonZeroDivisors WithZero
open scoped Polynomial

namespace MvPolynomial

variable {ι k F L B : Type*} [Field k]

/-- The coefficients of a polynomial over a multivariate polynomial ring have bounded total
degree. -/
theorem exists_forall_totalDegree_coeff_le {σ R : Type*} [CommSemiring R]
    (Q : (MvPolynomial σ R)[X]) : ∃ m, ∀ i, (Q.coeff i).totalDegree ≤ m := by
  obtain ⟨m, hm⟩ := ((Finsupp.finite_range Q.coeff).image totalDegree).exists_le
  exact ⟨m, fun i ↦ hm _ (Set.mem_image_of_mem _ (Set.mem_range_self i))⟩

/-- If an element `x` of a finite extension of the fraction field `F` of `k[X]` is a root of a monic
polynomial with coefficients of total degree at most `m`, then `x` divided by the `m`-th power of an
element of total degree one is integral over the integers of the total degree valuation on `F`. -/
private theorem isIntegral_integer_inv_pow_mul [Field F] [Algebra (MvPolynomial ι k) F]
    [Ring L] [Algebra F L] [Algebra (MvPolynomial ι k) L] [IsScalarTower (MvPolynomial ι k) F L]
    {v : Valuation F ℤᵐ⁰}
    (hv : ∀ q : MvPolynomial ι k, v (algebraMap _ F q) = totalDegreeValuation ι k q)
    {t : F} (ht : v t = exp 1) {Q : (MvPolynomial ι k)[X]} {m : ℕ} (hQ : Q.Monic)
    (hQm : ∀ i, (Q.coeff i).totalDegree ≤ m) {x : L} (hx : Polynomial.aeval x Q = 0) :
    IsIntegral v.integer (algebraMap F L (t⁻¹ ^ m) * x) := by
  refine v.isIntegral_integer_algebraMap_mul (hQ.map (algebraMap _ F)) (fun i ↦ ?_)
    ((Polynomial.aeval_map_algebraMap F x Q).trans hx)
  rw [Polynomial.coeff_map, map_mul, hv, map_pow, map_inv₀, ht, inv_pow, ← exp_nsmul]
  refine mul_inv_le_one_of_le₀ ?_ zero_le
  simpa using totalDegreeValuation_le_exp_iff.2 (hQm i)

/-- **Degree bound for traces.** Let `L` be an extension of the fraction field `F` of `k[X]`.
If `x, y ∈ L` are roots of monic polynomials over `k[X]` with coefficients of total degree at most
`m` and `n` respectively, then the trace of `x y` is a polynomial of total degree at most
`m + n`. -/
theorem exists_totalDegree_le_algebraMap_eq_trace_mul [Field F] [Algebra (MvPolynomial ι k) F]
    [IsFractionRing (MvPolynomial ι k) F] [Field L] [Algebra F L]
    [Algebra (MvPolynomial ι k) L] [IsScalarTower (MvPolynomial ι k) F L]
    {Q R : (MvPolynomial ι k)[X]} (hQ : Q.Monic) (hR : R.Monic) {m n : ℕ}
    (hQm : ∀ i, (Q.coeff i).totalDegree ≤ m) (hRn : ∀ i, (R.coeff i).totalDegree ≤ n) {x y : L}
    (hx : Polynomial.aeval x Q = 0) (hy : Polynomial.aeval y R = 0) :
    ∃ p : MvPolynomial ι k, p.totalDegree ≤ m + n ∧
      algebraMap _ F p = Algebra.trace F L (x * y) := by
  by_cases hL : FiniteDimensional F L
  swap
  · -- the trace of an infinite extension is zero by definition
    exact ⟨0, by simp, by simp [Algebra.trace_eq_zero_of_not_exists_basis F
      fun ⟨_, ⟨b⟩⟩ ↦ hL (.of_basis b)]⟩
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace (IsIntegral.mul ⟨Q, hQ, hx⟩ ⟨R, hR, hy⟩) :
      IsIntegral (MvPolynomial ι k) (Algebra.trace F L (x * y)))
  refine ⟨p, ?_, hp⟩
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
  · exact ((congrArg totalDegree (eq_C_of_isEmpty p)).trans (totalDegree_C _)).trans_le zero_le
  -- the total degree valuation of `F`; its integers contain the trace divided by `X i₀ ^ (m + n)`
  let v : Valuation F ℤᵐ⁰ := (totalDegreeValuation ι k).extendToLocalization
    (S := (MvPolynomial ι k)⁰) (fun q hq h ↦ nonZeroDivisors.ne_zero hq
      (totalDegreeValuation_eq_zero_iff.1 h)) F
  have hv (q : MvPolynomial ι k) : v (algebraMap _ F q) = totalDegreeValuation ι k q :=
    Valuation.extendToLocalization_apply_map_apply _ _ _ _
  let t : F := algebraMap (MvPolynomial ι k) F (X i₀)
  have ht : v t = exp 1 := by rw [hv, totalDegreeValuation_X]
  have hxy : IsIntegral v.integer
      (Algebra.trace F L (algebraMap F L (t⁻¹ ^ (m + n)) * (x * y))) := by
    refine Algebra.isIntegral_trace ?_
    convert (isIntegral_integer_inv_pow_mul hv ht hQ hQm hx).mul
      (isIntegral_integer_inv_pow_mul hv ht hR hRn hy) using 1
    rw [pow_add, map_mul]
    ring
  have htr : Algebra.trace F L (algebraMap F L (t⁻¹ ^ (m + n)) * (x * y)) =
      (t ^ (m + n))⁻¹ * algebraMap _ F p := by
    rw [← Algebra.smul_def, map_smul, hp, smul_eq_mul, inv_pow]
  have hle : v ((t ^ (m + n))⁻¹ * algebraMap _ F p) ≤ 1 := by
    rw [← htr, ← Valuation.mem_integer_iff]
    exact (Valuation.integer.integers v).mem_of_integral hxy
  have hvt : v (t ^ (m + n)) = exp ((m + n : ℕ) : ℤ) := by simp [ht, ← exp_nsmul]
  rw [map_mul, map_inv₀, hvt, inv_mul_le_one₀ exp_pos, hv] at hle
  exact totalDegreeValuation_le_exp_iff.1 hle

/-- The separable case of `fg_span_of_forall_exists_monic_of_isFractionRing`: the coordinates of the
elements of `S` in the basis dual to an integral basis for the trace form are polynomials of bounded
total degree. -/
private theorem fg_span_of_isSeparable [Finite ι] [Field F] [Algebra (MvPolynomial ι k) F]
    [IsFractionRing (MvPolynomial ι k) F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L]
    [Algebra (MvPolynomial ι k) L] [IsScalarTower (MvPolynomial ι k) F L]
    [Algebra k L] [IsScalarTower k (MvPolynomial ι k) L]
    {S : Set L} (m : ℕ) (hS : ∀ x ∈ S, ∃ Q : (MvPolynomial ι k)[X], Q.Monic ∧
      (∀ i, (Q.coeff i).totalDegree ≤ m) ∧ Polynomial.aeval x Q = 0) :
    (Submodule.span k S).FG := by
  let : Algebra k F := ((algebraMap (MvPolynomial ι k) F).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k F L := .to₁₃₄ k (MvPolynomial ι k) F L
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (MvPolynomial ι k) F L
  choose R hR hRb using hb
  choose d hd using fun j ↦ exists_forall_totalDegree_coeff_le (R j)
  obtain ⟨n, hn⟩ := Finite.exists_le d
  -- the coordinates `x ↦ tr (x * b j)`
  let Φ : L →ₗ[k] s → F :=
    LinearMap.pi fun j ↦ ((Algebra.traceForm F L).flip (b j)).restrictScalars k
  have hΦ (x : L) (j : s) : Φ x j = Algebra.trace F L (x * b j) := rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine (traceForm_nondegenerate F L).1 x fun y ↦ ?_
    have : (Algebra.traceForm F L x) = 0 := b.ext fun j ↦ by
      simpa [hΦ, Algebra.traceForm_apply] using congrFun hx j
    simp [this]
  refine Submodule.fg_of_fg_map_injective Φ hinj ?_
  let W : Submodule k F := (restrictTotalDegree ι k (m + n)).map
    (IsScalarTower.toAlgHom k (MvPolynomial ι k) F).toLinearMap
  have hW : W.FG := (Module.Finite.iff_fg.1 inferInstance).map _
  have := isNoetherian_of_fg_of_noetherian _ (Submodule.fg_pi (ι := s) fun _ ↦ hW)
  refine Submodule.FG.of_le_of_isNoetherian (T := Submodule.pi Set.univ fun _ : s ↦ W) ?_
  rw [Submodule.map_span_le]
  intro x hx j _
  obtain ⟨Q, hQ, hQm, hQx⟩ := hS x hx
  obtain ⟨p, hp, hpt⟩ := exists_totalDegree_le_algebraMap_eq_trace_mul (F := F) hQ (hR j) hQm
    (fun i ↦ (hd j i).trans (hn j)) hQx (hRb j)
  exact ⟨p, (mem_restrictTotalDegree _ _ _).2 hp, hpt⟩

/-- Let `k` be a perfect field and `L` a finite extension of the fraction field of `k[X]`, for
finitely many variables. A set of elements of `L` that are roots of monic polynomials over `k[X]`
with coefficients of bounded total degree spans a finite-dimensional `k`-subspace. -/
theorem fg_span_of_forall_exists_monic_of_isFractionRing [Finite ι] [PerfectField k] [Field F]
    [Algebra (MvPolynomial ι k) F] [IsFractionRing (MvPolynomial ι k) F] [Field L] [Algebra F L]
    [FiniteDimensional F L]
    [Algebra (MvPolynomial ι k) L] [IsScalarTower (MvPolynomial ι k) F L]
    [Algebra k L] [IsScalarTower k (MvPolynomial ι k) L]
    {S : Set L} (m : ℕ) (hS : ∀ x ∈ S, ∃ Q : (MvPolynomial ι k)[X], Q.Monic ∧
      (∀ i, (Q.coeff i).totalDegree ≤ m) ∧ Polynomial.aeval x Q = 0) :
    (Submodule.span k S).FG := by
  let : Algebra k F := ((algebraMap (MvPolynomial ι k) F).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k F L := .to₁₃₄ k (MvPolynomial ι k) F L
  obtain ⟨p, _⟩ := ExpChar.exists k
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have : ExpChar F p := (algebraMap F L).expChar (algebraMap F L).injective p
  have : ExpChar (MvPolynomial ι k) p := expChar_of_injective_algebraMap (C_injective ι k) p
  let E := separableClosure F L
  have : IsScalarTower k (MvPolynomial ι k) E := .of_algebraMap_eq fun c ↦
    Subtype.ext (IsScalarTower.algebraMap_apply k (MvPolynomial ι k) L c)
  have : IsScalarTower (MvPolynomial ι k) E L := .of_algebraMap_eq fun _ ↦ rfl
  let e := IsPurelyInseparable.exponent E L
  have he (x : L) : ∃ y : E, (y : L) = x ^ p ^ e := IsPurelyInseparable.exponent_def' E p x
  -- the `p ^ e`-th powers of the elements of `S` lie in the separable closure
  let T : Set E := {y | ∃ x ∈ S, (y : L) = x ^ p ^ e}
  have hT : (Submodule.span k T).FG := by
    refine fg_span_of_isSeparable (ι := ι) (F := F) (p ^ e * m) fun y ⟨x, hx, hyx⟩ ↦ ?_
    obtain ⟨Q, hQ, hQm, hQx⟩ := hS x hx
    refine ⟨Q.map (iterateFrobenius _ p e), hQ.map _, fun i ↦ ?_, Subtype.val_injective ?_⟩
    · rw [Polynomial.coeff_map, iterateFrobenius_def]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQm i))
    · have h : Polynomial.aeval (x ^ p ^ e) (Q.map (iterateFrobenius _ p e)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← iterateFrobenius_def,
          (algebraMap _ L).iterateFrobenius_comm, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
          hQx, map_zero]
      rw [← hyx] at h
      exact (Polynomial.aeval_algebraMap_apply L y _).symm.trans h
  have : RingHomSurjective (iterateFrobenius k p e) := ⟨(iterateFrobeniusEquiv k p e).surjective⟩
  have hpow : Function.Injective (LinearMap.iterateFrobenius k L p e) :=
    iterateFrobenius_inj L p e
  refine Submodule.fg_of_fg_map_injective (LinearMap.iterateFrobenius k L p e) hpow ?_
  convert hT.map (E.val.toLinearMap.restrictScalars k) using 1
  rw [Submodule.map_span, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := he x
    exact ⟨y, ⟨x, hx, hy⟩, hy⟩
  · rintro ⟨y, ⟨x, hx, hy⟩, rfl⟩
    exact ⟨x, hx, hy.symm⟩

open Submodule in
/-- **Integral elements of bounded degree.** Let `k` be a perfect field and `B` a reduced ring,
finite and torsion-free over a polynomial ring `k[X]` in finitely many variables. A set of elements
of `B` that are roots of monic polynomials over `k[X]` with coefficients of bounded total degree
spans a finite-dimensional `k`-subspace. -/
theorem fg_span_of_forall_exists_monic [Finite ι] [PerfectField k] [CommRing B] [IsReduced B]
    [Algebra (MvPolynomial ι k) B] [Module.Finite (MvPolynomial ι k) B]
    [Module.IsTorsionFree (MvPolynomial ι k) B] [Algebra k B]
    [IsScalarTower k (MvPolynomial ι k) B]
    {S : Set B} (m : ℕ) (hS : ∀ x ∈ S, ∃ Q : (MvPolynomial ι k)[X], Q.Monic ∧
      (∀ i, (Q.coeff i).totalDegree ≤ m) ∧ Polynomial.aeval x Q = 0) :
    (Submodule.span k S).FG := by
  let P := MvPolynomial ι k
  have : IsNoetherianRing B := .of_finite P B
  let Φ : B →ₗ[k] ∀ 𝔮 : minimalPrimes B, B ⧸ 𝔮.val :=
    LinearMap.pi fun 𝔮 ↦ (Ideal.Quotient.mkₐ k 𝔮.val).toLinearMap
  have hΦ : Function.Injective Φ := Ideal.injective_pi_quotient_mk_minimalPrimes B
  refine Submodule.fg_of_fg_map_injective Φ hΦ ?_
  have : Finite (minimalPrimes B) := minimalPrimes.finite_of_isNoetherianRing B
  have key (𝔮 : minimalPrimes B) :
      ((span k S).map (Ideal.Quotient.mkₐ k 𝔮.val).toLinearMap).FG := by
    have : 𝔮.val.IsPrime := 𝔮.property.1.1
    -- nonzero elements of `P` are regular in `B`, so they avoid the minimal prime `𝔮`
    have : FaithfulSMul P (B ⧸ 𝔮.val) := by
      rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
      refine fun a ha ↦ by_contra fun ha0 ↦ ?_
      rw [IsScalarTower.algebraMap_apply P B, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem] at ha
      refine Set.disjoint_left.1
        (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes 𝔮.property) ha ?_
      exact mem_nonZeroDivisors_iff_left.2 fun x hx ↦ by
        rwa [← Algebra.smul_def, smul_eq_zero_iff_right ha0] at hx
    let L := FractionRing (B ⧸ 𝔮.val)
    have : FaithfulSMul P L := .trans P (B ⧸ 𝔮.val) L
    let := FractionRing.liftAlgebra P L
    have := FractionRing.isScalarTower_liftAlgebra P L
    have : Module.IsTorsionFree P (B ⧸ 𝔮.val) := inferInstance
    have : FiniteDimensional (FractionRing P) L := .of_isLocalization P (B ⧸ 𝔮.val) P⁰
    refine Submodule.fg_of_fg_map_injective
      (IsScalarTower.toAlgHom k (B ⧸ 𝔮.val) L).toLinearMap
      (IsFractionRing.injective (B ⧸ 𝔮.val) L) ?_
    rw [map_span, map_span]
    refine fg_span_of_forall_exists_monic_of_isFractionRing (ι := ι) (F := FractionRing P) m ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨Q, hQ, hQm, hQx⟩ := hS x hx
    refine ⟨Q, hQ, hQm, ?_⟩
    have h := congrArg
      ((IsScalarTower.toAlgHom P (B ⧸ 𝔮.val) L).comp (Ideal.Quotient.mkₐ P 𝔮.val)) hQx
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at h
  have := isNoetherian_of_fg_of_noetherian _ (fg_pi key)
  refine FG.of_le_of_isNoetherian (T := pi Set.univ fun 𝔮 : minimalPrimes B ↦
    (span k S).map (Ideal.Quotient.mkₐ k 𝔮.val).toLinearMap) ?_
  rintro _ ⟨x, hx, rfl⟩ 𝔮 -
  exact ⟨x, hx, rfl⟩

end MvPolynomial
