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
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.Algebra.MonoidAlgebra.Valuation
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.TorsionFree
import TauCeti.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Elements of bounded degree in a finite extension of a polynomial ring

Let `k` be a field and `k[X]` a polynomial ring in finitely many variables. The polynomials of total
degree at most `m` form a finite-dimensional `k`-vector space. This file extends this to a ring `B`
that is finite over `k[X]`: the elements of `B` that are roots of monic polynomials whose
coefficients have total degree at most `m` lie in a finite-dimensional `k`-subspace, when `k` is
perfect and `B` is reduced and torsion-free over `k[X]`.

Minus the total degree is a valuation on the fraction field of `k[X]`: the weight valuation
`AddMonoidAlgebra.fractionWeightValuation` for the weight `-degree` on exponents, which measures the
order of vanishing along the hyperplane at infinity. For a separable extension of this field, the
bound on the coefficients says that the element has a pole of bounded order at infinity, so its
products with the elements of an integral basis have traces of bounded degree; the traces are
coordinates. A general finite extension
reduces to its separable part by raising to a power of the characteristic exponent, and a reduced
ring embeds in the product of the fraction fields of its quotients by the minimal primes.

## Main results

* `MvPolynomial.exists_totalDegree_le_algebraMap_eq_trace_mul`: the trace of a product of two
  integral elements of bounded degree is a polynomial of bounded total degree.
* `MvPolynomial.fg_span_of_forall_exists_monic_of_isSeparable`: finiteness in a finite separable
  extension of the fraction field, over any field `k`.
* `MvPolynomial.fg_span_of_forall_exists_monic_of_isFractionRing`: finiteness in any finite
  extension of the fraction field, when `k` is perfect.
* `MvPolynomial.fg_span_of_forall_exists_monic`: finiteness in a reduced ring, finite and
  torsion-free over the polynomial ring.
* `MvPolynomial.exists_forall_iterate_exists_monic`: the iterates of an integral element under an
  endomorphism that is semilinear over the polynomial ring satisfy equations of bounded degree.
-/

public section

open Module nonZeroDivisors
open scoped Polynomial

namespace MvPolynomial

variable {ι k F L B : Type*} [Field k]

/-- Let `v` be the valuation of the fraction field `F` of `k[X]` that extends minus the total
degree, and let `x` be an element of an extension of `F` that is a root of a monic polynomial with
coefficients of total degree at most `m`. If `v t = 1`, then `t ^ m * x` is integral over the
integers of `v`. -/
private theorem isIntegral_integer_pow_mul [Field F] [Algebra (MvPolynomial ι k) F]
    [Ring L] [Algebra F L] [Algebra (MvPolynomial ι k) L] [IsScalarTower (MvPolynomial ι k) F L]
    {v : AddValuation F (WithTop ℤ)}
    (hv : ∀ (q : MvPolynomial ι k) (n : ℕ),
      ((-n : ℤ) : WithTop ℤ) ≤ v (algebraMap _ F q) ↔ q.totalDegree ≤ n)
    {t : F} (ht : v t = 1) {Q : (MvPolynomial ι k)[X]} {m : ℕ} (hQ : Q.Monic)
    (hQm : ∀ i, (Q.coeff i).totalDegree ≤ m) {x : L} (hx : Polynomial.aeval x Q = 0) :
    IsIntegral v.toValuation.integer (algebraMap F L (t ^ m) * x) := by
  refine Polynomial.isIntegral_algebraMap_mul_of_aeval_eq_zero (hQ.map (algebraMap _ F))
    ((Polynomial.aeval_map_algebraMap F x Q).trans hx) fun i hi ↦ ?_
  -- `v` is at least `-m` on the `i`-th coefficient and at least `m` on the power of `t ^ m`
  have hmem : (Q.map (algebraMap _ F)).coeff i *
      (t ^ m) ^ ((Q.map (algebraMap _ F)).natDegree - i) ∈ v.toValuation.integer := by
    rw [AddValuation.mem_integer_toValuation_iff, Polynomial.coeff_map, v.map_mul, ← pow_mul,
      AddValuation.map_pow_of_map_eq_one ht]
    refine le_trans ?_ (add_le_add_left ((hv _ m).2 (hQm i)) _)
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_add_eq_sub, sub_nonneg,
      Nat.cast_le]
    exact Nat.le_mul_of_pos_right m (Nat.sub_pos_of_lt hi)
  exact isIntegral_algebraMap (R := v.toValuation.integer) (x := ⟨_, hmem⟩)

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
  -- the valuation of `F` given by minus the total degree; the trace times `t ^ (m + n)` is integral
  -- over its integers, for the inverse `t` of a variable
  let w : (ι →₀ ℕ) →+ ℤ := -(Nat.castAddMonoidHom ℤ).comp Finsupp.degree
  have hw (s : ι →₀ ℕ) : w s = -(s.degree : ℤ) := by simp [w]
  let v : AddValuation F (WithTop ℤ) := AddMonoidAlgebra.fractionWeightValuation k w
  have hv (q : MvPolynomial ι k) (d : ℕ) :
      ((-d : ℤ) : WithTop ℤ) ≤ v (algebraMap _ F q) ↔ q.totalDegree ≤ d := by
    rw [AddMonoidAlgebra.fractionWeightValuation_algebraMap,
      neg_le_weightValuation_iff_totalDegree_le hw]
  let t : F := (algebraMap (MvPolynomial ι k) F (X i₀))⁻¹
  have ht : v t = 1 := by
    rw [AddValuation.map_inv, AddMonoidAlgebra.fractionWeightValuation_algebraMap, X,
      ← single_eq_monomial, AddMonoidAlgebra.weightValuation_single w _ one_ne_zero, hw]
    simp
  have hxy : IsIntegral v.toValuation.integer
      (Algebra.trace F L (algebraMap F L (t ^ (m + n)) * (x * y))) := by
    refine Algebra.isIntegral_trace ?_
    convert (isIntegral_integer_pow_mul hv ht hQ hQm hx).mul
      (isIntegral_integer_pow_mul hv ht hR hRn hy) using 1
    rw [pow_add, map_mul]
    ring
  have hle := (Valuation.integer.integers v.toValuation).mem_of_integral hxy
  rw [← Algebra.smul_def, map_smul, ← hp, smul_eq_mul, AddValuation.mem_integer_toValuation_iff,
    v.map_mul, AddValuation.map_pow_of_map_eq_one ht] at hle
  rw [← hv]
  cases hvp : v (algebraMap _ F p) with
  | top => exact le_top
  | coe z =>
    rw [hvp] at hle
    norm_cast at hle ⊢
    lia

/-- Let `k` be a field and `L` a finite separable extension of the fraction field of `k[X]`, for
finitely many variables. A set of elements of `L` that are roots of monic polynomials over `k[X]`
with coefficients of bounded total degree spans a finite-dimensional `k`-subspace. -/
theorem fg_span_of_forall_exists_monic_of_isSeparable [Finite ι] [Field F]
    [Algebra (MvPolynomial ι k) F] [IsFractionRing (MvPolynomial ι k) F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra (MvPolynomial ι k) L] [IsScalarTower (MvPolynomial ι k) F L]
    [Algebra k L] [IsScalarTower k (MvPolynomial ι k) L]
    {S : Set L} (m : ℕ) (hS : ∀ x ∈ S, ∃ Q : (MvPolynomial ι k)[X], Q.Monic ∧
      (∀ i, (Q.coeff i).totalDegree ≤ m) ∧ Polynomial.aeval x Q = 0) :
    (Submodule.span k S).FG := by
  classical
  let : Algebra k F := ((algebraMap (MvPolynomial ι k) F).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k F L := .to₁₃₄ k (MvPolynomial ι k) F L
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (MvPolynomial ι k) F L
  choose R hR hRb using hb
  choose d hd using fun j ↦ (R j).exists_forall_totalDegree_coeff_le
  obtain ⟨n, hn⟩ := Finite.exists_le d
  -- the coordinates `x ↦ tr (x * b j)` in the basis dual to `b` for the trace form; on `S` they are
  -- polynomials of bounded total degree
  let Φ : L →ₗ[k] s → F := b.traceDual.equivFun.toLinearMap.restrictScalars k
  have hΦ (x : L) (j : s) : Φ x j = Algebra.trace F L (x * b j) := by simp [Φ]
  refine Submodule.fg_of_fg_map_injective Φ (by simpa [Φ] using b.traceDual.equivFun.injective) ?_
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
  exact ⟨p, (mem_restrictTotalDegree _ _ _).2 hp, by simpa [hΦ] using hpt⟩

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
    refine fg_span_of_forall_exists_monic_of_isSeparable (ι := ι) (F := F) (p ^ e * m)
      fun y ⟨x, hx, hyx⟩ ↦ ?_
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
  have hpow : Function.Injective (LinearMap.iterateFrobenius k L p e) := fun x y h ↦
    iterateFrobenius_inj L p e <| by
      simpa only [LinearMap.iterateFrobenius_def, iterateFrobenius_def] using h
  refine Submodule.fg_of_fg_map_injective (LinearMap.iterateFrobenius k L p e) hpow ?_
  convert hT.map (E.val.toLinearMap.restrictScalars k) using 1
  rw [Submodule.map_span, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := he x
    exact ⟨y, ⟨x, hx, hy⟩, by simpa [LinearMap.iterateFrobenius_def] using hy⟩
  · rintro ⟨y, ⟨x, hx, hy⟩, rfl⟩
    exact ⟨x, hx, by simpa [LinearMap.iterateFrobenius_def] using hy.symm⟩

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
  -- `Φ` has by definition the same underlying function as the ring homomorphism in the lemma
  have hΦ : Function.Injective Φ := Ideal.injective_pi_quotient_mk_minimalPrimes B
  refine Submodule.fg_of_fg_map_injective Φ hΦ ?_
  have : Finite (minimalPrimes B) := minimalPrimes.finite_of_isNoetherianRing B
  have key (𝔮 : minimalPrimes B) :
      ((span k S).map (Ideal.Quotient.mkₐ k 𝔮.val).toLinearMap).FG := by
    have : 𝔮.val.IsPrime := 𝔮.property.1.1
    have : FaithfulSMul P (B ⧸ 𝔮.val) := by
      rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
      intro a ha
      rwa [← Ideal.mem_bot, ← Ideal.under_eq_bot_of_mem_minimalPrimes_of_isTorsionFree (A := P)
        𝔮.property, Ideal.mem_under, ← Ideal.Quotient.eq_zero_iff_mem]
    let L := FractionRing (B ⧸ 𝔮.val)
    have : FaithfulSMul P L := .trans P (B ⧸ 𝔮.val) L
    let := FractionRing.liftAlgebra P L
    have := FractionRing.isScalarTower_liftAlgebra P L
    have : Module.IsTorsionFree P (B ⧸ 𝔮.val) := inferInstance
    have : FiniteDimensional (FractionRing P) L := .of_isLocalization P (B ⧸ 𝔮.val) P⁰
    refine Submodule.fg_of_fg_map_injective
      (IsScalarTower.toAlgHom k (B ⧸ 𝔮.val) L).toLinearMap
      (by simpa using IsFractionRing.injective (B ⧸ 𝔮.val) L) ?_
    rw [map_span, map_span]
    refine fg_span_of_forall_exists_monic_of_isFractionRing (ι := ι) (F := FractionRing P) m ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨Q, hQ, hQm, hQx⟩ := hS x hx
    refine ⟨Q, hQ, hQm, ?_⟩
    -- the `P`-algebra homomorphism `B → L` has by definition the same underlying function as the
    -- composite of the two `k`-linear maps
    have h := congrArg
      ((IsScalarTower.toAlgHom P (B ⧸ 𝔮.val) L).comp (Ideal.Quotient.mkₐ P 𝔮.val)) hQx
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at h
  have := isNoetherian_of_fg_of_noetherian _ (fg_pi key)
  refine FG.of_le_of_isNoetherian (T := pi Set.univ fun 𝔮 : minimalPrimes B ↦
    (span k S).map (Ideal.Quotient.mkₐ k 𝔮.val).toLinearMap) ?_
  rintro _ ⟨x, hx, rfl⟩ 𝔮 -
  exact ⟨x, hx, by simp [Φ]⟩

/-- Let `g : R[X] → B` be a ring homomorphism from a polynomial ring, and let `φ` be an endomorphism
of `B` which acts on the image of `g` by applying an endomorphism `σ` of `R` to the coefficients of
the polynomials. If `b` is integral over `R[X]`, then the elements `φ ^ j b` are roots of monic
polynomials whose coefficients have bounded total degree, uniformly in `j`. -/
theorem exists_forall_iterate_exists_monic {R : Type*} [CommRing R] [CommRing B]
    {g : MvPolynomial ι R →+* B} {σ : R →+* R} {φ : B →+* B} (h : φ.comp g = g.comp (map σ))
    {b : B} (hb : g.IsIntegralElem b) :
    ∃ m, ∀ j, ∃ Q : (MvPolynomial ι R)[X], Q.Monic ∧
      (∀ i, (Q.coeff i).totalDegree ≤ m) ∧ Q.eval₂ g (φ^[j] b) = 0 := by
  obtain ⟨Q₀, hQ₀, hb⟩ := hb
  obtain ⟨m, hm⟩ := Q₀.exists_forall_totalDegree_coeff_le
  refine ⟨m, fun j ↦ ?_⟩
  induction j with
  | zero => exact ⟨Q₀, hQ₀, hm, hb⟩
  | succ j ih =>
    obtain ⟨Q, hQ, hQm, hQb⟩ := ih
    refine ⟨Q.map (map σ), hQ.map _, fun i ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (Finset.sup_mono (support_map_subset _ _)).trans (hQm i)
    · rw [Polynomial.eval₂_map, Function.iterate_succ_apply', ← h, ← Polynomial.hom_eval₂, hQb,
        map_zero]

end MvPolynomial
