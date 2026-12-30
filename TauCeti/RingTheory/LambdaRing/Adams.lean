/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.LambdaRing.Binomial
public import TauCeti.RingTheory.LambdaRing.MonoidAlgebra
public import TauCeti.RingTheory.LambdaRing.UniversalPolynomial
import TauCeti.Algebra.GradedMonoid
import TauCeti.RingTheory.FilteredAlgebra.Basic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Adams operations of a pre-λ structure

The Adams operations `ψⁿ`, `n ≥ 1`, of a pre-λ structure are the coefficients of `-t` times the
logarithmic derivative of the total operation at `-t`:

```text
∑_{n ≥ 1} ψⁿ x tⁿ = -t λ_{-t}'(x) / λ_{-t}(x).
```

Since `λ_t` turns sums into products, its logarithmic derivative turns them into sums, so every
`ψⁿ` is additive, although `λⁿ` for `n ≥ 2` in general is not. Comparing coefficients gives Newton's
recurrence

```text
ψⁿ x = ∑_{i = 1}^{n - 1} (-1)^(i - 1) λⁱ x ψⁿ⁻ⁱ x + (-1)^(n - 1) n λⁿ x,
```

so `ψⁿ` is an integral polynomial in `λ¹, …, λⁿ` and no denominator is inverted: `ψ¹ x = x`,
`ψ² x = x² - 2 λ² x` and `ψ³ x = x³ - 3 x λ² x + 3 λ³ x`. Morphisms of pre-λ structures commute
with Adams operations, a line element `l` has `ψⁿ l = lⁿ`, and the Adams operations of the binomial
structure are all the identity. In particular Adams operations are not power maps: in binomial `ℤ`,
`ψ² (-1) = -1`, while in the line-monomial structure of `ℤ[M]` (more generally, of `A[M]` when `1`
is a line element of `A`) `ψ² [m] = [m]²`.

The series has no constant term, so `ψ⁰` is the zero map here. An Adams operation `ψ⁰` in the
sense of an augmented λ-ring, the augmentation followed by a section, needs that extra data and is
not this zero map.

Newton's recurrence makes `ψⁿ x` the value at `λ¹ x, λ² x, …` of the universal Adams polynomial
`TauCeti.lambdaAdamsPoly n`, which expresses the power sum `pₙ` through the elementary symmetric
functions. Since that polynomial is congruent to `a₁ᵖ` modulo a prime `p`, every pre-λ ring
satisfies `ψᵖ x ≡ xᵖ` modulo `p`. Multiplicativity and `ψⁿ ∘ ψᵐ = ψⁿᵐ` hold for special λ-rings
(`TauCeti.PreLambdaStructure.IsSpecial.adams_mul`,
`TauCeti.PreLambdaStructure.IsSpecial.adams_adams`).

## Main definitions

* `TauCeti.PreLambdaStructure.adamsSeries`: the generating series `ψ_t x = ∑ₙ ψⁿ x tⁿ`.
* `TauCeti.PreLambdaStructure.adams`: the `n`th Adams operation `ψⁿ`, as an additive map.

## Main results

* `TauCeti.PreLambdaStructure.rescale_totalSeries_mul_adamsSeries`: the generating-series identity
  `λ_{-t}(x) ψ_t(x) = -t λ_{-t}'(x)`, which characterizes `ψ_t`
  (`TauCeti.PreLambdaStructure.eq_adamsSeries_iff`).
* `TauCeti.PreLambdaStructure.adamsSeries_add`: the Adams series is additive.
* `TauCeti.PreLambdaStructure.sum_antidiagonal_lambda_mul_adams`: Newton's identity
  `∑_{i + j = n} (-1)ⁱ λⁱ x ψʲ x = (-1)^(n + 1) n λⁿ x`.
* `TauCeti.PreLambdaStructure.adams_eq_sum`: Newton's recurrence for `ψⁿ`.
* `TauCeti.PreLambdaStructure.natCast_mul_lambda`: the recurrence solved for `n λⁿ x`.
* `TauCeti.PreLambdaStructure.adams_one`, `TauCeti.PreLambdaStructure.adams_two`,
  `TauCeti.PreLambdaStructure.adams_three`: the first three Adams operations.
* `TauCeti.PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly`: `ψⁿ x = Nₙ(λ¹ x, λ² x, …)`.
* `TauCeti.PreLambdaStructure.natCast_dvd_adams_sub_pow`: `ψᵖ x ≡ xᵖ` modulo a prime `p`.
* `TauCeti.PreLambdaStructure.adams_mem`: an ideal containing `λⁿ x` for `n ≥ 1` contains `ψⁿ x`.
* `TauCeti.PreLambdaStructure.adams_mem_graded`: if `λᵏ x` has degree `k • i` for every `k ≥ 1` in a
  multiplicative family of additive subgroups, then `ψⁿ x` has degree `n • i`.
* `TauCeti.PreLambdaStructure.map_lambda_sub_pow_mul_mem`: for a decreasing multiplicative
  filtration `F` by ideals with torsion-free quotients and `λⁿ x ∈ F n`, the congruences
  `ψ (ψⁿ x) ≡ cⁿ ψⁿ x` modulo `F (n + 1)` imply the same for `λⁿ x`.
* `TauCeti.PreLambdaStructure.lambda_sub_neg_one_pow_mul_pow_mul_mem_of_adams`: for such a
  filtration and `n ≥ 1`, if `ψᵏ` acts on `x ∈ F n` as `kⁿ` modulo `F (n + 1)`, then `λᵏ` acts on it
  as `(-1)ᵏ⁺¹ kⁿ⁻¹`.
* `TauCeti.PreLambdaHom.map_adams`: morphisms of pre-λ structures commute with Adams operations.
* `TauCeti.PreLambdaStructure.IsLine.adams_eq_pow`: `ψⁿ l = lⁿ` for a line element `l` and `n ≥ 1`.
* `TauCeti.PreLambdaStructure.binomial_adamsSeries`,
  `TauCeti.PreLambdaStructure.binomial_adams_apply`: the binomial Adams series is `∑_{n ≥ 1} x tⁿ`,
  so the binomial Adams operations are the identity.
* `TauCeti.PreLambdaStructure.lineMonomial_adams_single`: in the line-monomial structure on
  `A[M]`, `ψⁿ (a [m]) = ψⁿ(a) [mⁿ]`.
* `TauCeti.PreLambdaStructure.lineMonomial_adams`: in the line-monomial structure on `ℤ[M]`,
  `ψⁿ (∑ cₘ [m]) = ∑ cₘ [m]ⁿ` for `n ≥ 1`.

## References

* C. A. Weibel, *The K-book*, §II.4, pp. 93–94, and Exercises II.4.6–4.7.
-/

public noncomputable section

open PowerSeries Finset

namespace TauCeti

namespace PreLambdaStructure

variable {R : Type*} [CommRing R]
variable (Λ : PreLambdaStructure R)

/-! ### The Adams series -/

/-- The coefficients of the total operation at `-t` are `(-1)ⁿ λⁿ x`. -/
theorem coeff_rescale_totalSeries (n : ℕ) (x : R) :
    coeff n (rescale (-1) (Λ.totalSeries x)) = (-1) ^ n * Λ.lambda n x := by
  rw [coeff_rescale, coeff_totalSeries]

/-- The total operation at `-t` is a unit of `R⟦X⟧`. -/
theorem isUnit_rescale_totalSeries (x : R) : IsUnit (rescale (-1) (Λ.totalSeries x)) :=
  (Λ.isUnit_totalSeries x).map _

/-- The coefficients of `-t λ_{-t}'(x)`: the coefficient of `tⁿ` is `(-1)^(n + 1) n λⁿ x`. -/
theorem coeff_neg_X_mul_derivative_rescale_totalSeries (n : ℕ) (x : R) :
    coeff n (-(X * d⁄dX (rescale (-1) (Λ.totalSeries x)))) = (-1) ^ (n + 1) * n * Λ.lambda n x := by
  rw [map_neg, coeff_X_mul_derivative, coeff_rescale_totalSeries]
  ring

/-- The **Adams series** `ψ_t x = -t λ_{-t}'(x) / λ_{-t}(x)`, the generating series of the Adams
operations: minus `PowerSeries.xLogDeriv` of the unit `λ_{-t}(x)`. -/
def adamsSeries (x : R) : R⟦X⟧ :=
  -(xLogDeriv (Λ.isUnit_rescale_totalSeries x).unit).toAdd

/-- The **generating-series identity** of the Adams operations:
`λ_{-t}(x) ψ_t(x) = -t λ_{-t}'(x)`. -/
theorem rescale_totalSeries_mul_adamsSeries (x : R) :
    rescale (-1) (Λ.totalSeries x) * Λ.adamsSeries x =
      -(X * d⁄dX (rescale (-1) (Λ.totalSeries x))) := by
  rw [adamsSeries, toAdd_xLogDeriv, IsUnit.unit_spec, mul_neg, mul_comm, mul_assoc,
    IsUnit.val_inv_mul, mul_one]

/-- The generating-series identity characterizes the Adams series, since `λ_{-t}(x)` is a unit. -/
theorem eq_adamsSeries_iff {x : R} {φ : R⟦X⟧} :
    φ = Λ.adamsSeries x ↔
      rescale (-1) (Λ.totalSeries x) * φ = -(X * d⁄dX (rescale (-1) (Λ.totalSeries x))) := by
  refine ⟨fun h => h ▸ Λ.rescale_totalSeries_mul_adamsSeries x, fun h => ?_⟩
  exact (Λ.isUnit_rescale_totalSeries x).mul_left_cancel
    (h.trans (Λ.rescale_totalSeries_mul_adamsSeries x).symm)

/-- The Adams series is additive. -/
theorem adamsSeries_add (x y : R) :
    Λ.adamsSeries (x + y) = Λ.adamsSeries x + Λ.adamsSeries y := by
  have h : (Λ.isUnit_rescale_totalSeries (x + y)).unit =
      (Λ.isUnit_rescale_totalSeries x).unit * (Λ.isUnit_rescale_totalSeries y).unit :=
    Units.ext (by simp only [IsUnit.unit_spec, Units.val_mul, totalSeries_add, map_mul])
  rw [adamsSeries, adamsSeries, adamsSeries, h, map_mul, toAdd_mul, neg_add]

@[simp]
theorem adamsSeries_zero : Λ.adamsSeries 0 = 0 := by
  simpa using Λ.adamsSeries_add 0 0

/-- The Adams series has no constant term. -/
@[simp]
theorem constantCoeff_adamsSeries (x : R) : constantCoeff (Λ.adamsSeries x) = 0 := by
  simp [adamsSeries]

/-! ### Adams operations -/

/-- The `n`th **Adams operation** `ψⁿ`, the `n`th coefficient of the Adams series. It is additive.
For `n = 0` it is the zero map, since the Adams series has no constant term. -/
def adams (n : ℕ) : R →+ R where
  toFun x := coeff n (Λ.adamsSeries x)
  map_zero' := by simp
  map_add' x y := by simp [adamsSeries_add]

theorem adams_apply (n : ℕ) (x : R) : Λ.adams n x = coeff n (Λ.adamsSeries x) :=
  (rfl)

@[simp]
theorem coeff_adamsSeries (n : ℕ) (x : R) : coeff n (Λ.adamsSeries x) = Λ.adams n x :=
  (rfl)

theorem adamsSeries_eq_mk (x : R) : Λ.adamsSeries x = PowerSeries.mk fun n => Λ.adams n x := by
  ext n
  simp

@[simp]
theorem adams_zero : Λ.adams 0 = 0 := by
  ext x
  rw [adams_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_adamsSeries,
    zero_apply]

/-- **Newton's identity** for the Adams operations:
`∑_{i + j = n} (-1)ⁱ λⁱ x ψʲ x = (-1)^(n + 1) n λⁿ x`. It is the coefficient of `tⁿ` in the
generating-series identity. -/
theorem sum_antidiagonal_lambda_mul_adams (n : ℕ) (x : R) :
    ∑ p ∈ antidiagonal n, (-1) ^ p.1 * Λ.lambda p.1 x * Λ.adams p.2 x =
      (-1) ^ (n + 1) * n * Λ.lambda n x := by
  have h := congrArg (coeff n) (Λ.rescale_totalSeries_mul_adamsSeries x)
  simpa only [coeff_mul, coeff_neg_X_mul_derivative_rescale_totalSeries, coeff_rescale_totalSeries,
    coeff_adamsSeries] using h

/-- **Newton's recurrence** for the Adams operations:
`ψⁿ x = ∑_{0 < i < n} (-1)^(i + 1) λⁱ x ψⁿ⁻ⁱ x + (-1)^(n + 1) n λⁿ x`. In particular `ψⁿ` is an
integral polynomial in `λ¹ x, …, λⁿ x`. -/
theorem adams_eq_sum (n : ℕ) (x : R) :
    Λ.adams n x = ∑ i ∈ Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i x * Λ.adams (n - i) x +
      (-1) ^ (n + 1) * n * Λ.lambda n x := by
  rcases n with _ | n
  · simp
  have h := Λ.sum_antidiagonal_lambda_mul_adams (n + 1) x
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (-1) ^ i * Λ.lambda i x * Λ.adams j x), sum_range_succ, sum_range_succ'] at h
  rw [sum_Ico_eq_sum_range, ← h]
  simp [add_comm 1, pow_succ]

/-- Newton's recurrence `TauCeti.PreLambdaStructure.adams_eq_sum` solved for the λ-operation:
`n λⁿ x = (-1)^(n + 1) (ψⁿ x - ∑_{0 < i < n} (-1)^(i + 1) λⁱ x ψⁿ⁻ⁱ x)`. -/
theorem natCast_mul_lambda (n : ℕ) (x : R) :
    n * Λ.lambda n x = (-1) ^ (n + 1) *
      (Λ.adams n x - ∑ i ∈ Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i x * Λ.adams (n - i) x) := by
  rw [adams_eq_sum, add_sub_cancel_left]
  rcases neg_one_pow_eq_or R (n + 1) with h | h <;> simp [h]

@[simp]
theorem adams_one : Λ.adams 1 = AddMonoidHom.id R := by
  ext x
  rw [adams_eq_sum]
  simp

/-- `ψ² x = x² - 2 λ² x`. -/
theorem adams_two (x : R) : Λ.adams 2 x = x ^ 2 - 2 * Λ.lambda 2 x := by
  rw [adams_eq_sum, Nat.Ico_succ_singleton]
  simp only [sum_singleton, lambda_one, Nat.reduceSub, adams_one, AddMonoidHom.id_apply]
  ring

/-- `ψ³ x = x³ - 3 x λ² x + 3 λ³ x`. -/
theorem adams_three (x : R) :
    Λ.adams 3 x = x ^ 3 - 3 * x * Λ.lambda 2 x + 3 * Λ.lambda 3 x := by
  rw [adams_eq_sum, show Ico 1 3 = {1, 2} by decide, sum_pair (by decide)]
  simp only [lambda_one, Nat.reduceSub, adams_one, AddMonoidHom.id_apply, adams_two]
  ring

/-! ### The universal Adams polynomials -/

/-- **The Adams operations are the universal Adams polynomials in the λ-operations**:
`ψⁿ x = Nₙ(λ¹ x, λ² x, …)` for `TauCeti.lambdaAdamsPoly n`. -/
theorem adams_eq_aeval_lambdaAdamsPoly (n : ℕ) (x : R) :
    Λ.adams n x = MvPolynomial.aeval (fun r => Λ.lambda (r + 1) x) (lambdaAdamsPoly n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [adams_eq_sum, lambdaAdamsPoly_eq_sum, map_add, map_sum]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, MvPolynomial.aeval_X,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
    rw [ih (n - i) (Nat.sub_lt_self hi1 hin.le), Nat.sub_add_cancel hi1]

/-- **The Adams operation at a prime lifts the Frobenius**: `ψᵖ x ≡ xᵖ` modulo `p`. This holds in
every pre-λ ring, since `ψᵖ x - xᵖ` is an integer polynomial in `λ¹ x, …, λᵖ x` whose coefficients
are divisible by `p` (`TauCeti.natCast_dvd_lambdaAdamsPoly_sub_X_pow`). -/
theorem natCast_dvd_adams_sub_pow {p : ℕ} (hp : p.Prime) (x : R) :
    (p : R) ∣ Λ.adams p x - x ^ p := by
  have h := map_dvd (MvPolynomial.aeval fun r => Λ.lambda (r + 1) x)
    (natCast_dvd_lambdaAdamsPoly_sub_X_pow hp)
  rwa [map_natCast, map_sub, map_pow, MvPolynomial.aeval_X, lambda_one,
    ← adams_eq_aeval_lambdaAdamsPoly] at h

/-! ### Multiplicative filtrations -/

variable {Λ} in
/-- If an ideal contains `λⁿ x` for every `n ≥ 1`, it contains every `ψⁿ x`. -/
theorem adams_mem {I : Ideal R} {x : R} (hx : ∀ n ≠ 0, Λ.lambda n x ∈ I) (n : ℕ) :
    Λ.adams n x ∈ I := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [adams_eq_sum]
  refine add_mem (sum_mem fun i hi => ?_) (I.mul_mem_left _ (hx n hn))
  exact I.mul_mem_right _ (I.mul_mem_left _ (hx i (by rw [mem_Ico] at hi; omega)))

variable {Λ} in
/-- **The Adams operations multiply degrees**: if `λᵏ x` lies in the graded piece `𝒜 (k • i)` for
every `k ≠ 0`, then `ψⁿ x` lies in `𝒜 (n • i)`. -/
theorem adams_mem_graded {ι S : Type*} [AddMonoid ι] [SetLike S R] [AddSubgroupClass S R]
    {𝒜 : ι → S} [SetLike.GradedMonoid 𝒜] {i : ι} {x : R}
    (hx : ∀ k ≠ 0, Λ.lambda k x ∈ 𝒜 (k • i)) (n : ℕ) : Λ.adams n x ∈ 𝒜 (n • i) := by
  -- the pieces `𝒜 (k • i)` form a grading by `ℕ`, in which `λ^(r + 1) x` has degree `r + 1`
  have := SetLike.GradedMonoid.comp 𝒜 (multiplesHom ι i)
  have := AddSubgroupClass.zsmulMemClass (S := S) (M := R)
  rw [adams_eq_aeval_lambdaAdamsPoly]
  simpa only [Function.comp_apply, multiplesHom_apply] using
    (isWeightedHomogeneous_lambdaAdamsPoly n).aeval_mem (𝒜 := 𝒜 ∘ multiplesHom ι i)
      fun r => by simpa only [Function.comp_apply, multiplesHom_apply] using hx _ r.succ_ne_zero

variable {Λ} in
/-- **From the Adams operations to the λ-operations.** Let `F` be a decreasing multiplicative
filtration by ideals with torsion-free quotients, `λⁿ x ∈ F n` for every `n`, and `ψ` a ring
endomorphism with `ψ (ψⁿ x) ≡ cⁿ ψⁿ x` modulo `F (n + 1)` for every `n`. Then
`ψ (λⁿ x) ≡ cⁿ λⁿ x` modulo `F (n + 1)`, by Newton's identities. -/
theorem map_lambda_sub_pow_mul_mem {F : ℕ → Ideal R} [SetLike.GradedMonoid F] (hF : Antitone F)
    (htors : ∀ n (i : ℕ) (a : R), i ≠ 0 → (i : R) * a ∈ F n → a ∈ F n) (ψ : R →+* R) (c : R)
    {x : R} (hlambda : ∀ n, Λ.lambda n x ∈ F n)
    (hψ : ∀ n, ψ (Λ.adams n x) - c ^ n * Λ.adams n x ∈ F (n + 1)) (n : ℕ) :
    ψ (Λ.lambda n x) - c ^ n * Λ.lambda n x ∈ F (n + 1) := by
  have hadams (n : ℕ) : Λ.adams n x ∈ F n := by
    simpa using adams_mem_graded (𝒜 := F) (i := 1) (fun k _ => by simpa using hlambda k) n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine htors _ n _ hn ?_
  -- Newton's identity turns `n (ψ (λⁿ x) - cⁿ λⁿ x)` into a sum over the smaller `λⁱ x`
  have hsum : ∑ p ∈ antidiagonal n, (-1) ^ p.1 * (ψ (Λ.lambda p.1 x) * ψ (Λ.adams p.2 x) -
      c ^ n * (Λ.lambda p.1 x * Λ.adams p.2 x)) ∈ F (n + 1) := by
    refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
    rcases eq_or_ne p.2 0 with h0 | h0
    · simp [h0]
    rw [mem_antidiagonal] at hp
    rw [← hp]
    exact Ideal.mul_sub_pow_mul_mem hF (hlambda p.1) (hadams p.2) (ih p.1 (by omega)) (hψ p.2)
  have hN := Λ.sum_antidiagonal_lambda_mul_adams n x
  have hN' := congrArg ψ hN
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] at hN'
  have hsum' : ∑ p ∈ antidiagonal n, (-1) ^ p.1 * (ψ (Λ.lambda p.1 x) * ψ (Λ.adams p.2 x) -
      c ^ n * (Λ.lambda p.1 x * Λ.adams p.2 x)) =
        (-1) ^ (n + 1) * (n * (ψ (Λ.lambda n x) - c ^ n * Λ.lambda n x)) := by
    have hsplit : ∑ p ∈ antidiagonal n, (-1) ^ p.1 * (ψ (Λ.lambda p.1 x) * ψ (Λ.adams p.2 x) -
        c ^ n * (Λ.lambda p.1 x * Λ.adams p.2 x)) =
          ∑ p ∈ antidiagonal n, (-1) ^ p.1 * ψ (Λ.lambda p.1 x) * ψ (Λ.adams p.2 x) -
            c ^ n * ∑ p ∈ antidiagonal n, (-1) ^ p.1 * Λ.lambda p.1 x * Λ.adams p.2 x := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [hsplit]
    linear_combination hN' - c ^ n * hN
  rwa [hsum', Ideal.unit_mul_mem_iff_mem _ (isUnit_one.neg.pow _)] at hsum

variable {Λ} in
/-- **From the scalars of the Adams operations to those of the λ-operations.** Let `F` be a
decreasing multiplicative filtration by ideals, `n ≥ 1` and `x ∈ F n` with `ψᵏ x ≡ kⁿ x` modulo
`F (n + 1)` for every `k ≥ 1`. If `R / F (n + 1)` is torsion-free, then
`λᵏ x ≡ (-1)ᵏ⁺¹ kⁿ⁻¹ x` modulo `F (n + 1)` for every `k ≥ 1`, by Newton's identities. -/
theorem lambda_sub_neg_one_pow_mul_pow_mul_mem_of_adams {F : ℕ → Ideal R} [SetLike.GradedMonoid F]
    (hF : Antitone F) {n : ℕ} (htors : ∀ (i : ℕ) (a : R), i ≠ 0 → (i : R) * a ∈ F (n + 1) →
      a ∈ F (n + 1)) (hn : n ≠ 0) {x : R} (hx : x ∈ F n)
    (hψ : ∀ k ≠ 0, Λ.adams k x - k ^ n * x ∈ F (n + 1)) {k : ℕ} (hk : k ≠ 0) :
    Λ.lambda k x - (-1) ^ (k + 1) * k ^ (n - 1) * x ∈ F (n + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  refine htors k _ hk ?_
  have hsum : ∑ i ∈ Ico 1 k, (-1) ^ (i + 1) * Λ.lambda i x * Λ.adams (k - i) x ∈ F (n + 1) :=
    sum_mem fun i hi => by
      rw [mem_Ico] at hi
      exact hF (by omega) (SetLike.mul_mem_graded
        (Ideal.mul_mem_left _ _ (Ideal.mem_of_sub_mul_mem hF hx (ih i hi.2 (by omega))))
        (Ideal.mem_of_sub_mul_mem hF hx (hψ (k - i) (by omega))))
  convert Ideal.mul_mem_left _ ((-1) ^ (k + 1)) (sub_mem (hψ k hk) hsum) using 1
  rw [mul_sub, natCast_mul_lambda, ← mul_pow_sub_one hn (k : R)]
  ring

/-! ### Line elements -/

/-- A line element `l` has Adams operations `ψⁿ l = lⁿ` for `n ≥ 1`. -/
theorem IsLine.adams_eq_pow {Λ : PreLambdaStructure R} {l : R} (h : Λ.IsLine l) {n : ℕ}
    (hn : n ≠ 0) :
    Λ.adams n l = l ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · exact absurd rfl hn
    · simp
    rw [adams_eq_sum, h.lambda_eq_zero (by omega), mul_zero, add_zero,
      sum_eq_single_of_mem 1 (by simp)]
    · rw [Nat.add_sub_cancel, ih (n + 1) (by omega) (by omega), lambda_one]
      ring
    · intro i hi hi1
      rw [h.lambda_eq_zero (by simp at hi; omega), mul_zero, zero_mul]

end PreLambdaStructure

/-! ### Naturality -/

namespace PreLambdaHom

variable {R S : Type*} [CommRing R] [CommRing S]
variable {Λ : PreLambdaStructure R} {Λ' : PreLambdaStructure S}

/-- A morphism of pre-λ structures carries the Adams series of `x` to that of its image. -/
theorem map_adamsSeries (f : PreLambdaHom Λ Λ') (x : R) :
    PowerSeries.map (f : R →+* S) (Λ.adamsSeries x) = Λ'.adamsSeries (f x) := by
  have hrescale : PowerSeries.map (f : R →+* S) (rescale (-1) (Λ.totalSeries x)) =
      rescale (-1) (Λ'.totalSeries (f x)) := by
    rw [← map_totalSeries, ← rescale_map, map_neg, map_one]
  rw [Λ'.eq_adamsSeries_iff, ← hrescale, ← map_mul, Λ.rescale_totalSeries_mul_adamsSeries,
    map_neg, map_mul, map_X, ← derivative_map]

/-- **Morphisms of pre-λ structures commute with Adams operations.** -/
@[simp]
theorem map_adams (f : PreLambdaHom Λ Λ') (n : ℕ) (x : R) :
    f (Λ.adams n x) = Λ'.adams n (f x) := by
  simpa using congrArg (coeff n) (f.map_adamsSeries x)

end PreLambdaHom

/-! ### The binomial and line-monomial structures -/

namespace PreLambdaStructure

section Binomial

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The binomial Adams series is `∑_{n ≥ 1} x tⁿ`. -/
theorem binomial_adamsSeries (x : R) :
    (binomial R).adamsSeries x = PowerSeries.mk fun k => if k = 0 then 0 else x := by
  -- Rescale the differential equation `(1 + X) (1 + X)^x' = x (1 + X)^x` of `λ_t(x)` to `-t`,
  -- and cancel the unit `1 - X`.
  have h := congrArg (fun φ => rescale (-1 : R) (X * φ))
    (one_add_X_mul_derivative_binomialSeries (A := R) x)
  rw [mul_left_comm, map_mul, rescale_X_mul_derivative] at h
  simp only [map_add, map_one, rescale_X, smul_eq_C_mul, map_mul, rescale_C, map_neg,
    neg_one_mul] at h
  have hφ : (1 - X) * (PowerSeries.mk fun k => if k = 0 then (0 : R) else x) = C x * X := by
    ext k
    rcases k with _ | _ | k <;> simp [sub_mul, coeff_succ_X_mul, coeff_X]
  rw [eq_comm, eq_adamsSeries_iff, totalSeries_binomial]
  refine (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 - X : R⟦X⟧)).mul_left_cancel ?_
  rw [mul_left_comm, hφ]
  linear_combination h

/-- **The binomial Adams operations are the identity**: `ψⁿ x = x` for `n ≥ 1`. -/
@[simp]
theorem binomial_adams_apply {n : ℕ} (hn : n ≠ 0) (x : R) : (binomial R).adams n x = x := by
  rw [adams_apply, binomial_adamsSeries, coeff_mk]
  simp [hn]

end Binomial

/-- The Adams series, in the line-monomial structure, of a coefficient `a` placed at a monomial
`[m]` is the Adams series of `a` with `t` rescaled by `[m]`. -/
theorem adamsSeries_lineMonomial_single {A M : Type*} [CommRing A] [CommMonoid M]
    {Λ : PreLambdaStructure A} (m : M) (a : A) :
    (lineMonomial Λ M).adamsSeries (MonoidAlgebra.single m a) =
      rescale (MonoidAlgebra.of A M m)
        (PowerSeries.map MonoidAlgebra.singleOneRingHom (Λ.adamsSeries a)) := by
  -- Rescaling `t` by `[m]` commutes with `t ↦ -t` and with the derivation `t d/dt`.
  have h : rescale (-1) ((lineMonomial Λ M).totalSeries (MonoidAlgebra.single m a)) =
      rescale (MonoidAlgebra.of A M m)
        (PowerSeries.map MonoidAlgebra.singleOneRingHom (rescale (-1) (Λ.totalSeries a))) := by
    rw [totalSeries_lineMonomial_single, rescale_rescale, mul_comm, ← rescale_rescale,
      ← rescale_map, map_neg, map_one]
  rw [eq_comm, eq_adamsSeries_iff, h, ← map_mul, ← map_mul, rescale_totalSeries_mul_adamsSeries]
  simp only [map_neg, map_mul (PowerSeries.map _), map_X, ← derivative_map,
    rescale_X_mul_derivative]

/-- In the line-monomial structure on `A[M]`, `ψⁿ (a [m]) = ψⁿ(a) [mⁿ]`. -/
@[simp]
theorem lineMonomial_adams_single {A M : Type*} [CommRing A] [CommMonoid M]
    {Λ : PreLambdaStructure A} (n : ℕ) (m : M) (a : A) :
    (lineMonomial Λ M).adams n (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (m ^ n) (Λ.adams n a) := by
  rw [adams_apply, adamsSeries_lineMonomial_single, coeff_rescale]
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_pow]

/-- In the line-monomial structure on `ℤ[M]`, `ψⁿ (∑ cₘ [m]) = ∑ cₘ [m]ⁿ` for `n ≥ 1`. -/
theorem lineMonomial_adams {M : Type*} [CommMonoid M] {n : ℕ} (hn : n ≠ 0)
    (x : MonoidAlgebra ℤ M) :
    (lineMonomial (binomial ℤ) M).adams n x =
      ∑ m ∈ x.coeff.support, x.coeff m • MonoidAlgebra.of ℤ M m ^ n := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum]
  refine (map_sum _ _ _).trans (sum_congr rfl fun m _ => ?_)
  rw [lineMonomial_adams_single, binomial_adams_apply hn]
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_pow]

/-- In the line-monomial structure on a monoid algebra over a ring in which `1` is a line element,
`ψⁿ [m] = [mⁿ]` for `n ≥ 1`. -/
theorem lineMonomial_adams_of {A M : Type*} [CommRing A] [CommMonoid M] {Λ : PreLambdaStructure A}
    (h : Λ.IsLine 1) {n : ℕ} (hn : n ≠ 0) (m : M) :
    (lineMonomial Λ M).adams n (MonoidAlgebra.of A M m) = MonoidAlgebra.of A M (m ^ n) := by
  rw [MonoidAlgebra.of_apply, lineMonomial_adams_single, h.adams_eq_pow hn, one_pow,
    MonoidAlgebra.of_apply]

end PreLambdaStructure

end TauCeti
