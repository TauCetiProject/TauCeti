/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.HahnSeries.Summable
import TauCeti.RingTheory.MvPolynomial.Kronecker

/-!
# Specializing a multivariate power series at one

Let `y` be a power series in the variables `X s`, `s : σ`, whose coefficients lie in a commutative
semiring `S` mapped to the Hahn series `R⟦Γ⟧`, such as the rational functions `K(t)` inside the
Laurent series `K((t))`. The value `y(1, …, 1)` should be the sum of all coefficients of `y`, which
need not make sense. The relation `MvPowerSeries.HasSumAtOne y z` says that the coefficients, read
in `R⟦Γ⟧`, form a summable family of Hahn series, and that its formal sum is `z`. This value is
unique when it exists, and it is additive and multiplicative.

The main theorem is that specialization at one preserves algebraicity
(`MvPowerSeries.HasSumAtOne.isAlgebraic`): over a commutative ring `S` and in finitely many
variables, if `y` is algebraic over the polynomials `S[X]` and `y(1, …, 1) = z`, then `z` is
algebraic over `S`. In one variable `X`, take a nonzero relation `∑ Pᵢ yⁱ = 0` with coefficients
`Pᵢ` in `S[X]`. As long as all `Pᵢ` vanish at one, divide them by `X - 1`, which is a unit of the
power series; specializing the final relation at one gives a nonzero relation for `z`. Several
variables are reduced to one by the Kronecker substitution `X s ↦ X ^ e s`: it keeps the value at
one, and for a suitable choice of the positive exponents `e s` it does not kill a given nonzero
polynomial (`Finsupp.exists_injOn_weight`).

## Main definitions

* `MvPowerSeries.HasSumAtOne y z`: the value of `y` at `(1, …, 1)` is defined and equal to `z`.

## Main results

* `MvPowerSeries.HasSumAtOne.unique`, `MvPowerSeries.HasSumAtOne.add`,
  `MvPowerSeries.HasSumAtOne.mul`, `MvPowerSeries.HasSumAtOne.pow`: the value at one is unique,
  additive and multiplicative.
* `MvPowerSeries.hasSumAtOne_monomial`, `MvPowerSeries.hasSumAtOne_C`,
  `MvPowerSeries.hasSumAtOne_X`: the values of monomials, constants and variables.
* `MvPowerSeries.HasSumAtOne.subst_X_pow`: the Kronecker substitution `X s ↦ X ^ e s`, with
  positive exponents, keeps the value at one.
* `Polynomial.hasSumAtOne_coe`: the value at one of a polynomial in one variable is the
  evaluation at one.
* `MvPowerSeries.HasSumAtOne.isAlgebraic`: the value at one of an algebraic series is algebraic.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Proposition 6.1.12, p. 168, over a field. The proof there sets the variables to one one at a
  time; here a single Kronecker substitution reduces to one variable.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0),
  `EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean`, formalizes Stanley's statement.
-/

public section

noncomputable section

open HahnSeries (SummableFamily)
open scoped HahnSeries

namespace MvPowerSeries

variable {σ Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

section Semiring

variable [Semiring R] [CommSemiring S] [Algebra S R⟦Γ⟧]
variable {y y' : MvPowerSeries σ S} {z z' : R⟦Γ⟧}

/-- `HasSumAtOne y z` says that the value of `y` at `(1, …, 1)` is defined and equal to `z`: the
coefficients of `y`, read in `R⟦Γ⟧`, form a summable family with formal sum `z`. -/
def HasSumAtOne (y : MvPowerSeries σ S) (z : R⟦Γ⟧) : Prop :=
  ∃ s : SummableFamily Γ R (σ →₀ ℕ), (∀ d, s d = algebraMap S R⟦Γ⟧ (coeff d y)) ∧ s.hsum = z

/-- The defining property of `HasSumAtOne`, in terms of a summable family. -/
theorem hasSumAtOne_iff :
    HasSumAtOne y z ↔ ∃ s : SummableFamily Γ R (σ →₀ ℕ),
      (∀ d, s d = algebraMap S R⟦Γ⟧ (coeff d y)) ∧ s.hsum = z :=
  .rfl

namespace HasSumAtOne

/-- A power series has at most one value at one. -/
theorem unique (h : HasSumAtOne y z) (h' : HasSumAtOne y z') : z = z' := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  rw [SummableFamily.ext fun d => (hs d).trans (ht d).symm]

/-- The value at one is additive. -/
theorem add (h : HasSumAtOne y z) (h' : HasSumAtOne y' z') :
    HasSumAtOne (y + y') (z + z') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s + t, fun d => by simp [hs, ht], SummableFamily.hsum_add⟩

/-- The value at one is multiplicative. -/
theorem mul (h : HasSumAtOne y z) (h' : HasSumAtOne y' z') :
    HasSumAtOne (y * y') (z * z') := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  -- Sum the products of the members of the two families over the antidiagonals.
  have hf (d : σ →₀ ℕ) : ((fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2) ⁻¹' {d}).Finite :=
    (Finset.HasAntidiagonal.antidiagonal d).finite_toSet.subset fun p hp => by simpa using hp
  refine ⟨(s.mul t).mapDomain _ hf, fun d => ?_, by
    rw [SummableFamily.hsum_mapDomain, SummableFamily.hsum_mul]⟩
  rw [SummableFamily.mapDomain_apply _ _ fun _ => Finset.HasAntidiagonal.mem_antidiagonal,
    coeff_mul, map_sum]
  simp [hs, ht]

end HasSumAtOne

/-- The value at one of a monomial is its coefficient. -/
theorem hasSumAtOne_monomial (d : σ →₀ ℕ) (c : S) :
    HasSumAtOne (monomial d c) (algebraMap S R⟦Γ⟧ c) := by
  classical
  refine ⟨SummableFamily.single d (algebraMap S R⟦Γ⟧ c), fun d' => ?_,
    SummableFamily.hsum_single _ _⟩
  rw [coeff_monomial]
  split_ifs with h <;> simp [h]

/-- The value at one of a constant series is the constant. -/
theorem hasSumAtOne_C (c : S) : HasSumAtOne (C c : MvPowerSeries σ S) (algebraMap S R⟦Γ⟧ c) := by
  simpa [monomial_zero_eq_C_apply] using hasSumAtOne_monomial (R := R) (Γ := Γ) (0 : σ →₀ ℕ) c

/-- The value at one of a variable is one. -/
theorem hasSumAtOne_X (s : σ) : HasSumAtOne (X s : MvPowerSeries σ S) (1 : R⟦Γ⟧) := by
  simpa [X] using hasSumAtOne_monomial (R := R) (Γ := Γ) (Finsupp.single s 1) (1 : S)

/-- The value at one of the zero series is zero. -/
@[simp] theorem hasSumAtOne_zero : HasSumAtOne (0 : MvPowerSeries σ S) (0 : R⟦Γ⟧) := by
  simpa using hasSumAtOne_C (σ := σ) (R := R) (Γ := Γ) (0 : S)

/-- The value at one of the series `1` is one. -/
@[simp] theorem hasSumAtOne_one : HasSumAtOne (1 : MvPowerSeries σ S) (1 : R⟦Γ⟧) := by
  simpa using hasSumAtOne_C (σ := σ) (R := R) (Γ := Γ) (1 : S)

/-- The value at one is compatible with powers. -/
theorem HasSumAtOne.pow (h : HasSumAtOne y z) (n : ℕ) : HasSumAtOne (y ^ n) (z ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul h

end Semiring

section Substitution

variable [Semiring R] [CommRing S] [Algebra S R⟦Γ⟧] [Finite σ] {y : MvPowerSeries σ S}
  {z : R⟦Γ⟧} {e : σ → ℕ}

/-- The substitution `X s ↦ X ^ e s` with positive exponents is a valid substitution. -/
private theorem hasSubst_X_pow (he : ∀ s, 0 < e s) :
    HasSubst fun s => (PowerSeries.X : PowerSeries S) ^ e s :=
  hasSubst_of_constantCoeff_zero fun s => by
    simp [PowerSeries.X_apply, (he s).ne']

/-- After the substitution `X s ↦ X ^ e s`, the coefficient of `X ^ n` is the sum of the
coefficients of the exponents of weight `n`. -/
private theorem coeff_subst_X_pow (he : ∀ s, 0 < e s) {n : Unit →₀ ℕ} {t : Finset (σ →₀ ℕ)}
    (ht : ∀ d, d ∈ t ↔ Finsupp.single () (Finsupp.weight e d) = n) :
    coeff n (subst (fun s => (PowerSeries.X : PowerSeries S) ^ e s) y) = ∑ d ∈ t, coeff d y := by
  rw [coeff_subst (hasSubst_X_pow he)]
  have hprod (d : σ →₀ ℕ) : (d.prod fun s k => ((PowerSeries.X : PowerSeries S) ^ e s) ^ k) =
      X () ^ Finsupp.weight e d := by
    simp [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← pow_mul, mul_comm,
      Finset.prod_pow_eq_pow_sum, PowerSeries.X_apply]
  simp only [hprod, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_sum_of_support_subset (s := t) _ fun d hd => (ht d).2 ?_]
  · exact Finset.sum_congr rfl fun d hd => ite_eq_left ((ht d).1 hd).symm
  · by_contra h
    exact hd (ite_eq_right (Ne.symm h))

/-- The Kronecker substitution `X s ↦ X ^ e s`, with positive exponents, from series in finitely
many variables to series in one variable, keeps the value at one. -/
theorem HasSumAtOne.subst_X_pow (he : ∀ s, 0 < e s) (h : HasSumAtOne y z) :
    HasSumAtOne (subst (fun s => (PowerSeries.X : PowerSeries S) ^ e s) y :
      PowerSeries S) z := by
  obtain ⟨s, hs, rfl⟩ := h
  have hf (n : Unit →₀ ℕ) :
      ((fun d : σ →₀ ℕ => Finsupp.single () (Finsupp.weight e d)) ⁻¹' {n}).Finite :=
    (Finsupp.finite_of_nat_weight_eq e (fun s => (he s).ne') (n ())).subset fun d hd => by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hd
      simp [← hd]
  refine ⟨s.mapDomain _ hf, fun n => ?_, s.hsum_mapDomain hf⟩
  have ht (d : σ →₀ ℕ) : d ∈ (hf n).toFinset ↔ Finsupp.single () (Finsupp.weight e d) = n := by
    simp
  rw [coeff_subst_X_pow he ht, map_sum, SummableFamily.mapDomain_apply _ hf ht]
  simp [hs]

end Substitution

end MvPowerSeries

namespace Polynomial

open MvPowerSeries

variable {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [Semiring R] [CommSemiring S] [Algebra S R⟦Γ⟧]

/-- The value at one of a polynomial in one variable is its evaluation at one. -/
theorem hasSumAtOne_coe (p : Polynomial S) :
    HasSumAtOne (p : PowerSeries S) (algebraMap S R⟦Γ⟧ (p.eval 1)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simpa [coe_C, PowerSeries.C_apply] using hasSumAtOne_C (σ := Unit) (R := R) (Γ := Γ) a
  | add p q hp hq => simpa using hp.add hq
  | monomial n a h =>
    simpa [pow_succ, ← mul_assoc, PowerSeries.X_apply] using
      h.mul (hasSumAtOne_X (R := R) (Γ := Γ) ())

end Polynomial

namespace MvPowerSeries.HasSumAtOne

variable {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- If a series `w` in one variable has the value `z` at one, then for a polynomial `Q` whose
coefficients are polynomials, `Q(w)` has as value at one `Q(z)` with the coefficients evaluated at
one. -/
private theorem aeval {S : Type*} [Semiring R] [CommSemiring S] [Algebra S R⟦Γ⟧]
    {w : PowerSeries S} {z : R⟦Γ⟧} (h : HasSumAtOne w z) (Q : Polynomial (Polynomial S)) :
    HasSumAtOne (Polynomial.aeval w Q)
      (Polynomial.aeval z (Q.map (Polynomial.evalRingHom 1))) := by
  induction Q using Polynomial.induction_on with
  | C a =>
    simpa [PowerSeries.algebraMap_apply'] using Polynomial.hasSumAtOne_coe (R := R) (Γ := Γ) a
  | add p q hp hq => simpa using hp.add hq
  | monomial n a ih => simpa [pow_succ, ← mul_assoc] using ih.mul h

/-- If a series `w` in one variable is a root of a nonzero polynomial `Q` whose coefficients are
polynomials, then it is a root of such a polynomial whose coefficients do not all vanish at one:
divide `Q` by `X - 1`, which is a unit of the power series, as long as all its coefficients vanish
at one. -/
private theorem exists_aeval_eq_zero_and_map_ne_zero {S : Type*} [CommRing S]
    {w : PowerSeries S} {Q : Polynomial (Polynomial S)} (hQ : Q ≠ 0)
    (hQw : Polynomial.aeval w Q = 0) :
    ∃ Q' : Polynomial (Polynomial S),
      Polynomial.aeval w Q' = 0 ∧ Q'.map (Polynomial.evalRingHom 1) ≠ 0 := by
  obtain _ | _ := subsingleton_or_nontrivial S
  · exact absurd (Subsingleton.elim Q 0) hQ
  have hu :
      IsUnit (algebraMap (Polynomial S) (PowerSeries S) (Polynomial.X - Polynomial.C 1)) := by
    simp [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.algebraMap_apply']
  -- Induction on a strict bound for the degrees of the nonzero coefficients of `Q`.
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, Q.coeff i ≠ 0 → (Q.coeff i).natDegree < N :=
    ⟨(Q.support.sup fun i => (Q.coeff i).natDegree) + 1, fun i hi => Nat.lt_succ_of_le <|
      Finset.le_sup (f := fun i => (Q.coeff i).natDegree) (Polynomial.mem_support_iff.2 hi)⟩
  induction N generalizing Q with
  | zero =>
    obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 :=
      ⟨Q.natDegree, by rwa [Polynomial.coeff_natDegree, Ne, Polynomial.leadingCoeff_eq_zero]⟩
    exact absurd (hN i hi) (Nat.not_lt_zero _)
  | succ N ih =>
    by_cases h1 : Q.map (Polynomial.evalRingHom 1) = 0
    · -- Every coefficient of `Q` vanishes at one, so `Q` is divisible by `X - 1`.
      obtain ⟨Q₁, rfl⟩ : Polynomial.C (Polynomial.X - Polynomial.C 1) ∣ Q :=
        (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => Polynomial.dvd_iff_isRoot.2 <| by
          simpa using congrArg (fun q => q.coeff i) h1
      rw [map_mul, Polynomial.aeval_C, hu.mul_right_eq_zero] at hQw
      refine ih (right_ne_zero_of_mul hQ) hQw fun i hi => ?_
      have hm := Polynomial.monic_X_sub_C (1 : S)
      have h := hN i (by rw [Polynomial.coeff_C_mul]; exact hm.mul_right_ne_zero hi)
      rw [Polynomial.coeff_C_mul, hm.natDegree_mul' hi, Polynomial.natDegree_X_sub_C] at h
      omega
    · exact ⟨Q, hQw, h1⟩

/-- A series in one variable that is a root of a nonzero polynomial with polynomial coefficients
has an algebraic value at one, when the value is defined. -/
private theorem isAlgebraic_of_aeval_eq_zero {S : Type*} [Ring R] [CommRing S] [Algebra S R⟦Γ⟧]
    {w : PowerSeries S} {z : R⟦Γ⟧} (h : HasSumAtOne w z) {Q : Polynomial (Polynomial S)}
    (hQ : Q ≠ 0) (hQw : Polynomial.aeval w Q = 0) : IsAlgebraic S z := by
  obtain ⟨Q', hQ'w, hQ'⟩ := exists_aeval_eq_zero_and_map_ne_zero hQ hQw
  have hz := aeval h Q'
  rw [hQ'w] at hz
  exact ⟨_, hQ', hz.unique hasSumAtOne_zero⟩

end MvPowerSeries.HasSumAtOne

namespace MvPowerSeries

variable {σ Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [Ring R] [CommRing S] [Algebra S R⟦Γ⟧] [Finite σ] {y : MvPowerSeries σ S} {z : R⟦Γ⟧}

/-- **Specialization at one preserves algebraicity.** In finitely many variables over a commutative
ring `S`, if a power series is algebraic over the polynomials and its value at `(1, …, 1)` is
defined, then this value is algebraic over `S`. -/
theorem HasSumAtOne.isAlgebraic (h : HasSumAtOne y z) (hy : IsAlgebraic (MvPolynomial σ S) y) :
    IsAlgebraic S z := by
  obtain ⟨P, hP, hPy⟩ := hy
  obtain ⟨i, hi⟩ : ∃ i, P.coeff i ≠ 0 :=
    ⟨P.natDegree, by rwa [Polynomial.coeff_natDegree, Ne, Polynomial.leadingCoeff_eq_zero]⟩
  -- A Kronecker substitution keeps the coefficient `P i` nonzero.
  obtain ⟨e, he, hinj⟩ := Finsupp.exists_injOn_weight (P.coeff i).support
  obtain ⟨μ, hμ⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hi)
  let κ : MvPolynomial σ S →ₐ[S] Polynomial S := MvPolynomial.aeval fun s => Polynomial.X ^ e s
  have hκ : (algebraMap (Polynomial S) (PowerSeries S)).comp κ.toRingHom =
      (substAlgHom (hasSubst_X_pow he)).toRingHom.comp
        (algebraMap (MvPolynomial σ S) (MvPowerSeries σ S)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun s => ?_ <;>
      simp [κ, PowerSeries.algebraMap_apply', MvPowerSeries.algebraMap_apply',
        subst_X (hasSubst_X_pow he), PowerSeries.C_apply]
  refine isAlgebraic_of_aeval_eq_zero (h.subst_X_pow he)
    (Q := P.map κ.toRingHom) (fun h0 => ?_) ?_
  · have h0 := congrArg (fun Q => (Q.coeff i).coeff (Finsupp.weight e μ)) h0
    simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.coeff_zero] at h0
    rw [MvPolynomial.coeff_aeval_X_pow_weight hinj subset_rfl hμ] at h0
    exact MvPolynomial.mem_support_iff.1 hμ h0
  · have h0 := congrArg (substAlgHom (R := S) (hasSubst_X_pow (S := S) he)).toRingHom hPy
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, ← hκ, ← Polynomial.eval₂_map,
      ← Polynomial.aeval_def] at h0
    simpa [substAlgHom_apply] using h0

end MvPowerSeries
