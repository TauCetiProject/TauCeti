/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.LinearAlgebra.Matrix.Hankel
public import TauCeti.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.OffsetSign

/-!
# Padé pairs and the Padé approximant of a formal power series

For a formal power series `f` over a field `K` and `m n : ℕ`, a *Padé pair* of type `(m, n)` is
a pair of polynomials `p`, `q` with `deg p ≤ m`, `deg q ≤ n`, `q ≠ 0` and
`p − f q = O(X^{m+n+1})`. Padé pairs always exist, because the conditions on `q` are `n`
homogeneous linear equations in its `n + 1` coefficients, and any two pairs `(p, q)`, `(P, Q)`
satisfy `p Q = P q`, because `p Q − P q` has degree at most `m + n` and order at least
`m + n + 1`. The common quotient `p/q` is the *Padé approximant* `r_{mn}` of `f` in the
convention of Frobenius and Trefethen, which, unlike Baker's `[m/n]`, exists for every `f`, `m`
and `n`.

## Main definitions

* `PowerSeries.IsPadePair f m n p q`: `(p, q)` is a Padé pair of type `(m, n)` for `f`.
* `PowerSeries.pade f m n`: the Padé approximant `r_{mn}`, a rational function.
* `PowerSeries.IsBakerPade f m n A B`: `A/B` is the Baker approximant `[m/n]`, normalized by
  `B(0) = 1`.
* `PowerSeries.padeHankel f m n`: the `n × n` Hankel matrix with entries `c_{m−n+i+j+1}`.

## Main results

* `PowerSeries.isPadePair_iff_coeff`, `PowerSeries.isPadePair_iff_eq_trunc`: a Padé pair in terms of
  coefficients; the numerator is the truncation of `f q` at degree `m`, and the coefficients of
  `f q` of index `m + 1, …, m + n` vanish.
* `PowerSeries.IsPadePair.mul_num_eq_trunc`: for `deg Q ≤ n`, the product `Q p` is the truncation of
  `Q f q` below degree `m + n + 1`.
* `PowerSeries.IsPadePair.mul_eq_mul`: two Padé pairs of the same type satisfy `p Q = P q`, over any
  commutative ring.
* `PowerSeries.exists_isPadePair`, `PowerSeries.exists_padePair_and_eq_cross`: Padé pairs exist over
  a field.
* `PowerSeries.IsPadePair.pade_eq`: `pade f m n = p/q` for every Padé pair `(p, q)`.
* `PowerSeries.isPadePair_trunc_one`, `PowerSeries.pade_zero_right`: `r_{m0}` is the Taylor section
  of degree `m`.
* `PowerSeries.IsBakerPade.isPadePair`, `PowerSeries.IsBakerPade.pade_eq`: a Baker approximant is a
  Padé pair, and equals `r_{mn}`.
* `PowerSeries.IsBakerPade.map`: Baker approximants are preserved by ring homomorphisms.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 27,
  (27.5) and Theorems 27.1 and 27.3.
* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., CUP, 1996, §1.4,
  (4.6)–(4.8), pp. 21–22.
* B. Braams, `lean-NASC`, file `NASC/Approximation/RationalAndPade.lean`,
  <https://github.com/bjbraams/lean-NASC>: `exists_padePair_and_eq_cross` there is the existence
  and cross-multiplication theorem for a coefficient sequence; the proofs here are adapted from
  it to the divisibility form of the order condition.
-/

public section

noncomputable section

open Polynomial

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- The Hankel matrix of Baker and Graves-Morris, zero-based: the `n × n` matrix with entries
`c_{m−n+i+j+1}`, `0 ≤ i, j < n`, where `c_k = 0` for `k < 0`. -/
def padeHankel (f : PowerSeries R) (m n : ℕ) : Matrix (Fin n) (Fin n) R :=
  TauCeti.hankelMatrix (fun k => coeffZ f ((m : ℤ) - n + k + 1)) n

/-- The entries of `padeHankel`. -/
@[simp]
theorem padeHankel_apply (f : PowerSeries R) (m n : ℕ) (i j : Fin n) :
    padeHankel f m n i j = coeffZ f ((m : ℤ) - n + i + j + 1) := by
  simp only [padeHankel, TauCeti.hankelMatrix_apply, Nat.cast_add, add_assoc]

end Semiring

section CommRing

variable {R : Type*} [CommRing R] {f : PowerSeries R} {m n : ℕ} {p q P Q A B : R[X]}

/-- Substituting `uX` for `X` scales the Padé Hankel determinant of type `(m, n)` by
`u^(m * n)`, including when the matrix has negative coefficient indices. -/
theorem det_padeHankel_rescale (u : R) (f : PowerSeries R) (m n : ℕ) :
    (padeHankel (rescale u f) m n).det = u ^ (m * n) * (padeHankel f m n).det := by
  let p : Fin n → ℤ := fun i ↦ m - (i.rev.val : ℤ)
  let q : Fin n → ℤ := fun j ↦ j.val
  have hoff (i j : Fin n) : (m : ℤ) - n + i + j + 1 = p i + q j := by
    simp only [p, q, Fin.val_rev]
    omega
  have hz (i j : Fin n) (h : p i + q j < 0) : padeHankel f m n i j = 0 := by
    rw [padeHankel_apply, hoff, coeffZ_of_neg _ h]
  have hmat : padeHankel (rescale u f) m n =
      Matrix.of fun i j ↦ u ^ (p i + q j).toNat * padeHankel f m n i j := by
    ext i j
    simp only [Matrix.of_apply, padeHankel_apply, hoff, coeffZ_def, coeff_rescale]
    split <;> simp
  -- Pair each row with the reversed column to get constant total offset m.
  have hsum : (∑ i, p i + ∑ j, q j) = ((m * n : ℕ) : ℤ) := by
    rw [← Equiv.sum_comp Fin.revPerm q, ← Finset.sum_add_distrib]
    simp [p, q, mul_comm]
  rw [hmat, Matrix.det_pow_toNat_mul _ p q hz, hsum, Int.toNat_natCast]

/-- `(p, q)` is a Padé pair of type `(m, n)` for the power series `f`: `deg p ≤ m`,
`deg q ≤ n`, `q ≠ 0` and `p − f q = O(X^{m+n+1})`. -/
def IsPadePair (f : PowerSeries R) (m n : ℕ) (p q : R[X]) : Prop :=
  p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
    PowerSeries.X ^ (m + n + 1) ∣ (p : PowerSeries R) - f * (q : PowerSeries R)

/-- The defining property of `IsPadePair`. -/
theorem isPadePair_iff :
    IsPadePair f m n p q ↔ p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
      PowerSeries.X ^ (m + n + 1) ∣ (p : PowerSeries R) - f * (q : PowerSeries R) := Iff.rfl

/-- The numerator of a Padé pair has degree at most `m`. -/
theorem IsPadePair.natDegree_num_le (h : IsPadePair f m n p q) : p.natDegree ≤ m := h.1

/-- The denominator of a Padé pair has degree at most `n`. -/
theorem IsPadePair.natDegree_den_le (h : IsPadePair f m n p q) : q.natDegree ≤ n := h.2.1

/-- The denominator of a Padé pair is nonzero. -/
theorem IsPadePair.den_ne_zero (h : IsPadePair f m n p q) : q ≠ 0 := h.2.2.1

/-- The residual of a Padé pair is divisible by `X ^ (m + n + 1)`. -/
theorem IsPadePair.X_pow_dvd (h : IsPadePair f m n p q) :
    PowerSeries.X ^ (m + n + 1) ∣ (p : PowerSeries R) - f * (q : PowerSeries R) := h.2.2.2

/-- `A/B` is the Baker approximant `[m/n]` of `f`: `deg A ≤ m`, `deg B ≤ n`, `B(0) = 1` and
`A − f B = O(X^{m+n+1})`. -/
def IsBakerPade (f : PowerSeries R) (m n : ℕ) (A B : R[X]) : Prop :=
  A.natDegree ≤ m ∧ B.natDegree ≤ n ∧ B.eval 0 = 1 ∧
    PowerSeries.X ^ (m + n + 1) ∣ (A : PowerSeries R) - f * (B : PowerSeries R)

/-- The defining property of `IsBakerPade`. -/
theorem isBakerPade_iff :
    IsBakerPade f m n A B ↔ A.natDegree ≤ m ∧ B.natDegree ≤ n ∧ B.eval 0 = 1 ∧
      PowerSeries.X ^ (m + n + 1) ∣ (A : PowerSeries R) - f * (B : PowerSeries R) := Iff.rfl

/-- The numerator of a Baker approximant has degree at most `m`. -/
theorem IsBakerPade.natDegree_num_le (h : IsBakerPade f m n A B) : A.natDegree ≤ m := h.1

/-- The denominator of a Baker approximant has degree at most `n`. -/
theorem IsBakerPade.natDegree_den_le (h : IsBakerPade f m n A B) : B.natDegree ≤ n := h.2.1

/-- The denominator of a Baker approximant evaluates to `1` at `0`. -/
theorem IsBakerPade.eval_zero (h : IsBakerPade f m n A B) : B.eval 0 = 1 := h.2.2.1

/-- The residual of a Baker approximant is divisible by `X ^ (m + n + 1)`. -/
theorem IsBakerPade.X_pow_dvd (h : IsBakerPade f m n A B) :
    PowerSeries.X ^ (m + n + 1) ∣ (A : PowerSeries R) - f * (B : PowerSeries R) := h.2.2.2

/-- The order condition of a Padé pair, coefficientwise: `p` and `f q` have the same
coefficients up to index `m + n`. -/
theorem isPadePair_iff_coeff :
    IsPadePair f m n p q ↔ p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
      ∀ k ≤ m + n, p.coeff k = PowerSeries.coeff k (f * (q : PowerSeries R)) := by
  simp only [isPadePair_iff, PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero, Polynomial.coeff_coe,
    Nat.lt_succ_iff]

/-- A Padé pair is a denominator `q ≠ 0` of degree at most `n` for which the coefficients of
`f q` of index `m + 1, …, m + n` vanish, together with the truncation of `f q` at degree `m` as
numerator. -/
theorem isPadePair_iff_eq_trunc :
    IsPadePair f m n p q ↔ q.natDegree ≤ n ∧ q ≠ 0 ∧
      p = PowerSeries.trunc (m + 1) (f * (q : PowerSeries R)) ∧
      ∀ k, m < k → k ≤ m + n → PowerSeries.coeff k (f * (q : PowerSeries R)) = 0 := by
  rw [isPadePair_iff_coeff]
  constructor
  · rintro ⟨hp, hq, hq0, h⟩
    refine ⟨hq, hq0, ?_, fun k hk hkn => ?_⟩
    · ext k
      rw [PowerSeries.coeff_trunc]
      split_ifs with hk
      · exact h k (by omega)
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [← h k hkn, coeff_eq_zero_of_natDegree_lt (by omega)]
  · rintro ⟨hq, hq0, rfl, h⟩
    refine ⟨Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _), hq, hq0, fun k hk => ?_⟩
    rw [PowerSeries.coeff_trunc]
    split_ifs with hkm
    · rfl
    · exact (h k (by omega) hk).symm

/-- Let `(p, q)` be a Padé pair of type `(m, n)` for `f`, and let `Q` be a polynomial of degree at
most `n`. Then `Q p` is the truncation of the power series `Q f q` below degree `m + n + 1`. -/
theorem IsPadePair.mul_num_eq_trunc (h : IsPadePair f m n p q) (hQ : Q.natDegree ≤ n) :
    Q * p = trunc (m + n + 1) ((Q : PowerSeries R) * f * (q : PowerSeries R)) := by
  have hd := h.X_pow_dvd.mul_left (Q : PowerSeries R)
  rw [mul_sub, ← mul_assoc, ← Polynomial.coe_mul] at hd
  obtain ⟨r, hr⟩ := hd
  have hdeg : (Q * p).natDegree < m + n + 1 := by
    refine natDegree_mul_le.trans_lt ?_
    have := h.natDegree_num_le
    omega
  have ht := congrArg (trunc (m + n + 1)) hr
  rwa [trunc_sub, trunc_coe_eq_self hdeg, trunc_X_pow_self_mul, sub_eq_zero] at ht

/-- **Uniqueness of the Padé approximant**: two Padé pairs `(p, q)` and `(P, Q)` of the same
type for the same series satisfy `p Q = P q`. -/
theorem IsPadePair.mul_eq_mul (h : IsPadePair f m n p q) (h' : IsPadePair f m n P Q) :
    p * Q = P * q := by
  have hdvd : PowerSeries.X ^ (m + n + 1) ∣ ((p * Q - P * q : R[X]) : PowerSeries R) := by
    -- Express the cross difference using the two divisible Padé residuals.
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      show (p : PowerSeries R) * Q - P * q = (p - f * q) * Q - (P - f * Q) * q by ring]
    exact dvd_sub (h.X_pow_dvd.mul_right _) (h'.X_pow_dvd.mul_right _)
  have hdeg : (p * Q - P * q).natDegree ≤ m + n :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (add_le_add h.natDegree_num_le h'.natDegree_den_le))
      (natDegree_mul_le.trans ((add_le_add h'.natDegree_num_le h.natDegree_den_le))))
  rw [← sub_eq_zero]
  ext k
  rcases lt_or_ge k (m + n + 1) with hk | hk
  · have hc := PowerSeries.X_pow_dvd_iff.1 hdvd k hk
    rwa [Polynomial.coeff_coe] at hc
  · simpa using coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)

/-- A Baker approximant is a Padé pair. -/
theorem IsBakerPade.isPadePair [Nontrivial R] (h : IsBakerPade f m n A B) :
    IsPadePair f m n A B :=
  ⟨h.natDegree_num_le, h.natDegree_den_le,
    fun hB => by simpa [hB] using h.eval_zero, h.X_pow_dvd⟩

/-- A ring homomorphism maps a Baker approximant `A/B` of `f` to one of the image of `f`. -/
theorem IsBakerPade.map {S : Type*} [CommRing S] (φ : R →+* S) (h : IsBakerPade f m n A B) :
    IsBakerPade (PowerSeries.map φ f) m n (A.map φ) (B.map φ) := by
  refine ⟨natDegree_map_le.trans h.natDegree_num_le, natDegree_map_le.trans h.natDegree_den_le,
    by rw [← map_zero φ, eval_map_apply, h.eval_zero, map_one], ?_⟩
  simpa [Polynomial.polynomial_map_coe] using map_dvd (PowerSeries.map φ) h.X_pow_dvd

/-- The Taylor section of degree `m` with the denominator `1` is a Padé pair of type `(m, 0)`. -/
theorem isPadePair_trunc_one [Nontrivial R] (f : PowerSeries R) (m : ℕ) :
    IsPadePair f m 0 (PowerSeries.trunc (m + 1) f) 1 :=
  isPadePair_iff_eq_trunc.2 ⟨by simp, one_ne_zero, by simp, fun k hk hk' => by omega⟩

end CommRing

section Field

variable {K : Type*} [Field K] {f : PowerSeries K} {m n : ℕ} {p q A B : K[X]}

/-- The `n` homogeneous equations on the `n + 1` coefficients of a Padé denominator have a
nonzero solution. -/
private theorem exists_pade_denominator (f : PowerSeries K) (m n : ℕ) :
    ∃ q : K[X], q.natDegree ≤ n ∧ q ≠ 0 ∧ ∀ k, m < k → k ≤ m + n →
      PowerSeries.coeff k (f * (q : PowerSeries K)) = 0 := by
  let φ : degreeLT K (n + 1) →ₗ[K] Fin n → K :=
    LinearMap.pi fun i =>
      { toFun q := PowerSeries.coeff (m + 1 + i.val) (f * (q.val : PowerSeries K))
        map_add' q r := by simp [mul_add]
        map_smul' a q := by simp }
  have : FiniteDimensional K (degreeLT K (n + 1)) :=
    (Polynomial.degreeLTEquiv K (n + 1)).symm.finiteDimensional
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [(Polynomial.degreeLTEquiv K (n + 1)).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    omega)
  obtain ⟨⟨q, hq⟩, hφ, hne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hq' : q ≠ 0 := fun h => hne (Subtype.ext h)
  refine ⟨q, ?_, hq', fun k hk hkn => ?_⟩
  · rwa [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hq',
      Nat.lt_succ_iff] at hq
  · obtain ⟨j, hj, rfl⟩ : ∃ j < n, k = m + 1 + j :=
      ⟨k - (m + 1), by omega, by omega⟩
    simpa [φ] using congrFun (LinearMap.mem_ker.mp hφ) ⟨j, hj⟩

/-- **Existence of Padé pairs**: every power series over a field has a Padé pair of every
type. -/
theorem exists_isPadePair (f : PowerSeries K) (m n : ℕ) : ∃ p q : K[X], IsPadePair f m n p q := by
  obtain ⟨q, hq, hq0, h⟩ := exists_pade_denominator f m n
  exact ⟨_, q, isPadePair_iff_eq_trunc.2 ⟨hq, hq0, rfl, h⟩⟩

/-- **Existence and uniqueness of the Padé approximant**: Padé pairs exist, and any two define
the same rational function. -/
theorem exists_padePair_and_eq_cross (f : PowerSeries K) (m n : ℕ) :
    ∃ p q : K[X], IsPadePair f m n p q ∧
      ∀ P Q : K[X], IsPadePair f m n P Q → p * Q = P * q := by
  obtain ⟨p, q, h⟩ := exists_isPadePair f m n
  exact ⟨p, q, h, fun P Q h' => h.mul_eq_mul h'⟩

open Classical in
/-- The Padé approximant `r_{mn}` of `f` (in the convention of Frobenius and Trefethen): the
quotient `p/q` of any Padé pair of type `(m, n)`, see `IsPadePair.pade_eq`. A Padé pair exists by
`exists_isPadePair`; the value `0` of the definition in the other case never occurs. -/
def pade (f : PowerSeries K) (m n : ℕ) : RatFunc K :=
  if h : ∃ pq : K[X] × K[X], IsPadePair f m n pq.1 pq.2 then
    algebraMap K[X] (RatFunc K) h.choose.1 / algebraMap K[X] (RatFunc K) h.choose.2
  else 0

/-- The Padé approximant is the quotient of every Padé pair. -/
theorem IsPadePair.pade_eq (h : IsPadePair f m n p q) :
    pade f m n = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
  unfold pade
  split_ifs with hex
  · have hc := hex.choose_spec
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hc.den_ne_zero)
      (RatFunc.algebraMap_ne_zero h.den_ne_zero), ← map_mul, ← map_mul, hc.mul_eq_mul h]
  · exact absurd ⟨(p, q), h⟩ hex

/-- The Padé approximant of type `(m, 0)` is the Taylor section of degree `m`. -/
@[simp]
theorem pade_zero_right (f : PowerSeries K) (m : ℕ) :
    pade f m 0 = algebraMap K[X] (RatFunc K) (PowerSeries.trunc (m + 1) f) := by
  rw [(isPadePair_trunc_one f m).pade_eq, map_one, div_one]

/-- A Baker approximant `A/B` is the Padé approximant. -/
theorem IsBakerPade.pade_eq (h : IsBakerPade f m n A B) :
    pade f m n = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B :=
  h.isPadePair.pade_eq

end Field

end PowerSeries
