/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.RootsOfUnity.NthRoots

/-!
# Resultants of binomials and discriminants of trinomials

Over every commutative ring, with `d = gcd(r, s)`, the resultant of two binomials at the formal
degrees `r` and `s` is
`Res_{r,s}(Xʳ - a, Xˢ - b) = (-1)^((r+1)s) (a^(s/d) - b^(r/d))^d`,
including `r = 0` or `s = 0`, where Mathlib's `x / 0 = 0` makes the formula read correctly.

For `0 < k < n`, `d = gcd(n, k)`, `n = n₁ d` and `k = k₁ d`, Swan's formula
`Disc(Xⁿ + a Xᵏ + b) = (-1)^(n(n-1)/2) b^(k-1)
  [n^n₁ b^(n₁-k₁) + (-1)^(n₁+1) (n-k)^(n₁-k₁) k^k₁ a^n₁]^d`
holds for `a, b` in every commutative ring. Its special case `k = 1` is
`Disc(Xⁿ + a X + b) = (-1)^(n(n-1)/2) [nⁿ b^(n-1) + (-1)^(n+1) (n-1)^(n-1) aⁿ]` for `n ≥ 2`.
The resultant and the discriminant are Mathlib's `Polynomial.resultant` and `Polynomial.discr`.

## Main results

* `Polynomial.resultant_X_pow_sub_C_X_pow_sub_C`: the resultant of two binomials.
* `Polynomial.discr_X_pow_add_C_mul_X_pow_add_C`: Swan's formula.
* `Polynomial.discr_X_pow_add_C_mul_X_add_C`: the case `k = 1` of Swan's formula.
* `Polynomial.monic_X_pow_add_C_mul_X_pow_add_C`,
  `Polynomial.natDegree_X_pow_add_C_mul_X_pow_add_C`: for `k < n`, the trinomial
  `Xⁿ + a Xᵏ + b` is monic of degree `n`.

## Implementation notes

Both identities are first proved over an algebraically closed field `K` of characteristic zero,
where products over the roots of the binomial `Xᵏ - γ` are evaluated through a primitive `k`-th
root of unity (`IsPrimitiveRoot.prod_nthRoots_pow_add`). For the binomials, the resultant is the
product of `βˢ - b` over the `r`-th roots `β` of `a` (`Polynomial.resultant_eq_prod_eval`). For
Swan's formula, `Polynomial.Monic.prod_roots_eval_derivative` writes the discriminant of the monic
trinomial `f` as `(-1)^(n(n-1)/2) ∏ f'(α)` over its roots; at a root, `α f'(α) =
-((n-k) a αᵏ + n b)` and `∏ α = (-1)ⁿ b`, so `b ∏ f'(α)` is a product of `Xᵏ - γ`,
`γ = -n b / ((n-k) a)`, over the roots of `f`, which the resultant turns into a product of `f`
over the `k`-th roots of `γ`. The identities in the universal ring `ℤ[a, b]` follow by embedding
it into the algebraic closure of its fraction field, and the general case by specialization along
`Polynomial.resultant_map_map` and `Polynomial.Monic.discr_map`.

The proof of Swan's formula is adapted from B. Braams, `lean-POLY`, file
`POLY/Resultant/Trinomial.lean` (`POLY.Polynomial.discr_X_pow_add_C_mul_X_pow_add_C` and its
auxiliary lemmas), <https://github.com/bjbraams/lean-POLY>.

## References

* R. G. Swan, *Factorization of polynomials over finite fields*, Pacific J. Math. 12 (1962),
  1099–1106, Lemma 3 and Theorem 2.
* V. V. Prasolov, *Polynomials*, Springer, 2004, Examples 1.3.10 and 1.3.11, p. 26.
-/

public section

open Finset Polynomial

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- For `k < n`, the trinomial `Xⁿ + a Xᵏ + b` is monic. -/
theorem monic_X_pow_add_C_mul_X_pow_add_C {n k : ℕ} (hkn : k < n) (a b : R) :
    (X ^ n + C a * X ^ k + C b).Monic := by
  nontriviality R
  rw [add_assoc]
  refine monic_X_pow_add (lt_of_le_of_lt (b := (k : WithBot ℕ)) (by compute_degree!) ?_)
  exact_mod_cast hkn

/-- For `k < n`, the trinomial `Xⁿ + a Xᵏ + b` over a nontrivial semiring has degree `n`. -/
theorem natDegree_X_pow_add_C_mul_X_pow_add_C [Nontrivial R] {n k : ℕ} (hkn : k < n)
    (a b : R) : (X ^ n + C a * X ^ k + C b).natDegree = n := by
  have hlt : (C a * X ^ k + C b).degree < (X ^ n : R[X]).degree :=
    lt_of_le_of_lt (b := (k : WithBot ℕ)) (by compute_degree!)
      (by rw [degree_X_pow]; exact_mod_cast hkn)
  rw [add_assoc, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

end Semiring

/-! ### The universal ring `ℤ[a, b]` -/

/-- The algebraic closure of the fraction field of `ℤ[a, b]`. -/
private abbrev UnivField := AlgebraicClosure (FractionRing (MvPolynomial (Fin 2) ℤ))

/-- The embedding of `ℤ[a, b]` into the algebraic closure of its fraction field. -/
private noncomputable def univEmbedding : MvPolynomial (Fin 2) ℤ →+* UnivField :=
  (algebraMap (FractionRing (MvPolynomial (Fin 2) ℤ)) _).comp
    (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ)))

private theorem univEmbedding_injective : Function.Injective univEmbedding :=
  (algebraMap (FractionRing (MvPolynomial (Fin 2) ℤ)) _).injective.comp
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _)

private theorem univEmbedding_X_ne_zero (i : Fin 2) : univEmbedding (MvPolynomial.X i) ≠ 0 :=
  (map_ne_zero_iff _ univEmbedding_injective).2 (MvPolynomial.X_ne_zero i)

/-- The specialization of `ℤ[a, b]` at `(a, b)`. -/
private noncomputable def univEval {R : Type*} [CommRing R] (a b : R) :
    MvPolynomial (Fin 2) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]

private theorem univEval_X_zero {R : Type*} [CommRing R] (a b : R) :
    univEval a b (MvPolynomial.X 0) = a :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem univEval_X_one {R : Type*} [CommRing R] (a b : R) :
    univEval a b (MvPolynomial.X 1) = b :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-! ### Resultants of binomials -/

/-- The sign exponents `r + gcd(r, s)` and `(r + 1) s` have the same parity. -/
private theorem even_add_gcd_add_mul (r s : ℕ) : Even (r + r.gcd s + (r + 1) * s) := by
  have h : Even (r.gcd s) ↔ Even r ∧ Even s := by
    simp only [even_iff_two_dvd, Nat.dvd_gcd_iff]
  rw [Nat.even_add, Nat.even_add, h, Nat.even_mul, Nat.even_add_one]
  tauto

/-- The sign of the binomial resultant: `((-1)^(r/d) (-1))^d = (-1)^((r+1)s)` for
`d = gcd(r, s)`. -/
private theorem neg_one_pow_div_gcd_mul_neg_one_pow_gcd {R : Type*} [CommRing R] (r s : ℕ) :
    ((-1 : R) ^ (r / r.gcd s) * (-1)) ^ r.gcd s = (-1) ^ ((r + 1) * s) := by
  have hpar := (even_add_gcd_add_mul r s).neg_one_pow (α := R)
  rw [pow_add] at hpar
  have hsq : ((-1 : R) ^ ((r + 1) * s)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [mul_pow, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left r s), ← pow_add]
  linear_combination (-1 : R) ^ ((r + 1) * s) * hpar - (-1 : R) ^ (r + r.gcd s) * hsq

/-- **The resultant of two binomials.** Over every commutative ring, with `d = gcd(r, s)`,
`Res_{r,s}(Xʳ - a, Xˢ - b) = (-1)^((r+1)s) (a^(s/d) - b^(r/d))^d`. This includes `r = 0` or
`s = 0`: for `r = 0` both sides are `(1 - a)ˢ` (with `d = s`), and for `r = s = 0` both sides are
`1`. -/
theorem resultant_X_pow_sub_C_X_pow_sub_C {R : Type*} [CommRing R] (a b : R) (r s : ℕ) :
    resultant (X ^ r - C a) (X ^ s - C b) r s =
      (-1) ^ ((r + 1) * s) * (a ^ (s / r.gcd s) - b ^ (r / r.gcd s)) ^ r.gcd s := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · rw [resultant_zero_left_deg, Nat.gcd_zero_left, Nat.div_self hs, Nat.zero_div, pow_one,
        pow_zero, zero_add, one_mul, ← mul_pow, neg_one_mul, neg_sub]
      simp
  have hA : resultant (X ^ r - C (MvPolynomial.X 0))
      (X ^ s - C (MvPolynomial.X 1) : (MvPolynomial (Fin 2) ℤ)[X]) r s =
      (-1) ^ ((r + 1) * s) * (MvPolynomial.X 0 ^ (s / r.gcd s) -
        MvPolynomial.X 1 ^ (r / r.gcd s)) ^ r.gcd s := by
    apply univEmbedding_injective
    rw [← resultant_map_map, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_pow, map_X, map_C, map_C]
    simp only [map_mul, map_pow, map_sub, map_neg, map_one]
    -- In `K = AlgebraicClosure (FractionRing ℤ[a, b])`, the resultant is the product of
    -- `βˢ - b` over the `r`-th roots `β` of `a`.
    generalize univEmbedding (MvPolynomial.X 0) = a
    generalize univEmbedding (MvPolynomial.X 1) = b
    have : NeZero (r : UnivField) := ⟨Nat.cast_ne_zero.2 hr.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot UnivField r
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a hr
    have h := resultant_eq_prod_eval (X ^ r - C a) (X ^ s - C b) s (natDegree_X_pow_sub_C b).le
      (IsAlgClosed.splits _)
    rw [natDegree_X_pow_sub_C, (monic_X_pow_sub_C a hr.ne').leadingCoeff, one_pow, one_mul,
      ← nthRoots] at h
    have hev : (nthRoots r a).map (X ^ s - C b).eval = (nthRoots r a).map fun β ↦ β ^ s + -b :=
      Multiset.map_congr rfl fun β _ ↦ by simp [sub_eq_add_neg]
    rw [h, hev, hζ.prod_nthRoots_pow_add hα hr, neg_neg,
      ← neg_one_pow_div_gcd_mul_neg_one_pow_gcd, ← mul_pow]
    congr 1
    ring
  have h0 : (X ^ r - C a : R[X]) =
      (X ^ r - C (MvPolynomial.X 0) : (MvPolynomial (Fin 2) ℤ)[X]).map (univEval a b) := by
    simp [univEval_X_zero]
  have h1 : (X ^ s - C b : R[X]) =
      (X ^ s - C (MvPolynomial.X 1) : (MvPolynomial (Fin 2) ℤ)[X]).map (univEval a b) := by
    simp [univEval_X_one]
  rw [h0, h1, resultant_map_map, hA]
  simp only [map_mul, map_pow, map_sub, map_neg, map_one, univEval_X_zero, univEval_X_one]

/-! ### Swan's formula -/

/-- For `k < n` and a root `α` of `f = Xⁿ + a Xᵏ + b` over a commutative ring,
`α f'(α) = -((n - k) a αᵏ + n b)`. -/
private theorem mul_eval_derivative_of_eval_eq_zero {R : Type*} [CommRing R] {n k : ℕ}
    (hkn : k < n) {a b α : R} (hα : eval α (X ^ n + C a * X ^ k + C b) = 0) :
    α * eval α (derivative (X ^ n + C a * X ^ k + C b)) =
      -(((n - k : ℕ) : R) * a * α ^ k + n * b) := by
  have hr : α ^ n + a * α ^ k + b = 0 := by simpa using hα
  have en : α * α ^ (n - 1) = α ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  -- `α (k αᵏ⁻¹) = k αᵏ`, also for `k = 0`.
  have ek : α * ((k : R) * α ^ (k - 1)) = k * α ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk]
  have hnk : ((n - k : ℕ) : R) = n - k := Nat.cast_sub hkn.le
  simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
    add_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination (n : R) * hr + (n : R) * en + a * ek + a * α ^ k * hnk

/-- Over an algebraically closed field, for `0 < k < n` and `a ≠ 0`, with `c = (n - k) a`,
`b` times the product of `f'` over the roots of `f = Xⁿ + a Xᵏ + b` is `cⁿ` times the product of
`Xᵏ - γ`, `γ = -n b / c`, over the same roots. -/
private theorem mul_prod_roots_eval_derivative {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {n k : ℕ} (hk : 0 < k) (hkn : k < n) {a : K} (ha : a ≠ 0) (b : K) :
    b * ((X ^ n + C a * X ^ k + C b).roots.map
        fun α ↦ eval α (derivative (X ^ n + C a * X ^ k + C b))).prod =
      (((n - k : ℕ) : K) * a) ^ n * ((X ^ n + C a * X ^ k + C b).roots.map
        fun α ↦ eval α (X ^ k - C (-(n * b) / (((n - k : ℕ) : K) * a)))).prod := by
  obtain ⟨f, hf_def⟩ : ∃ f : K[X], f = X ^ n + C a * X ^ k + C b := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : K, c = ((n - k : ℕ) : K) * a := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ : ∃ γ : K, γ = -(n * b) / c := ⟨_, rfl⟩
  rw [← hf_def, ← hc_def, ← hγ_def]
  have hmon : f.Monic := hf_def ▸ monic_X_pow_add_C_mul_X_pow_add_C hkn a b
  have hdeg : f.natDegree = n := hf_def ▸ natDegree_X_pow_add_C_mul_X_pow_add_C hkn a b
  have hs := IsAlgClosed.splits f
  have hcard : Multiset.card f.roots = n := by rw [← hs.natDegree_eq_card_roots, hdeg]
  have hc : c ≠ 0 := hc_def ▸ mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ha
  have hcγ : c * γ = -(n * b) := by rw [hγ_def]; field_simp
  have h2 : f.roots.prod = (-1) ^ n * b := by
    have := hs.coeff_zero_eq_prod_roots_of_monic hmon
    have hcoeff : f.coeff 0 = b := by
      simp only [hf_def, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C_zero,
        ite_eq_right (by omega : ¬0 = n), ite_eq_right (by omega : ¬0 = k), mul_zero, zero_add]
    rw [hdeg, hcoeff] at this
    rw [this, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have h3 (α : K) (hα : α ∈ f.roots) :
      α * eval α (derivative f) = -(c * eval α (X ^ k - C γ)) := by
    have hr := ((mem_roots hmon.ne_zero).1 hα).eq_zero
    rw [hf_def] at hr ⊢
    rw [mul_eval_derivative_of_eval_eq_zero hkn hr]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    linear_combination α ^ k * hc_def - hcγ
  have h4 : f.roots.prod * (f.roots.map fun α ↦ eval α (derivative f)).prod =
      (-1) ^ n * c ^ n * (f.roots.map fun α ↦ eval α (X ^ k - C γ)).prod := by
    calc _ = (f.roots.map fun α ↦ α * eval α (derivative f)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_id']
      _ = (f.roots.map fun α ↦ -(c * eval α (X ^ k - C γ))).prod :=
          congrArg _ (Multiset.map_congr rfl h3)
      _ = _ := by
          simp_rw [← neg_mul]
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, neg_pow]
  rw [h2] at h4
  refine mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.2 (one_ne_zero (α := K)))) ?_
  linear_combination h4

/-- The sign exponent of Swan's computation is even: for coprime `n₁, k₁`,
`(k₁ d n₁ + k₁ + n₁ + 1) d` is even. -/
private theorem even_swan_sign {n₁ k₁ : ℕ} (d : ℕ) (hcop : n₁.Coprime k₁) :
    Even ((k₁ * d * n₁ + k₁ + n₁ + 1) * d) := by
  rcases Nat.even_or_odd d with hd | hd
  · exact hd.mul_left _
  refine Even.mul_right ?_ _
  have h : ¬(Even n₁ ∧ Even k₁) := fun ⟨h₁, h₂⟩ ↦ Nat.not_coprime_of_dvd_of_dvd (by norm_num)
    (even_iff_two_dvd.1 h₁) (even_iff_two_dvd.1 h₂) hcop
  rw [← Nat.not_even_iff_odd] at hd
  simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]
  tauto

/-- The closing field identity of Swan's computation, with `c = (n - k) a` and
`γ = -n b / c`. -/
private theorem swan_identity {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k < n)
    {a b : K} (ha : a ≠ 0) :
    (((n - k : ℕ) : K) * a) ^ n * ((-1) ^ (k * n) * ((-1) ^ (k / n.gcd k) *
      ((-(a * (-(n * b) / (((n - k : ℕ) : K) * a)) + b)) ^ (k / n.gcd k) -
        (-(n * b) / (((n - k : ℕ) : K) * a)) ^ (n / n.gcd k))) ^ n.gcd k) =
      b ^ k * ((n : K) ^ (n / n.gcd k) * b ^ (n / n.gcd k - k / n.gcd k) +
        (-1) ^ (n / n.gcd k + 1) * ((n - k : ℕ) : K) ^ (n / n.gcd k - k / n.gcd k) *
        (k : K) ^ (k / n.gcd k) * a ^ (n / n.gcd k)) ^ n.gcd k := by
  -- Write `d = gcd(n, k)`, `n = d n₁` and `k = d k₁` with `n₁, k₁` coprime.
  have hcop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left k (by omega : 0 < n))
  have hn : n = n.gcd k * (n / n.gcd k) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)).symm
  have hk : k = n.gcd k * (k / n.gcd k) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm
  generalize n / n.gcd k = n₁ at hn hcop ⊢
  generalize k / n.gcd k = k₁ at hk hcop ⊢
  generalize n.gcd k = d at hn hk ⊢
  have hpar := even_swan_sign d hcop
  have hnk : ((n - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnk' : ((n - k : ℕ) : K) = n - k := Nat.cast_sub hkn.le
  obtain ⟨c, hc_def⟩ : ∃ c, c = ((n - k : ℕ) : K) * a := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ : ∃ γ, γ = -(n * b) / c := ⟨_, rfl⟩
  rw [← hc_def, ← hγ_def]
  obtain ⟨y, hy⟩ : ∃ y, y = -(a * γ + b) := ⟨_, rfl⟩
  rw [← hy]
  have hc : c ≠ 0 := hc_def ▸ mul_ne_zero hnk ha
  have hcγ : c * γ = -(n * b) := by rw [hγ_def]; field_simp
  have hcs : c * y = k * a * b := by
    rw [hy]; linear_combination (-a) * hcγ - a * b * hnk' - b * hc_def
  obtain ⟨j, hj⟩ : ∃ j, n₁ = k₁ + j :=
    ⟨n₁ - k₁, by have := Nat.lt_of_mul_lt_mul_left (hk ▸ hn ▸ hkn); omega⟩
  have hsub : n₁ - k₁ = j := by omega
  have hY : c ^ n₁ * (y ^ k₁ - γ ^ n₁) =
      ((n - k : ℕ) : K) ^ j * (k : K) ^ k₁ * a ^ n₁ * b ^ k₁ -
        (-1) ^ n₁ * (n : K) ^ n₁ * b ^ n₁ := by
    have h1 : c ^ n₁ * (y ^ k₁ - γ ^ n₁) = c ^ j * (c * y) ^ k₁ - (c * γ) ^ n₁ := by
      rw [hj, mul_pow, mul_pow, pow_add]; ring
    rw [h1, hcs, hcγ, hc_def, hj]
    ring
  have hsq : ((-1 : K) ^ n₁) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have e1 : c ^ n = (c ^ n₁) ^ d := by rw [hn, mul_comm, pow_mul]
  have e2 : (-1 : K) ^ (k * n) = ((-1) ^ (k₁ * d * n₁)) ^ d := by
    rw [← pow_mul, hk, hn]; ring_nf
  have e3 : b ^ k = (b ^ k₁) ^ d := by rw [hk, mul_comm, pow_mul]
  have key : c ^ n₁ * ((-1) ^ (k₁ * d * n₁) * ((-1) ^ k₁ * (y ^ k₁ - γ ^ n₁))) =
      (-1) ^ (k₁ * d * n₁ + k₁ + n₁ + 1) * (b ^ k₁ * ((n : K) ^ n₁ * b ^ (n₁ - k₁) +
        (-1) ^ (n₁ + 1) * ((n - k : ℕ) : K) ^ (n₁ - k₁) * (k : K) ^ k₁ * a ^ n₁)) := by
    rw [hsub]
    subst hj
    linear_combination (-1 : K) ^ (k₁ * d * (k₁ + j)) * (-1) ^ k₁ * hY -
      (-1 : K) ^ (k₁ * d * (k₁ + j)) * (-1) ^ k₁ * ((n - k : ℕ) : K) ^ j * (k : K) ^ k₁ *
        a ^ (k₁ + j) * b ^ k₁ * hsq
  rw [e1, e2, e3, ← mul_pow, ← mul_pow, ← mul_pow, key, mul_pow, ← pow_mul, hpar.neg_one_pow,
    one_mul]

/-- Swan's formula for the images `a, b` of the two variables of `ℤ[a, b]` in the algebraic
closure of its fraction field. -/
private theorem discr_X_pow_add_C_mul_X_pow_add_C_univ {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    discr (X ^ n + C (univEmbedding (MvPolynomial.X 0)) * X ^ k +
        C (univEmbedding (MvPolynomial.X 1))) =
      (-1) ^ (n * (n - 1) / 2) * univEmbedding (MvPolynomial.X 1) ^ (k - 1) *
        ((n : UnivField) ^ (n / n.gcd k) *
            univEmbedding (MvPolynomial.X 1) ^ (n / n.gcd k - k / n.gcd k) +
          (-1) ^ (n / n.gcd k + 1) * ((n - k : ℕ) : UnivField) ^ (n / n.gcd k - k / n.gcd k) *
            (k : UnivField) ^ (k / n.gcd k) * univEmbedding (MvPolynomial.X 0) ^ (n / n.gcd k)) ^
          n.gcd k := by
  have ha := univEmbedding_X_ne_zero 0
  have hb := univEmbedding_X_ne_zero 1
  generalize univEmbedding (MvPolynomial.X 0) = a at ha ⊢
  generalize univEmbedding (MvPolynomial.X 1) = b at hb ⊢
  have hT := mul_prod_roots_eval_derivative hk hkn ha b
  obtain ⟨f, hf_def⟩ : ∃ f : UnivField[X], f = X ^ n + C a * X ^ k + C b := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ :
      ∃ γ : UnivField, γ = -((n : UnivField) * b) / (((n - k : ℕ) : UnivField) * a) := ⟨_, rfl⟩
  rw [← hf_def, ← hγ_def] at hT
  rw [← hf_def]
  have hmon : f.Monic := hf_def ▸ monic_X_pow_add_C_mul_X_pow_add_C hkn a b
  have hdeg : f.natDegree = n := hf_def ▸ natDegree_X_pow_add_C_mul_X_pow_add_C hkn a b
  have hs := IsAlgClosed.splits f
  have h1 := hmon.prod_roots_eval_derivative hs
  rw [hdeg] at h1
  -- Exchange the roles of `f` and `Xᵏ - γ` through the resultant.
  have h5 : (f.roots.map fun α ↦ eval α (X ^ k - C γ)).prod =
      (-1) ^ (n * k) * ((nthRoots k γ).map f.eval).prod := by
    have hr₁ := resultant_eq_prod_eval f (X ^ k - C γ) k (natDegree_X_pow_sub_C γ).le hs
    have hr₂ := resultant_eq_prod_eval (X ^ k - C γ) f n hdeg.le (IsAlgClosed.splits _)
    rw [hmon.leadingCoeff, one_pow, one_mul, hdeg] at hr₁
    rw [(monic_X_pow_sub_C γ hk.ne').leadingCoeff, one_pow, one_mul, natDegree_X_pow_sub_C,
      ← nthRoots] at hr₂
    rw [← hr₁, ← hr₂, resultant_comm]
  have h6 : ((nthRoots k γ).map f.eval).prod =
      ((nthRoots k γ).map fun β ↦ β ^ n + (a * γ + b)).prod := by
    refine congrArg _ (Multiset.map_congr rfl fun β hβ ↦ ?_)
    rw [mem_nthRoots hk] at hβ
    simp [hf_def, hβ, add_assoc]
  have : NeZero (k : UnivField) := ⟨Nat.cast_ne_zero.2 hk.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot UnivField k
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq γ hk
  rw [h6, hζ.prod_nthRoots_pow_add hα hk, Nat.gcd_comm k n] at h5
  have halg := swan_identity hkn (b := b) ha
  rw [← hγ_def] at halg
  have hP : b * (f.roots.map fun α ↦ eval α (derivative f)).prod =
      b * (b ^ (k - 1) * ((n : UnivField) ^ (n / n.gcd k) * b ^ (n / n.gcd k - k / n.gcd k) +
        (-1) ^ (n / n.gcd k + 1) * ((n - k : ℕ) : UnivField) ^ (n / n.gcd k - k / n.gcd k) *
          (k : UnivField) ^ (k / n.gcd k) * a ^ (n / n.gcd k)) ^ n.gcd k) := by
    rw [hT, h5, mul_comm n k, halg, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  have hS : ((-1 : UnivField) ^ (n * (n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : UnivField) ^ (n * (n - 1) / 2) * mul_left_cancel₀ hb hP -
    (-1 : UnivField) ^ (n * (n - 1) / 2) * h1 - f.discr * hS

/-- **Swan's formula for the discriminant of a trinomial.** For `0 < k < n`, with
`d = gcd(n, k)`, `n₁ = n / d` and `k₁ = k / d`, and for `a, b` in any commutative ring,
`Disc(Xⁿ + a Xᵏ + b) = (-1)^(n(n-1)/2) b^(k-1)
  [n^n₁ b^(n₁-k₁) + (-1)^(n₁+1) (n-k)^(n₁-k₁) k^k₁ a^n₁]^d`
(Swan, Theorem 2; Prasolov, Example 1.3.11). -/
theorem discr_X_pow_add_C_mul_X_pow_add_C {R : Type*} [CommRing R] {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) (a b : R) :
    discr (X ^ n + C a * X ^ k + C b) =
      (-1) ^ (n * (n - 1) / 2) * b ^ (k - 1) *
        ((n : R) ^ (n / n.gcd k) * b ^ (n / n.gcd k - k / n.gcd k) +
          (-1) ^ (n / n.gcd k + 1) * ((n - k : ℕ) : R) ^ (n / n.gcd k - k / n.gcd k) *
            (k : R) ^ (k / n.gcd k) * a ^ (n / n.gcd k)) ^ n.gcd k := by
  have hA : discr (X ^ n + C (MvPolynomial.X 0) * X ^ k + C (MvPolynomial.X 1) :
        (MvPolynomial (Fin 2) ℤ)[X]) =
      (-1) ^ (n * (n - 1) / 2) * MvPolynomial.X 1 ^ (k - 1) *
        ((n : MvPolynomial (Fin 2) ℤ) ^ (n / n.gcd k) *
            MvPolynomial.X 1 ^ (n / n.gcd k - k / n.gcd k) +
          (-1) ^ (n / n.gcd k + 1) *
            ((n - k : ℕ) : MvPolynomial (Fin 2) ℤ) ^ (n / n.gcd k - k / n.gcd k) *
            (k : MvPolynomial (Fin 2) ℤ) ^ (k / n.gcd k) * MvPolynomial.X 0 ^ (n / n.gcd k)) ^
          n.gcd k := by
    apply univEmbedding_injective
    rw [← (monic_X_pow_add_C_mul_X_pow_add_C hkn _ _).discr_map univEmbedding,
      Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow, map_X, map_C, map_C, discr_X_pow_add_C_mul_X_pow_add_C_univ hk hkn]
    simp only [map_mul, map_pow, map_add, map_neg, map_one, map_natCast]
  have hφ : (X ^ n + C a * X ^ k + C b : R[X]) =
      (X ^ n + C (MvPolynomial.X 0) * X ^ k + C (MvPolynomial.X 1) :
        (MvPolynomial (Fin 2) ℤ)[X]).map (univEval a b) := by
    simp [univEval_X_zero, univEval_X_one]
  rw [hφ, (monic_X_pow_add_C_mul_X_pow_add_C hkn _ _).discr_map, hA]
  simp only [map_mul, map_pow, map_add, map_neg, map_one, map_natCast, univEval_X_zero,
    univEval_X_one]

/-- **The discriminant of `Xⁿ + aX + b`.** For `n ≥ 2` and `a, b` in any commutative ring,
`Disc(Xⁿ + a X + b) = (-1)^(n(n-1)/2) [nⁿ b^(n-1) + (-1)^(n+1) (n-1)^(n-1) aⁿ]`
(Prasolov, Example 1.3.10). -/
theorem discr_X_pow_add_C_mul_X_add_C {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (a b : R) :
    discr (X ^ n + C a * X + C b) =
      (-1) ^ (n * (n - 1) / 2) *
        ((n : R) ^ n * b ^ (n - 1) + (-1) ^ (n + 1) * ((n - 1 : ℕ) : R) ^ (n - 1) * a ^ n) := by
  simpa using discr_X_pow_add_C_mul_X_pow_add_C (n := n) (k := 1) one_pos (by omega) a b

end Polynomial
