/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.Order.Hom.Basic
import TauCeti.Order.Hom.PowersetCard

/-!
# Elementary symmetric polynomials

This file develops the elementary symmetric polynomials `e_n`.  It defines the integer-indexed
extension `TauCeti.esymmInt`, whose negative degrees vanish, and proves the generating functions
`∑ₙ eₙ tⁿ = ∏ᵢ (1 + xᵢ t)` and `∑ₙ (-1)ⁿ eₙ tⁿ = ∏ᵢ (1 - xᵢ t)`.  The integer indexing is the one
determinantal formulas such as the dual (transpose) Jacobi--Trudi identity use.

The file also gives explicit formulas for elementary symmetric polynomials in small finite
alphabets.  Such expansions support explicit computations of symmetric orbit products; in
particular the four-variable formula is used to express the quartic `D₄` resolvent's orbit
product in elementary symmetric polynomials.

## Main results

* `Multiset.esymm_cons`: adjoining an element `a` to a multiset gives
  `e_{n+1}(a, s) = e_{n+1}(s) + a eₙ(s)`.
* `Multiset.esymm_cons_zero`: adjoining a zero gives `e_{n+1}(0, s) = e_{n+1}(s)`, and
  `Multiset.esymm_cons_zero_eq_snoc` lists `e₁, …, e_{n+1}` of `0 ::ₘ s` for `card s ≤ n`.
* `Multiset.esymm_replicate_zero`: the positive-degree elementary symmetric functions of a
  multiset of zeros vanish, and `Multiset.esymm_replicate_one`: those of `n` ones are the
  binomial coefficients `(n choose j)`. More generally, `Multiset.esymm_eq_choose_count_one`:
  those of a multiset of zeros and ones are `(c choose j)`, with `c` the number of ones.
* `Multiset.esymm_one`: `e₁(s)` is the sum of `s`, and `Multiset.esymm_one_map_mul_product`:
  `e₁(s t) = e₁(s) e₁(t)` for the product alphabet `s t`.
* `MvPolynomial.esymm_eq_sum_strictMono`: over a linearly ordered alphabet, `e_n` is the sum of
  the monomials of the strictly increasing words of length `n`. The positions may be read in any
  order (`MvPolynomial.esymm_eq_sum_strictMono_comp`), and
  `MvPolynomial.esymm_mul_esymm_eq_sum_strictMono` expands `e_k * e_n` over the words of length
  `k + n` increasing along each of two parts of the positions.
* `MvPolynomial.esymm_card`: `e_n(X₁, …, X_n)` is the product of the variables, which is
  therefore symmetric (`MvPolynomial.isSymmetric_prod_X`), so renaming by a permutation maps
  its powers onto themselves (`MvPolynomial.map_renameEquiv_powers_prod_X`), and
  `MvPolynomial.esymm_eq_zero_of_card_lt`: `e_k(X₁, …, X_n)` vanishes for `k > n`.
* `MvPolynomial.constantCoeff_esymm`: `e_k(X₁, …, X_n)` has constant coefficient zero for
  `k > 0`.
* `MvPolynomial.map_rename_univ_val_map_X`, `MvPolynomial.map_aeval_snoc_zero_univ_val_map_X`:
  permuting the variables fixes the multiset of all variables, and setting the last of `d + 1`
  variables to zero turns it into that of the first `d` variables and a zero.
* `Multiset.esymm_map`: elementary symmetric functions commute with ring homomorphisms.
* `Multiset.esymm_map_mul`: multiplying a multiset by `a` multiplies `eₙ` by `aⁿ`, and
  `Multiset.esymm_replicate`: those of `n` copies of `a` are `(n choose j) aʲ`.
* `Multiset.map_esymm_map_prod_powersetCard`, `Multiset.esymm_map_prod_powersetCard_cons_zero`:
  `eₙ` of the products of the `m`-element submultisets of `s` commutes with ring homomorphisms
  and does not change when a zero is adjoined to `s`.
* `Multiset.esymm_nonneg`, `Multiset.esymm_eq_zero_of_le`: for a multiset of nonnegative elements
  of an ordered semiring, every `eₙ(s)` is nonnegative, and once one vanishes so do all those of
  higher degree.
* `Multiset.esymm_erase`: removing an element `a ∈ s` gives
  `eₙ(s ∖ a) = ∑_{k=0}^{n} (-1)ᵏ e_{n-k}(s) aᵏ`, and `Multiset.sum_map_mul_esymm_erase` sums it
  over `a ∈ s` against weights `w(a)`; `Multiset.sum_map_mul_esymm_erase_map_mul` scales that sum
  under `s ↦ c s`.
* `Multiset.esymm_card_eq_prod` and `Multiset.esymm_map_inv_mul_prod`: `e_{card s}(s) = ∏ s`
  and the reversal `e_j(s⁻¹) ∏ s = e_{card s - j}(s)` for `0 ∉ s`.
* `TauCeti.esymmInt`: the elementary symmetric polynomial `e_m` of an integer degree `m`, which
  is `0` for `m < 0`.
* `TauCeti.symmetricEsymm`: `e_k` as an element of `MvPolynomial.symmetricSubalgebra`.
* `TauCeti.coeff_prod_one_add_C_mul_X`: the coefficient of `tⁿ` in `∏ᵢ (1 + xᵢ t)`, as a sum
  over the `n`-element subsets of the variables.
* `TauCeti.mk_esymm_eq_prod_one_add_X`: the generating function of the `eₙ`.
* `TauCeti.mk_multiset_esymm_eq_prod_one_add_X`: the same for the `eₙ` of a family of elements,
  and `Multiset.mk_esymm_eq_prod_one_add_X` for those of a multiset.
* `Multiset.esymm_add`: `eₙ(s + t) = ∑_{i + j = n} eᵢ(s) eⱼ(t)`.
* `Multiset.esymm_map_mul_product`: `eₙ(s t)` is the coefficient of `uⁿ` in
  `∏_{y ∈ t} ∑ₖ eₖ(s) (y u)ᵏ`.
* `TauCeti.prod_one_add_mul_eq_sum_esymm`: its evaluation at a family `μ`,
  `∏ᵢ (1 + t μᵢ) = ∑ₖ eₖ(μ) tᵏ`, and `TauCeti.prod_add_mul_eq_sum_esymm`: the homogeneous form
  `∏ᵢ (a + b μᵢ) = ∑ₖ eₖ(μ) bᵏ aⁿ⁻ᵏ` in `n` variables.
* `TauCeti.aeval_esymm_prod_eq_sum_finsuppAntidiag`: `eₙ` of the products `fᵢ gⱼ` is
  `∑_l ∏ⱼ gⱼ^{lⱼ} e_{lⱼ}(f)`, over the exponent vectors `l` of total degree `n`.
* `TauCeti.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X`: its signed version
  `∑ₙ (-1)ⁿ eₙ tⁿ = ∏ᵢ (1 - xᵢ t)`.
* `TauCeti.eval_add_smul_one_esymm`: the shift expansion
  `e_k(μ + t·(1, …, 1)) = ∑_{j ≤ k} binom(n - j, k - j) e_j(μ) t^(k - j)` in `n` variables.
* `TauCeti.eval_one_esymm`, `TauCeti.eval_comp_perm_esymm`, `TauCeti.eval_esymm_card`: `e_k` at
  `(1, …, 1)` is `binom(n, k)`, `e_k` is invariant under permuting the entries, and
  `e_n(μ) = ∏ᵢ μᵢ`.
* `TauCeti.aeval_update_zero_esymm`: `σ_{k;i}(μ)`, the value of `e_k` with the `i`-th entry of
  `μ` set to zero, is `e_k` of the entries other than the `i`-th.
* `TauCeti.aeval_esymm_succ_eq_mul_add`: `σ_{k+1} = μ_i σ_{k;i} + σ_{k+1;i}`, for values in any
  algebra; at `μ = X` it is the decomposition of `e_{k+1}` along `X_i`.
* `TauCeti.eval_esymm_succ_eq_mul_add`: the same recurrence for values in the coefficient ring.
* `TauCeti.eval_add_smul_single_esymm_succ`: on the line `μ + t eᵢ`, `σ_{k+1}` is affine with
  slope `σ_{k;i}(μ)`.
* `TauCeti.sum_eval_update_zero_esymm`: `∑_i σ_{k;i}(μ) = (n - k) σ_k(μ)` in `n` variables.
* `TauCeti.esymm_option_succ`: separating a distinguished variable from an alphabet.
* `TauCeti.esymm_fin_two`, `TauCeti.esymm_fin_four`: the elementary symmetric polynomials in
  two and in four variables.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  (2.2) and (2.6').
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, §7.6.
-/

public section

open Finset

/-- Adjoining an element `a` to a multiset `s`: `e_{n+1}(a, s) = e_{n+1}(s) + a eₙ(s)`. -/
theorem Multiset.esymm_cons {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]

/-- Adjoining a zero to a multiset `s` does not change its positive-degree elementary symmetric
values: `e_{n+1}(0, s) = e_{n+1}(s)`. -/
@[simp]
theorem Multiset.esymm_cons_zero {R : Type*} [CommSemiring R] (s : Multiset R) (n : ℕ) :
    (0 ::ₘ s).esymm (n + 1) = s.esymm (n + 1) := by
  simp [Multiset.esymm_cons]

/-- The positive-degree elementary symmetric functions of `n` zeros vanish:
`e_{j+1}(0, …, 0) = 0`. -/
@[simp]
theorem Multiset.esymm_replicate_zero {R : Type*} [CommSemiring R] (n j : ℕ) :
    (Multiset.replicate n (0 : R)).esymm (j + 1) = 0 := by
  induction n with
  | zero => exact Multiset.esymm_of_card_lt (by simp)
  | succ n ih => rw [Multiset.replicate_succ, Multiset.esymm_cons_zero, ih]

/-- The elementary symmetric functions of a multiset of zeros and ones are binomial
coefficients: `eₙ(m) = (c choose n)`, where `c` is the number of ones in `m`. -/
theorem Multiset.esymm_eq_choose_count_one {R : Type*} [CommSemiring R] [DecidableEq R]
    {m : Multiset R} (h : ∀ a ∈ m, a = 0 ∨ a = 1) (n : ℕ) :
    m.esymm n = ((m.count 1).choose n : R) := by
  nontriviality R
  induction m using Multiset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n => rw [Multiset.esymm_of_card_lt (by simp)]; simp
  | cons a m ih =>
    have ih' := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    cases n with
    | zero => simp
    | succ n =>
      rcases h a (Multiset.mem_cons_self a m) with rfl | rfl
      · rw [Multiset.esymm_cons_zero, ih', Multiset.count_cons_of_ne one_ne_zero]
      · rw [Multiset.esymm_cons, ih', ih', one_mul, Multiset.count_cons_self,
          Nat.choose_succ_succ', Nat.cast_add, add_comm]

/-- The elementary symmetric functions of `n` ones are the binomial coefficients:
`eⱼ(1, …, 1) = (n choose j)`. -/
@[simp]
theorem Multiset.esymm_replicate_one {R : Type*} [CommSemiring R] (n j : ℕ) :
    (Multiset.replicate n (1 : R)).esymm j = n.choose j := by
  classical
  rw [Multiset.esymm_eq_choose_count_one (fun _ ha ↦ .inr (Multiset.eq_of_mem_replicate ha)),
    Multiset.count_replicate_self]

/-- Adjoining a zero to a multiset `s` of at most `n` elements appends `0` to its elementary
symmetric values: `e_{j+1}(0, s)` for `j < n + 1` is `e₁(s), …, eₙ(s), 0`. -/
theorem Multiset.esymm_cons_zero_eq_snoc {R : Type*} [CommSemiring R] {n : ℕ} (s : Multiset R)
    (hs : s.card ≤ n) :
    (fun j : Fin (n + 1) => (0 ::ₘ s).esymm (j + 1)) =
      Fin.snoc (α := fun _ => R) (fun j : Fin n => s.esymm (j + 1)) 0 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.snoc_last, Fin.val_last, Multiset.esymm_cons_zero,
      Multiset.esymm_of_card_lt (by omega)]
  · rw [Fin.snoc_castSucc, Fin.val_castSucc, Multiset.esymm_cons_zero]

/-- The first elementary symmetric function of a multiset is its sum: `e₁(s) = ∑_{x ∈ s} x`. This
is the multiset counterpart of `MvPolynomial.esymm_one`. -/
theorem Multiset.esymm_one {R : Type*} [CommSemiring R] (s : Multiset R) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

/-- The first elementary symmetric function is multiplicative on product alphabets:
`e₁(s t) = e₁(s) e₁(t)`, where `s t` is the multiset of products `x y` with `x ∈ s` and `y ∈ t`. -/
theorem Multiset.esymm_one_map_mul_product {R : Type*} [CommSemiring R] (s t : Multiset R) :
    ((s ×ˢ t).map fun x => x.1 * x.2).esymm 1 = s.esymm 1 * t.esymm 1 := by
  simp only [Multiset.esymm_one]
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih => simp [Multiset.sum_map_mul_right, ih, mul_add]

/-- Elementary symmetric functions commute with ring homomorphisms:
`e_n(f(s)) = f(e_n(s))`. This is the multiset counterpart of `MvPolynomial.map_esymm`. -/
theorem Multiset.esymm_map {R S F : Type*} [CommSemiring R] [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (s : Multiset R) (n : ℕ) :
    (s.map f).esymm n = f (s.esymm n) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum,
    Function.comp_def, map_multiset_prod]

/-- Multiplying every element of a multiset by `a` multiplies its `n`-th elementary symmetric
function by `aⁿ`: `e_n(a s) = aⁿ e_n(s)`. -/
theorem Multiset.esymm_map_mul {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (n : ℕ) :
    (s.map (a * ·)).esymm n = a ^ n * s.esymm n := by
  simpa only [smul_eq_mul] using (Multiset.pow_smul_esymm a n s).symm

/-- The elementary symmetric functions of `n` copies of `a` are binomial multiples of powers of
`a`: `eⱼ(a, …, a) = (n choose j) aʲ`. -/
theorem Multiset.esymm_replicate {R : Type*} [CommSemiring R] (n j : ℕ) (a : R) :
    (Multiset.replicate n a).esymm j = n.choose j * a ^ j := by
  rw [← mul_one a, ← Multiset.map_replicate (a * ·), Multiset.esymm_map_mul,
    Multiset.esymm_replicate_one, mul_one, mul_comm]

/-- The `n`th elementary symmetric function of the products of the `m`-element submultisets of `s`
commutes with ring homomorphisms. -/
theorem Multiset.map_esymm_map_prod_powersetCard {R S F : Type*} [CommSemiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (n m : ℕ) (s : Multiset R) :
    f (((s.powersetCard m).map Multiset.prod).esymm n) =
      (((s.map f).powersetCard m).map Multiset.prod).esymm n := by
  rw [← Multiset.esymm_map, Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
  simp [map_multiset_prod]

/-- The elementary symmetric functions of a multiset of nonnegative elements of an ordered
semiring are nonnegative. -/
theorem Multiset.esymm_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {s : Multiset R} (hs : ∀ a ∈ s, 0 ≤ a) (n : ℕ) : 0 ≤ s.esymm n :=
  Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
    exact Multiset.prod_nonneg fun a ha ↦
      hs a (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 ha)

/-- For a multiset of nonnegative elements of an ordered semiring, once an elementary symmetric
function vanishes, so do all those of higher degree: `e_j(s) = 0` and `j ≤ l` give `e_l(s) = 0`.
For nonnegative reals, `e_j(s) = 0` means that fewer than `j` elements of `s` are nonzero. -/
theorem Multiset.esymm_eq_zero_of_le {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {s : Multiset R} (hs : ∀ a ∈ s, 0 ≤ a) {j l : ℕ} (hj : s.esymm j = 0)
    (hjl : j ≤ l) : s.esymm l = 0 := by
  induction l, hjl using Nat.le_induction with
  | base => exact hj
  | succ l _ ih =>
    rcases l with _ | l
    · have : (1 : R) = 0 := by simpa using ih
      simpa using congrArg (s.esymm 1 * ·) this
    clear hj
    induction s using Multiset.induction_on with
    | empty => exact Multiset.esymm_of_card_lt (by simp)
    | cons a s ihs =>
      have hs' : ∀ b ∈ s, 0 ≤ b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
      have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a s)
      rw [Multiset.esymm_cons, add_eq_zero_iff_of_nonneg_left (Multiset.esymm_nonneg hs' _)
        (mul_nonneg ha (Multiset.esymm_nonneg hs' _))] at ih
      rw [Multiset.esymm_cons, ihs hs' ih.1, ih.1, mul_zero, add_zero]

/-- Removing an element `a` of a multiset `s` from it:
`e_n(s ∖ a) = ∑_{k=0}^{n} (-1)ᵏ e_{n-k}(s) aᵏ`. This is the coefficient form of
`∏_{x ∈ s ∖ a} (1 + x t) = ∏_{x ∈ s} (1 + x t) / (1 + a t)`. -/
theorem Multiset.esymm_erase {R : Type*} [CommRing R] [DecidableEq R] {s : Multiset R} {a : R}
    (ha : a ∈ s) (n : ℕ) :
    (s.erase a).esymm n = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * s.esymm (n - k) * a ^ k := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.erase_cons_head]
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ k ∈ Finset.range (n + 1),
        (-1) ^ (k + 1) * (a ::ₘ t).esymm (n + 1 - (k + 1)) * a ^ (k + 1) =
        -a * ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (a ::ₘ t).esymm (n - k) * a ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right]
      ring
    rw [sum_range_succ', h, ← ih, Nat.sub_zero, Multiset.esymm_cons]
    ring

/-- The sum over the elements `a` of a multiset `s` of `w(a) e_n(s ∖ a)`, expanded by
`Multiset.esymm_erase` as a combination of the elementary symmetric functions of `s` and the
weighted power sums `∑_{a ∈ s} aᵏ w(a)`. -/
theorem Multiset.sum_map_mul_esymm_erase {R : Type*} [CommRing R] [DecidableEq R]
    (s : Multiset R) (w : R → R) (n : ℕ) :
    (s.map fun a ↦ w a * (s.erase a).esymm n).sum =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * s.esymm (n - k) *
        (s.map fun a ↦ a ^ k * w a).sum := by
  rw [Multiset.map_congr rfl fun a ha ↦ by rw [Multiset.esymm_erase ha, mul_sum]]
  simp only [Finset.sum_eq_multiset_sum]
  rw [Multiset.sum_map_sum_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun k _ ↦ ?_)
  rw [← Multiset.sum_map_mul_left]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ ↦ by ring)

/-- Scaling a multiset `s` by `c`, with a weight `w` satisfying `w(c a) = d w(a)`, scales
`∑_{a ∈ s} w(a) eₙ(s ∖ a)` by `cⁿ d`. No condition on `c` is needed. -/
theorem Multiset.sum_map_mul_esymm_erase_map_mul {R : Type*} [CommRing R] [DecidableEq R]
    (s : Multiset R) {w : R → R} {c d : R} (hw : ∀ a, w (c * a) = d * w a) (n : ℕ) :
    ((s.map (c * ·)).map fun a ↦ w a * ((s.map (c * ·)).erase a).esymm n).sum =
      c ^ n * d * (s.map fun a ↦ w a * (s.erase a).esymm n).sum := by
  rw [Multiset.sum_map_mul_esymm_erase, Multiset.sum_map_mul_esymm_erase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hsum : ((s.map (c * ·)).map fun a ↦ a ^ k * w a).sum =
      c ^ k * d * (s.map fun a ↦ a ^ k * w a).sum := by
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ ↦ by
      simp only [Function.comp_apply, hw, mul_pow]; ring)
  rw [Multiset.esymm_map_mul, hsum, ← pow_sub_mul_pow c hkn]
  ring

/-- The top elementary symmetric function of a multiset is its product: `e_{card s}(s) = ∏ s`. -/
@[simp]
theorem Multiset.esymm_card_eq_prod {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

/-- Reversal: the elementary symmetric functions of the inverses of a multiset `s` of nonzero
elements of a semifield are those of `s`, read backwards and divided by `e_{card s}(s) = ∏ s`. -/
theorem Multiset.esymm_map_inv_mul_prod {K : Type*} [Semifield K] (s : Multiset K)
    (hs : (0 : K) ∉ s) {j : ℕ} (hj : j ≤ Multiset.card s) :
    (s.map (·⁻¹)).esymm j * s.prod = s.esymm (Multiset.card s - j) := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    obtain rfl : j = 0 := by simpa using hj
    simp
  | cons a t ih =>
    have ha : a ≠ 0 := fun h ↦ hs (h ▸ Multiset.mem_cons_self _ _)
    have ht : (0 : K) ∉ t := fun h ↦ hs (Multiset.mem_cons_of_mem h)
    -- The factor `a⁻¹` of the new term cancels against the factor `a` of the new product.
    have hinv (x : K) : a⁻¹ * x * (a * t.prod) = x * t.prod := by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ ha, one_mul]
    rw [Multiset.card_cons] at hj ⊢
    rcases j with _ | i
    · rw [Multiset.esymm_zero, one_mul, Nat.sub_zero, ← Multiset.card_cons a t,
        Multiset.esymm_card_eq_prod]
    rw [Multiset.map_cons, Multiset.esymm_cons, Multiset.prod_cons, add_mul, hinv,
      ih ht (j := i) (by omega)]
    rcases Nat.lt_or_ge i (Multiset.card t) with hlt | hge
    · -- Both remaining indices are one more than `card t - (i + 1)`; expand by `esymm_cons`.
      have h1 : Multiset.card t - i = Multiset.card t - (i + 1) + 1 := by omega
      have h2 : Multiset.card t + 1 - (i + 1) = Multiset.card t - (i + 1) + 1 := by omega
      rw [h1, h2, Multiset.esymm_cons, ← ih ht hlt]
      ring
    · obtain rfl : i = Multiset.card t := by omega
      rw [Multiset.esymm_of_card_lt (by simp), zero_mul, zero_add, Nat.sub_self, Nat.sub_self,
        Multiset.esymm_zero, Multiset.esymm_zero]

/-- The elementary symmetric polynomial whose degree is the number of variables is the product of
all the variables: `e_n(X₁, …, X_n) = X₁ ⋯ X_n`. -/
theorem MvPolynomial.esymm_card (σ : Type*) [Fintype σ] (R : Type*) [CommSemiring R] :
    MvPolynomial.esymm σ R (Fintype.card σ) = ∏ i, MvPolynomial.X i := by
  rw [MvPolynomial.esymm, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton]

/-- The product of all the variables is a symmetric polynomial. -/
theorem MvPolynomial.isSymmetric_prod_X (σ : Type*) [Fintype σ] (R : Type*) [CommSemiring R] :
    (∏ i, MvPolynomial.X i : MvPolynomial σ R).IsSymmetric :=
  MvPolynomial.esymm_card σ R ▸ MvPolynomial.esymm_isSymmetric σ R _

/-- Renaming by a permutation maps the powers of the product of all the variables onto
themselves. -/
theorem MvPolynomial.map_renameEquiv_powers_prod_X {σ : Type*} [Fintype σ] (R : Type*)
    [CommSemiring R] (e : Equiv.Perm σ) :
    (Submonoid.powers (∏ i, MvPolynomial.X i : MvPolynomial σ R)).map
        (MvPolynomial.renameEquiv R e) =
      Submonoid.powers (∏ i, MvPolynomial.X i) := by
  rw [Submonoid.map_powers, MvPolynomial.renameEquiv_apply, MvPolynomial.isSymmetric_prod_X σ R e]

/-- **`e_n` as a sum over increasing words**: over a linearly ordered alphabet, `e_n` is the sum of
the monomials `x_(f 0) ⋯ x_(f (n-1))` over the strictly increasing words `f : Fin n → σ`, which
enumerate the `n`-element sets of letters in increasing order. -/
theorem MvPolynomial.esymm_eq_sum_strictMono (σ : Type*) [Fintype σ] [LinearOrder σ] (R : Type*)
    [CommSemiring R] (n : ℕ) [DecidablePred (StrictMono : (Fin n → σ) → Prop)] :
    MvPolynomial.esymm σ R n = ∑ f : Fin n → σ with StrictMono f, ∏ i, MvPolynomial.X (f i) := by
  classical
  rw [MvPolynomial.esymm, Finset.sum_subtype _ (p := (· ∈ Set.powersetCard σ n))
      (F := (inferInstance : Fintype (Set.powersetCard σ n)))
      fun t => by rw [mem_powersetCard_univ, Set.powersetCard.mem_iff],
    Finset.sum_subtype _ (p := StrictMono) fun f => by rw [mem_filter, and_iff_right (mem_univ f)],
    ← OrderEmbedding.equivSubtypeStrictMono.sum_comp,
    ← Set.powersetCard.ofFinEmbEquiv.symm.sum_comp]
  simp only [OrderEmbedding.equivSubtypeStrictMono_apply_coe,
    Set.powersetCard.prod_comp_ofFinEmbEquiv_symm]

/-- Over a linearly ordered alphabet, the elementary symmetric polynomial `e_n` is the sum of the
monomials of the words, indexed by any `n`-element type of positions, whose letters increase
strictly when the positions are read in the order `e`. -/
theorem MvPolynomial.esymm_eq_sum_strictMono_comp (σ : Type*) [Fintype σ] [LinearOrder σ]
    (R : Type*) [CommSemiring R] (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin n ≃ ι) :
    MvPolynomial.esymm σ R n =
      ∑ f : ι → σ with StrictMono (f ∘ e), ∏ i, MvPolynomial.X (f i) := by
  rw [MvPolynomial.esymm_eq_sum_strictMono]
  refine (Finset.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) (fun f ↦ ?_) fun f _ ↦ ?_).symm
  · simp [Equiv.arrowCongr, Function.comp_def]
  · exact (Equiv.prod_comp e fun i ↦ MvPolynomial.X (f i)).symm

/-- Over a linearly ordered alphabet, the product `e_k * e_n` is the sum of the monomials of the
words whose positions are split by `e` into `k` positions and `n` positions, and whose letters
increase strictly along each of the two parts. -/
theorem MvPolynomial.esymm_mul_esymm_eq_sum_strictMono (σ : Type*) [Fintype σ] [LinearOrder σ]
    (R : Type*) [CommSemiring R] (k n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin k ⊕ Fin n ≃ ι) :
    MvPolynomial.esymm σ R k * MvPolynomial.esymm σ R n =
      ∑ f : ι → σ with StrictMono (f ∘ e ∘ Sum.inl) ∧ StrictMono (f ∘ e ∘ Sum.inr),
        ∏ i, MvPolynomial.X (f i) := by
  rw [MvPolynomial.esymm_eq_sum_strictMono, MvPolynomial.esymm_eq_sum_strictMono,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_equiv ((Equiv.sumArrowEquivProdArrow _ _ σ).symm.trans
    (e.arrowCongr (Equiv.refl _))) (fun ⟨u, v⟩ ↦ ?_) fun ⟨u, v⟩ _ ↦ ?_
  · simp [Function.comp_def]
  · rw [← Equiv.prod_comp e]
    simp [Fintype.prod_sum_type]

/-- The elementary symmetric polynomial `e_k` vanishes when `k` exceeds the number of variables. -/
theorem MvPolynomial.esymm_eq_zero_of_card_lt {σ : Type*} [Fintype σ] {R : Type*}
    [CommSemiring R] {k : ℕ} (h : Fintype.card σ < k) : MvPolynomial.esymm σ R k = 0 := by
  rw [MvPolynomial.esymm_eq_multiset_esymm]
  exact Multiset.esymm_of_card_lt (by simpa using h)

/-- An elementary product vanishes if one of its parts exceeds the alphabet size. -/
theorem MvPolynomial.esymmPart_eq_zero_of_card_lt {σ R : Type*} [Fintype σ] [CommSemiring R]
    {n i : ℕ} {μ : n.Partition} (hi : i ∈ μ.parts) (h : Fintype.card σ < i) :
    MvPolynomial.esymmPart σ R μ = 0 :=
  Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨i, hi, MvPolynomial.esymm_eq_zero_of_card_lt h⟩)

/-- The constant coefficient of an elementary symmetric polynomial is `1` in degree zero and
`0` in positive degree. -/
@[simp]
theorem MvPolynomial.constantCoeff_esymm {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]
    (n : ℕ) : MvPolynomial.constantCoeff (MvPolynomial.esymm σ R n) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · simp [hn]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.constantCoeff_X]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Finset.prod_const, (Finset.mem_powersetCard.1 ht).2, zero_pow hn]

/-- Renaming the variables by a permutation fixes the multiset of all variables. -/
theorem MvPolynomial.map_rename_univ_val_map_X {σ : Type*} [Fintype σ] {R : Type*}
    [CommSemiring R] (e : Equiv.Perm σ) :
    (Finset.univ.val.map (MvPolynomial.X : σ → MvPolynomial σ R)).map (MvPolynomial.rename e) =
      Finset.univ.val.map MvPolynomial.X := by
  have h : MvPolynomial.rename e ∘ MvPolynomial.X = (MvPolynomial.X : σ → MvPolynomial σ R) ∘ e :=
    funext fun i => MvPolynomial.rename_X e i
  rw [Multiset.map_map, h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Setting the last of `d + 1` variables to zero turns the multiset of all variables into the
multiset of the first `d` variables and a zero. -/
theorem MvPolynomial.map_aeval_snoc_zero_univ_val_map_X {R : Type*} [CommSemiring R] {d : ℕ} :
    (Finset.univ.val.map (MvPolynomial.X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) R)).map
        (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0)) =
      0 ::ₘ Finset.univ.val.map MvPolynomial.X := by
  rw [Multiset.map_map, show (MvPolynomial.aeval (Fin.snoc MvPolynomial.X 0) :
      _ → MvPolynomial (Fin d) R) ∘ MvPolynomial.X = Fin.snoc MvPolynomial.X 0 from
    funext fun i => MvPolynomial.aeval_X _ i]
  simp only [Fin.univ_val_map, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
    List.concat_eq_append, ← Multiset.coe_add, Multiset.coe_singleton]
  rw [Multiset.add_comm, Multiset.singleton_add]

namespace TauCeti

section esymmInt

variable (σ : Type*) [Fintype σ] (R : Type*) [CommSemiring R]

/-- The **elementary symmetric polynomial of integer degree** `m`: `e_m` for `m ≥ 0` and `0` for
`m < 0`.  This is the indexing determinantal formulas such as the dual Jacobi--Trudi identity
use. -/
noncomputable def esymmInt (m : ℤ) : MvPolynomial σ R :=
  if 0 ≤ m then MvPolynomial.esymm σ R m.toNat else 0

variable {σ R}

/-- In a nonnegative degree, `TauCeti.esymmInt` is `MvPolynomial.esymm`. -/
@[simp]
theorem esymmInt_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    esymmInt σ R m = MvPolynomial.esymm σ R m.toNat := by
  simp [esymmInt, hm]

/-- In a negative degree, `TauCeti.esymmInt` vanishes. -/
@[simp]
theorem esymmInt_of_neg {m : ℤ} (hm : m < 0) : esymmInt σ R m = 0 := by
  simp [esymmInt, not_le.mpr hm]

/-- In a natural-number degree, `TauCeti.esymmInt` is `MvPolynomial.esymm`. -/
theorem esymmInt_natCast (n : ℕ) : esymmInt σ R n = MvPolynomial.esymm σ R n := by
  simp [esymmInt]

/-- `e_0 = 1`. -/
theorem esymmInt_zero : esymmInt σ R 0 = 1 := by
  simp

/-- Changing the coefficients along a ring homomorphism preserves `TauCeti.esymmInt`. -/
@[simp]
theorem map_esymmInt {S : Type*} [CommSemiring S] (m : ℤ) (f : R →+* S) :
    MvPolynomial.map f (esymmInt σ R m) = esymmInt σ S m := by
  unfold esymmInt
  split_ifs <;> simp [MvPolynomial.map_esymm]

/-- Renaming the variables along a bijection preserves `TauCeti.esymmInt`. -/
@[simp]
theorem rename_esymmInt {τ : Type*} [Fintype τ] (m : ℤ) (e : σ ≃ τ) :
    MvPolynomial.rename e (esymmInt σ R m) = esymmInt τ R m := by
  unfold esymmInt
  split_ifs <;> simp [MvPolynomial.rename_esymm]

end esymmInt

section symmetricEsymm

variable (σ : Type*) [Fintype σ] (R : Type*) [CommSemiring R]

/-- The elementary symmetric polynomial `MvPolynomial.esymm σ R k`, as an element of
`MvPolynomial.symmetricSubalgebra`. -/
noncomputable def symmetricEsymm (k : ℕ) : MvPolynomial.symmetricSubalgebra σ R :=
  ⟨MvPolynomial.esymm σ R k, MvPolynomial.esymm_isSymmetric σ R k⟩

variable {σ R}

@[simp, norm_cast]
theorem coe_symmetricEsymm (k : ℕ) :
    (symmetricEsymm σ R k : MvPolynomial σ R) = MvPolynomial.esymm σ R k :=
  (rfl)

/-- `e_0 = 1` in the symmetric subalgebra. -/
@[simp]
theorem symmetricEsymm_zero : symmetricEsymm σ R 0 = 1 :=
  Subtype.ext (by simp)

/-- Renaming the variables along a bijection sends `e_k` to `e_k`. -/
@[simp]
theorem renameSymmetricSubalgebra_symmetricEsymm {τ : Type*} [Fintype τ] (e : σ ≃ τ) (k : ℕ) :
    MvPolynomial.renameSymmetricSubalgebra e (symmetricEsymm σ R k) = symmetricEsymm τ R k :=
  Subtype.ext (by simp [MvPolynomial.rename_esymm])

/-- The elementary symmetric polynomial `e_k` in the symmetric subalgebra vanishes when `k`
exceeds the number of variables. -/
theorem symmetricEsymm_eq_zero_of_lt {k : ℕ} (h : Fintype.card σ < k) :
    symmetricEsymm σ R k = 0 := by
  ext1
  rw [coe_symmetricEsymm, ZeroMemClass.coe_zero]
  exact MvPolynomial.esymm_eq_zero_of_card_lt h

end symmetricEsymm

section MultisetGeneratingFunction

variable {R : Type*} [CommSemiring R]

/-- **The generating function of the elementary symmetric functions of a multiset**:
`∑ₙ eₙ(s) tⁿ = ∏_{a ∈ s} (1 + a t)`. -/
theorem _root_.Multiset.mk_esymm_eq_prod_one_add_X (s : Multiset R) :
    PowerSeries.mk (fun n => s.esymm n) =
      (s.map fun a => 1 + PowerSeries.C a * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    ext (_ | n)
    · simp
    · simpa using Multiset.esymm_of_card_lt (s := (0 : Multiset R)) (n := n + 1) (by simp)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih]
    ext (_ | n)
    · simp
    · simp [Multiset.esymm_cons, add_mul, mul_assoc, PowerSeries.coeff_succ_X_mul]

/-- **The elementary symmetric functions of a sum of multisets** are the convolution of those of
the summands: `eₙ(s + t) = ∑_{i + j = n} eᵢ(s) eⱼ(t)`. -/
theorem _root_.Multiset.esymm_add (s t : Multiset R) (n : ℕ) :
    (s + t).esymm n = ∑ p ∈ antidiagonal n, s.esymm p.1 * t.esymm p.2 := by
  have h := congrArg (PowerSeries.coeff n) (Multiset.mk_esymm_eq_prod_one_add_X (s + t))
  rw [Multiset.map_add, Multiset.prod_add, ← Multiset.mk_esymm_eq_prod_one_add_X,
    ← Multiset.mk_esymm_eq_prod_one_add_X, PowerSeries.coeff_mul] at h
  simpa only [PowerSeries.coeff_mk] using h

/-- Adjoining a zero to `s` does not change the `n`th elementary symmetric function of the products
of the `m`-element submultisets of `s`. -/
theorem _root_.Multiset.esymm_map_prod_powersetCard_cons_zero (n m : ℕ) (s : Multiset R) :
    (((0 ::ₘ s).powersetCard m).map Multiset.prod).esymm n =
      ((s.powersetCard m).map Multiset.prod).esymm n := by
  cases m with
  | zero => simp
  | succ m =>
    have h : ((s.powersetCard m).map (Multiset.cons 0)).map Multiset.prod =
        Multiset.replicate (Multiset.card (s.powersetCard m)) 0 := by
      rw [Multiset.map_map]
      refine Multiset.eq_replicate.mpr ⟨by simp, fun b hb => ?_⟩
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hb
      simp
    rw [Multiset.powersetCard_cons, Multiset.map_add, h, Multiset.esymm_add,
      Finset.sum_eq_single (n, 0)]
    · simp
    · rintro ⟨i, _ | j⟩ hij hne
      · simp_all
      · simp
    · simp

/-- **The elementary symmetric functions of a product alphabet**: `eₙ(s t)` is the coefficient of
`uⁿ` in `∏_{y ∈ t} ∑ₖ eₖ(s) (y u)ᵏ`, where `s t` is the multiset of products `x y` with `x ∈ s`
and `y ∈ t`. -/
theorem _root_.Multiset.esymm_map_mul_product (s t : Multiset R) (n : ℕ) :
    ((s ×ˢ t).map fun x => x.1 * x.2).esymm n =
      PowerSeries.coeff n
        (t.map fun y => PowerSeries.rescale y (PowerSeries.mk fun k => s.esymm k)).prod := by
  have h := congrArg (PowerSeries.coeff n)
    (Multiset.mk_esymm_eq_prod_one_add_X ((s ×ˢ t).map fun x => x.1 * x.2))
  rw [PowerSeries.coeff_mk] at h
  have hy (y : R) : PowerSeries.rescale y (PowerSeries.mk fun k => s.esymm k) =
      (s.map fun x => 1 + PowerSeries.C (x * y) * PowerSeries.X).prod := by
    have he : (fun k => y ^ k * s.esymm k) = fun k => (s.map (y • ·)).esymm k :=
      funext fun k => by rw [← Multiset.pow_smul_esymm, smul_eq_mul]
    rw [PowerSeries.rescale_mk, he, Multiset.mk_esymm_eq_prod_one_add_X, Multiset.map_map]
    simp [mul_comm]
  rw [h, Multiset.map_map, Multiset.prod_map_product_eq_prod_prod, Multiset.prod_map_prod_map]
  simp only [hy, Function.comp_apply]

end MultisetGeneratingFunction

section GeneratingFunction

variable {σ : Type*} [Fintype σ] (R : Type*) [CommSemiring R]

/-- **The coefficient of `tⁿ` in `∏ᵢ (1 + xᵢ t)`**: the sum, over the `n`-element subsets `s` of
the variables, of the product of the variables in `s`. -/
theorem coeff_prod_one_add_C_mul_X (n : ℕ) :
    (∏ i, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) *
      PowerSeries.X)).coeff n =
      ∑ s ∈ Finset.powersetCard n (Finset.univ : Finset σ), ∏ i ∈ s, MvPolynomial.X i := by
  classical
  rw [Finset.prod_one_add, map_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∏ i ∈ s, (PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) * PowerSeries.X) =
      PowerSeries.C (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ R)) *
        PowerSeries.X ^ s.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  rw [h, PowerSeries.coeff_C_mul_X_pow]
  by_cases hs : s.card = n
  · subst hs
    simp
  · have hnt : n ≠ s.card := fun h => hs h.symm
    simp [hs, hnt]

/-- **The generating function of the elementary symmetric polynomials**:
`∑ₙ eₙ tⁿ = ∏ᵢ (1 + xᵢ t)`. -/
theorem mk_esymm_eq_prod_one_add_X :
    PowerSeries.mk (fun n => MvPolynomial.esymm σ R n) =
      ∏ i, (1 + PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) * PowerSeries.X) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mk, coeff_prod_one_add_C_mul_X, MvPolynomial.esymm]

variable {R}

/-- **The generating function of the elementary symmetric functions of a family**:
`∑ₙ eₙ(w) tⁿ = ∏ᵢ (1 + wᵢ t)` for a finite family `w` of elements of a commutative semiring. -/
theorem mk_multiset_esymm_eq_prod_one_add_X (w : σ → R) :
    PowerSeries.mk (fun n => (Finset.univ.val.map w).esymm n) =
      ∏ i, (1 + PowerSeries.C (w i) * PowerSeries.X) := by
  rw [Multiset.mk_esymm_eq_prod_one_add_X, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

/-- **The homogeneous evaluated generating function of the elementary symmetric polynomials**:
for a finite family `μ` of elements of a commutative semiring and any `a`, `b`,
`∏ᵢ (a + b μᵢ) = ∑_{k ≤ n} eₖ(μ) bᵏ aⁿ⁻ᵏ`, where `n = |σ|`. -/
theorem prod_add_mul_eq_sum_esymm (μ : σ → R) (a b : R) :
    ∏ i, (a + b * μ i) =
      ∑ k ∈ Finset.range (Fintype.card σ + 1),
        MvPolynomial.eval μ (MvPolynomial.esymm σ R k) * b ^ k * a ^ (Fintype.card σ - k) := by
  classical
  simp_rw [add_comm a]
  rw [Finset.prod_add, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (Fintype.card σ + 1)) fun s _ ↦ by
      simpa [Nat.lt_succ_iff] using Finset.card_le_univ s]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.powersetCard_eq_filter]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ_sdiff,
    (Finset.mem_powersetCard.mp hs).2]
  ring

/-- **The evaluated generating function of the elementary symmetric polynomials**: for a finite
family `μ` of elements of a commutative semiring and any `t`,
`∏ᵢ (1 + t μᵢ) = ∑_{k ≤ |σ|} eₖ(μ) tᵏ`. -/
theorem prod_one_add_mul_eq_sum_esymm (μ : σ → R) (t : R) :
    ∏ i, (1 + t * μ i) =
      ∑ k ∈ Finset.range (Fintype.card σ + 1),
        MvPolynomial.eval μ (MvPolynomial.esymm σ R k) * t ^ k := by
  simpa using prod_add_mul_eq_sum_esymm μ 1 t

/-- **`eₙ` of the products `fᵢ gⱼ`, grouped by the second index**: substituting `fᵢ gⱼ` for the
variable indexed by `(i, j)` in `eₙ` on the alphabet `σ × τ` gives `∑_l ∏ⱼ gⱼ^{lⱼ} e_{lⱼ}(f)`, the
sum running over the exponent vectors `l` on `τ` of total degree `n`. In generating-function form,
the product of the factors `1 + fᵢ gⱼ t` over all pairs is computed one `j` at a time, the factors
with a fixed `j` multiplying to `∑ₘ gⱼᵐ eₘ(f) tᵐ`. -/
theorem aeval_esymm_prod_eq_sum_finsuppAntidiag {τ S : Type*} [Fintype τ] [DecidableEq τ]
    [CommSemiring S] [Algebra R S] (f : σ → S) (g : τ → S) (n : ℕ) :
    MvPolynomial.aeval (fun p : σ × τ => f p.1 * g p.2) (MvPolynomial.esymm (σ × τ) R n) =
      ∑ l ∈ Finset.finsuppAntidiag Finset.univ n,
        ∏ j, g j ^ l j * MvPolynomial.aeval f (MvPolynomial.esymm σ R (l j)) := by
  have hscale (j : τ) (m : ℕ) : g j ^ m * (Finset.univ.val.map f).esymm m =
      (Finset.univ.val.map fun i => f i * g j).esymm m := by
    rw [← smul_eq_mul, Multiset.pow_smul_esymm, Multiset.map_map]
    simp only [Function.comp_def, smul_eq_mul, mul_comm (g j)]
  have h : PowerSeries.mk (fun m => MvPolynomial.aeval (fun p : σ × τ => f p.1 * g p.2)
      (MvPolynomial.esymm (σ × τ) R m)) =
      ∏ j, PowerSeries.mk fun m => g j ^ m * MvPolynomial.aeval f (MvPolynomial.esymm σ R m) := by
    simp only [MvPolynomial.aeval_esymm_eq_multiset_esymm, hscale,
      mk_multiset_esymm_eq_prod_one_add_X, Fintype.prod_prod_type_right]
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod] using
    congrArg (PowerSeries.coeff n) h

end GeneratingFunction

section SignedGeneratingFunction

variable {σ : Type*} [Fintype σ] (R : Type*) [CommRing R]

/-- **The signed generating function of the elementary symmetric polynomials**:
`∑ₙ (-1)ⁿ eₙ tⁿ = ∏ᵢ (1 - xᵢ t)`. -/
theorem mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X :
    PowerSeries.mk (fun n => (-1 : MvPolynomial σ R) ^ n * MvPolynomial.esymm σ R n) =
      ∏ i, (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) * PowerSeries.X) := by
  rw [← PowerSeries.rescale_mk, mk_esymm_eq_prod_one_add_X (σ := σ) R, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_add, map_mul, map_neg, map_one, PowerSeries.rescale_X, PowerSeries.rescale_C]
  ring

end SignedGeneratingFunction

/-- **The elementary symmetric functions of a shifted family**: translating every entry of
`μ : σ → R` by `t`, with `n = |σ|`,
`e_k(μ + t·(1, …, 1)) = ∑_{j ≤ k} binom(n - j, k - j) e_j(μ) t^(k - j)`.
For `k > n` both sides vanish. -/
theorem eval_add_smul_one_esymm {σ R : Type*} [Fintype σ] [CommSemiring R] (μ : σ → R) (t : R)
    (k : ℕ) :
    MvPolynomial.eval (μ + t • 1) (MvPolynomial.esymm σ R k) =
      ∑ j ∈ range (k + 1), ((Fintype.card σ - j).choose (k - j) : R) *
        MvPolynomial.eval μ (MvPolynomial.esymm σ R j) * t ^ (k - j) := by
  classical
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, Pi.add_apply,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mul_sum, sum_mul]
  calc ∑ s ∈ powersetCard k univ, ∏ i ∈ s, (μ i + t)
      = ∑ s ∈ powersetCard k univ, ∑ u ∈ s.powerset, (∏ i ∈ u, μ i) * t ^ (k - #u) := by
        refine sum_congr rfl fun s hs ↦ ?_
        rw [prod_add]
        refine sum_congr rfl fun u hu ↦ ?_
        rw [prod_const, card_sdiff_of_subset (mem_powerset.mp hu), (mem_powersetCard.mp hs).2]
    _ = ∑ u ∈ univ.powerset with #u ≤ k,
          ∑ s ∈ powersetCard k univ with u ⊆ s, (∏ i ∈ u, μ i) * t ^ (k - #u) := by
        refine sum_comm' fun s u ↦ ?_
        simp only [mem_powersetCard, mem_powerset, mem_filter, subset_univ, true_and]
        constructor
        · rintro ⟨hs, hu⟩
          exact ⟨⟨hs, hu⟩, hs ▸ card_le_card hu⟩
        · rintro ⟨⟨hs, hu⟩, -⟩
          exact ⟨hs, hu⟩
    _ = ∑ u ∈ univ.powerset with #u ≤ k,
          ((Fintype.card σ - #u).choose (k - #u) : R) * (∏ i ∈ u, μ i) * t ^ (k - #u) := by
        refine sum_congr rfl fun u hu ↦ ?_
        rw [sum_const, card_filter_powersetCard_subset u univ k (subset_univ u)
          (mem_filter.mp hu).2, card_univ, nsmul_eq_mul, mul_assoc]
    _ = _ := by
        rw [← sum_fiberwise_of_maps_to (g := card) (t := range (k + 1))
          fun u hu ↦ mem_range_succ_iff.mpr (mem_filter.mp hu).2]
        refine sum_congr rfl fun j hj ↦ ?_
        have hset : (univ : Finset σ).powerset.filter (fun u ↦ #u ≤ k ∧ #u = j) =
            powersetCard j univ := by
          ext u
          simp only [mem_filter, mem_powerset, mem_powersetCard, subset_univ, true_and]
          constructor
          · exact fun h ↦ h.2
          · exact fun h ↦ ⟨h ▸ mem_range_succ_iff.mp hj, h⟩
        rw [filter_filter, hset]
        refine sum_congr rfl fun u hu ↦ ?_
        rw [(mem_powersetCard.mp hu).2]

section Evaluation

open MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- `e_k(1, …, 1) = binom(n, k)`, where `n = |σ|`. -/
@[simp]
theorem eval_one_esymm (k : ℕ) : eval 1 (esymm σ R k) = (Fintype.card σ).choose k := by
  simp [esymm, card_powersetCard]

/-- `e_k` is symmetric: `e_k(μ ∘ e) = e_k(μ)` for every permutation `e` of the variables. -/
@[simp]
theorem eval_comp_perm_esymm (e : Equiv.Perm σ) (μ : σ → R) (k : ℕ) :
    eval (μ ∘ e) (esymm σ R k) = eval μ (esymm σ R k) := by
  rw [← eval_rename, esymm_isSymmetric σ R k e]

/-- `e_n(μ) = ∏ᵢ μᵢ`, where `n = |σ|`. -/
theorem eval_esymm_card (μ : σ → R) : eval μ (esymm σ R (Fintype.card σ)) = ∏ i, μ i := by
  simp [esymm_card]

end Evaluation

section DeletedEntry

open Function MvPolynomial

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

/-- **`σ_{k;i}` is the elementary symmetric function of the other entries.** Setting the `i`-th
entry of a family `f` to zero and evaluating `e_k` gives `e_k` of the entries `f j`, `j ≠ i`. -/
theorem aeval_update_zero_esymm {S : Type*} [CommSemiring S] [Algebra R S] (f : σ → S) (i : σ)
    (k : ℕ) :
    aeval (update f i 0) (esymm σ R k) = ((univ.erase i).val.map f).esymm k := by
  have h : univ.val.map (update f i 0) = 0 ::ₘ (univ.erase i).val.map f := by
    rw [← Multiset.cons_erase (mem_univ i), Multiset.map_cons, update_self, erase_val]
    refine congrArg _ (Multiset.map_congr rfl fun j hj ↦ update_of_ne ?_ _ _)
    exact ((Multiset.Nodup.mem_erase_iff univ.nodup).mp hj).1
  rw [aeval_esymm_eq_multiset_esymm, h]
  cases k <;> simp

/-- **The recurrence of the elementary symmetric functions along one entry**:
`σ_{k+1}(f) = f_i σ_{k;i}(f) + σ_{k+1;i}(f)`, where `σ_{k;i}(f)` is the value of `e_k` with the
`i`-th entry of `f` set to zero. At `f = X` this decomposes `e_{k+1}` along the variable `X_i`. -/
theorem aeval_esymm_succ_eq_mul_add {S : Type*} [CommSemiring S] [Algebra R S] (f : σ → S)
    (i : σ) (k : ℕ) :
    aeval f (esymm σ R (k + 1)) =
      f i * aeval (update f i 0) (esymm σ R k) + aeval (update f i 0) (esymm σ R (k + 1)) := by
  rw [aeval_update_zero_esymm, aeval_update_zero_esymm, aeval_esymm_eq_multiset_esymm,
    ← Multiset.cons_erase (mem_univ i), Multiset.map_cons, erase_val, Multiset.esymm_cons,
    add_comm]

/-- **The evaluated recurrence along one entry**: `σ_{k+1}(f) = f_i σ_{k;i}(f) + σ_{k+1;i}(f)`
for a family `f` of values in the coefficient ring, the `eval` form of
`aeval_esymm_succ_eq_mul_add`. -/
theorem eval_esymm_succ_eq_mul_add (f : σ → R) (i : σ) (k : ℕ) :
    eval f (esymm σ R (k + 1)) =
      f i * eval (update f i 0) (esymm σ R k) + eval (update f i 0) (esymm σ R (k + 1)) := by
  simpa using aeval_esymm_succ_eq_mul_add (R := R) f i k

/-- **`σ_{k+1}` is affine along a coordinate line**: on the line `f + t eᵢ`,
`σ_{k+1}(f + t eᵢ) = (f_i + t) σ_{k;i}(f) + σ_{k+1;i}(f)`, so its slope is `σ_{k;i}(f)`. -/
theorem eval_add_smul_single_esymm_succ (f : σ → R) (i : σ) (k : ℕ) (t : R) :
    eval (f + t • Pi.single i 1) (esymm σ R (k + 1)) =
      (f i + t) * eval (update f i 0) (esymm σ R k) +
        eval (update f i 0) (esymm σ R (k + 1)) := by
  have hu : update (f + t • Pi.single i 1) i 0 = update f i 0 := by
    ext j
    by_cases hj : j = i <;> simp [hj, update_of_ne]
  have h := aeval_esymm_succ_eq_mul_add (R := R) (f + t • Pi.single i 1) i k
  simp only [hu] at h
  simpa using h

/-- **The sum of the elementary symmetric functions with one entry deleted**:
`∑_i σ_{k;i}(μ) = (n - k) σ_k(μ)` for `n` variables, where `σ_{k;i}(μ)` is the value of `e_k`
with the `i`-th entry of `μ` set to zero. Since `σ_{k;i} = ∂σ_{k+1}/∂μ_i`, this is the sum
`∑_i ∂σ_{k+1}/∂μ_i = (n - k) σ_k` of the partial derivatives. For `k > n` both sides vanish. -/
theorem sum_eval_update_zero_esymm (μ : σ → R) (k : ℕ) :
    ∑ i, eval (update μ i 0) (esymm σ R k) =
      ((Fintype.card σ - k : ℕ) : R) * eval μ (esymm σ R k) := by
  have h : ∀ i, eval (update μ i 0) (esymm σ R k) =
      ∑ s ∈ powersetCard k univ, if i ∉ s then ∏ j ∈ s, μ j else 0 := by
    intro i
    simp only [esymm, map_sum, map_prod, eval_X]
    refine sum_congr rfl fun s _ ↦ ?_
    split_ifs with hi
    · exact prod_eq_zero hi (update_self ..)
    · exact prod_congr rfl fun j hj ↦ update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  simp_rw [h]
  simp only [esymm, map_sum, map_prod, eval_X, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← sum_filter, sum_const, filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ s),
    card_univ, (mem_powersetCard.mp hs).2, nsmul_eq_mul]

end DeletedEntry

/-- The elementary symmetric polynomials in two variables, written out explicitly:
`e₁ = x₀ + x₁` and `e₂ = x₀ x₁`. -/
theorem esymm_fin_two {R : Type*} [CommSemiring R] :
    MvPolynomial.esymm (Fin 2) R 1 = MvPolynomial.X 0 + MvPolynomial.X 1 ∧
      MvPolynomial.esymm (Fin 2) R 2 = MvPolynomial.X 0 * MvPolynomial.X 1 :=
  ⟨by simp [MvPolynomial.esymm_one, Fin.sum_univ_two],
    by simpa [Fin.prod_univ_two] using MvPolynomial.esymm_card (Fin 2) R⟩

/-- The elementary symmetric polynomials in four variables, written out explicitly. -/
theorem esymm_fin_four {R : Type*} [CommSemiring R] :
    MvPolynomial.esymm (Fin 4) R 1 =
        MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 ∧
      MvPolynomial.esymm (Fin 4) R 2 =
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
          MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 3 ∧
      MvPolynomial.esymm (Fin 4) R 3 =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
          MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 +
          MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 ∧
      MvPolynomial.esymm (Fin 4) R 4 =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
  have h1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)) = {{0}, {1}, {2}, {3}} := by
    decide
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
    decide
  have h3 : Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)) =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
    decide
  have h4 : Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) = {{0, 1, 2, 3}} := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp (config := { decide := true }) only [MvPolynomial.esymm, h1, h2, h3, h4,
        Finset.sum_insert, Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton,
        Finset.mem_insert, Finset.mem_singleton, add_assoc, mul_assoc]

open MvPolynomial in
/-- The elementary-symmetric recursion after separating one variable. -/
theorem esymm_option_succ (R σ : Type*) [CommSemiring R] [Fintype σ] (k : ℕ) :
    MvPolynomial.esymm (Option σ) R (k + 1) =
      rename some (esymm σ R (k + 1)) + X none * rename some (esymm σ R k) := by
  classical
  simp only [esymm_eq_multiset_esymm, ← Multiset.esymm_map (rename some)]
  simp [univ_option, Finset.insertNone, Multiset.esymm_cons, add_comm]

open MvPolynomial in
/-- The elementary-symmetric recursion after separating the last variable of `Fin (n + 1)`.
The `castSucc` embedding retains the first `n` variables.
This is the index transport of `esymm_option_succ` used by the last-strand tensor model. -/
theorem esymm_fin_castSucc (R : Type*) [CommSemiring R] (n k : ℕ) :
    esymm (Fin (n + 1)) R (k + 1) =
      rename Fin.castSucc (esymm (Fin n) R (k + 1)) +
        X (Fin.last n) * rename Fin.castSucc (esymm (Fin n) R k) := by
  have h := congrArg (rename finSuccEquivLast.symm) (esymm_option_succ R (Fin n) k)
  simpa only [rename_esymm, map_add, map_mul, rename_rename, rename_X,
    Function.comp_def, finSuccEquivLast_symm_some, finSuccEquivLast_symm_none] using h

end TauCeti
