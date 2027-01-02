/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.HallLittlewood
import TauCeti.Algebra.BigOperators.Finset.Pairs.Covering
import TauCeti.Algebra.BigOperators.Finset.Pairs.Perm
import TauCeti.GroupTheory.Perm.Basic

/-!
# The alternating sums defining Hall–Littlewood polynomials, at integral exponents

For points `x₀, …, x_{n-1}` of a field and `t` in a ring of scalars, this file studies

`R_a(x) = ∑_w sgn(w) ∏_i x_{w i} ^ a_i * ∏_{i < j} (x_{w i} - t x_{w j})`

for an arbitrary vector `a` of integers (`TauCeti.hallLittlewoodAlternant`). If `a` is a decreasing
vector `λ` of natural numbers, then `R_λ` is the Vandermonde alternant times `v_λ(t) P_λ(x; t)`,
where `P_λ` is the Hall–Littlewood polynomial and `v_λ(t)` is the product of the `t`-factorials of
the multiplicities of `λ`.

Suppose that all the `x_i` are nonzero. For two consecutive indices `i < j` and `s` their
transposition, the values of `R` satisfy the linear relation

`t (R_{a + e_i} + R_{s a + e_i}) = R_{a + e_j} + R_{s a + e_j}`,

since the factor `x_{w i} - t x_{w j}` is all that distinguishes `i` from `j`. If moreover the image
of `t` in the field is nonzero, then summing the relation over a string `a, a + α, …, a + d α` with
`α = e_j - e_i` and `a_i - a_j = d ≥ 0` gives the vanishing of
`∑_{k < d} t ^ k (F (a + (k + 1) α) - F (a + k α))` for the twist `F a = t ^ (∑_{i < j} a_i) R_a`.
For `t = q⁻¹` this is a sufficient condition on the values `F a` at the matrices `ϖ ^ a` for the
averaging argument in the proof of Macdonald's formula for `GL_n` over a field with residue
cardinality `q`.

## Main definitions

* `TauCeti.hallLittlewoodAlternant`: the alternating sum `R_a(x)`.

## Main results

* `TauCeti.hallLittlewoodAlternant_comp_perm_left`: a permutation of the `x_i` multiplies the sum
  by its sign.
* `TauCeti.hallLittlewoodAlternant_add_const`: adding a constant `c` to the exponents multiplies the
  sum by `(∏ i, x_i) ^ c`, at nonzero `x_i`.
* `TauCeti.mul_hallLittlewoodAlternant_add_eq`: the relation for a covering pair `i ⋖ j`, at nonzero
  `x_i`.
* `TauCeti.mul_hallLittlewoodAlternant_add_single_eq_of_apply_eq`: its half if `a_i = a_j`.
* `TauCeti.sum_range_pow_mul_sub_eq_zero_of_eq_zpow_mul_hallLittlewoodAlternant`: the relation for
  a string of exponents, at nonzero `x_i` and for `t` with nonzero image.
* `TauCeti.hallLittlewoodAlternant_natCast`: the factorization for a decreasing vector of natural
  numbers.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter III, §1 and §2.
-/

public section

open Finset Equiv MvPolynomial

namespace TauCeti

variable {R L : Type*} [CommRing R] [Field L] [Algebra R L] {n : ℕ}

/-- The alternating sum `∑_w sgn(w) ∏_i x_{w i} ^ a_i * ∏_{i < j} (x_{w i} - t x_{w j})` over the
permutations `w` of `Fin n`, for an integral exponent vector `a`. -/
noncomputable def hallLittlewoodAlternant (t : R) (x : Fin n → L) (a : Fin n → ℤ) : L :=
  ∑ w : Perm (Fin n), Perm.sign w • ((∏ i, x (w i) ^ a i) *
    ∏ p : Fin n × Fin n with p.1 < p.2, (x (w p.1) - algebraMap R L t * x (w p.2)))

/-- The defining formula for the alternating sum. -/
theorem hallLittlewoodAlternant_def (t : R) (x : Fin n → L) (a : Fin n → ℤ) :
    hallLittlewoodAlternant t x a = ∑ w : Perm (Fin n), Perm.sign w • ((∏ i, x (w i) ^ a i) *
      ∏ p : Fin n × Fin n with p.1 < p.2, (x (w p.1) - algebraMap R L t * x (w p.2))) :=
  (rfl)

/-- The alternating sum is alternating: permuting the points `x_i` multiplies it by the sign of the
permutation. -/
@[simp]
theorem hallLittlewoodAlternant_comp_perm_left (t : R) (x : Fin n → L) (a : Fin n → ℤ)
    (σ : Perm (Fin n)) :
    hallLittlewoodAlternant t (x ∘ σ) a = Perm.sign σ • hallLittlewoodAlternant t x a := by
  simp only [hallLittlewoodAlternant_def, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun w ↦ ?_
  simp [smul_smul, ← mul_assoc]

/-- At nonzero points `x_i`, adding a constant `c` to the exponents multiplies the alternating sum
by `(∏ i, x_i) ^ c`. -/
theorem hallLittlewoodAlternant_add_const (t : R) {x : Fin n → L} (hx : ∀ i, x i ≠ 0)
    (a : Fin n → ℤ) (c : ℤ) :
    hallLittlewoodAlternant t x (fun i ↦ a i + c) =
      (∏ i, x i) ^ c * hallLittlewoodAlternant t x a := by
  simp only [hallLittlewoodAlternant_def, mul_sum, mul_smul_comm]
  refine sum_congr rfl fun w _ ↦ congrArg _ ?_
  simp_rw [zpow_add₀ (hx _), prod_mul_distrib, prod_zpow, Equiv.prod_comp w x]
  ring

/-- The difference of the two sides of the rank one relation is an alternating sum of monomials with
coefficients `Q w` which do not change when `w` is multiplied by the transposition. -/
private theorem exists_mul_sub_eq_sum {t : R} {x : Fin n → L} (hx : ∀ i, x i ≠ 0) {i j : Fin n}
    (hij : i ⋖ j) : ∃ Q : Perm (Fin n) → L, (∀ w, Q (w * swap i j) = Q w) ∧ ∀ a : Fin n → ℤ,
      algebraMap R L t * hallLittlewoodAlternant t x (a + Pi.single i 1) -
          hallLittlewoodAlternant t x (a + Pi.single j 1) =
        ∑ w : Perm (Fin n), Perm.sign w • ((∏ l, x (w l) ^ a l) * Q w) := by
  have hmon (w : Perm (Fin n)) (a : Fin n → ℤ) (k : Fin n) :
      ∏ l, x (w l) ^ (a + Pi.single k 1 : Fin n → ℤ) l = (∏ l, x (w l) ^ a l) * x (w k) := by
    simp_rw [Pi.add_apply, zpow_add₀ (hx _), prod_mul_distrib]
    congr 1
    rw [prod_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]
    simp
  let E (w : Perm (Fin n)) : L :=
    ∏ p : Fin n × Fin n with p.1 < p.2, (x (w p.1) - algebraMap R L t * x (w p.2))
  refine ⟨fun w ↦ (algebraMap R L t * x (w i) - x (w j)) * E w, fun w ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨r, h₁, h₂⟩ :=
      exists_prod_lt_comp_swap (fun k l ↦ x (w k) - algebraMap R L t * x (w l)) hij
    simp only [E, prod_filter, Perm.coe_mul, Function.comp_apply, h₁, h₂, swap_apply_left,
      swap_apply_right]
    ring
  · simp only [hallLittlewoodAlternant_def, mul_sum, ← sum_sub_distrib, mul_smul_comm, ← smul_sub,
      hmon, E]
    refine sum_congr rfl fun w _ ↦ congrArg _ ?_
    ring

private theorem prod_zpow_mul_swap (x : Fin n → L) (a : Fin n → ℤ) (i j : Fin n)
    (w : Perm (Fin n)) :
    ∏ l, x ((w * swap i j) l) ^ a l = ∏ l, x (w l) ^ (a ∘ swap i j) l :=
  Fintype.prod_equiv (swap i j) _ _ fun l ↦ by simp

/-- **The rank one relation.** Let all the `x_i` be nonzero. For a covering pair `i ⋖ j`, the
alternating sums at `a + e_i`, `a + e_j` and at the vectors obtained from them by exchanging the
entries `a_i` and `a_j` of `a` satisfy a linear relation with coefficients `t` and `1`. -/
theorem mul_hallLittlewoodAlternant_add_eq {t : R} {x : Fin n → L} (hx : ∀ i, x i ≠ 0)
    {i j : Fin n} (hij : i ⋖ j) (a : Fin n → ℤ) :
    algebraMap R L t * (hallLittlewoodAlternant t x (a + Pi.single i 1) +
        hallLittlewoodAlternant t x (a ∘ swap i j + Pi.single i 1)) =
      hallLittlewoodAlternant t x (a + Pi.single j 1) +
        hallLittlewoodAlternant t x (a ∘ swap i j + Pi.single j 1) := by
  obtain ⟨Q, hQ, h⟩ := exists_mul_sub_eq_sum (t := t) hx hij
  have key : ∑ w : Perm (Fin n), Perm.sign w • ((∏ l, x (w l) ^ a l) * Q w +
      (∏ l, x (w l) ^ (a ∘ swap i j) l) * Q w) = 0 := by
    refine sum_sign_smul_eq_zero_of_mul_swap _ i j hij.1.ne fun w ↦ ?_
    have hcomp : (a ∘ swap i j) ∘ swap i j = a := by ext l; simp
    simp only [hQ, prod_zpow_mul_swap, hcomp]
    exact add_comm _ _
  simp only [smul_add, sum_add_distrib, ← h] at key
  linear_combination key

/-- **The rank one relation at a fixed point.** Let all the `x_i` be nonzero. For a covering pair
`i ⋖ j` and a vector `a` with `a_i = a_j`, the alternating sum at `a + e_j` is `t` times the one at
`a + e_i`. This is half of the relation `TauCeti.mul_hallLittlewoodAlternant_add_eq`, also in
characteristic two. -/
theorem mul_hallLittlewoodAlternant_add_single_eq_of_apply_eq {t : R} {x : Fin n → L}
    (hx : ∀ i, x i ≠ 0) {i j : Fin n} (hij : i ⋖ j) {a : Fin n → ℤ} (ha : a i = a j) :
    algebraMap R L t * hallLittlewoodAlternant t x (a + Pi.single i 1) =
      hallLittlewoodAlternant t x (a + Pi.single j 1) := by
  obtain ⟨Q, hQ, h⟩ := exists_mul_sub_eq_sum (t := t) hx hij
  rw [← sub_eq_zero, h]
  refine sum_sign_smul_eq_zero_of_mul_swap _ i j hij.1.ne fun w ↦ ?_
  have hcomp : a ∘ swap i j = a := funext fun l ↦ apply_swap_eq_self ha l
  rw [hQ, prod_zpow_mul_swap, hcomp]

/-- **The rank one relation along a string.** Let all the `x_i` and the image of `t` be nonzero, and
let `F a = t ^ (∑_{k < l} a_k) R_a(x)` be the twisted alternating sums. For a covering pair `i ⋖ j`
and `a_i - a_j = d`, the differences of `F` at consecutive points of `a, a + α, …, a + d α`, where
`α = e_j - e_i`, sum to zero with the weights `1, t, …, t ^ (d - 1)`. -/
theorem sum_range_pow_mul_sub_eq_zero_of_eq_zpow_mul_hallLittlewoodAlternant {t : R} {x : Fin n → L}
    (hx : ∀ i, x i ≠ 0) (ht : algebraMap R L t ≠ 0) {i j : Fin n} (hij : i ⋖ j) {a : Fin n → ℤ}
    {d : ℕ} (hd : a i = a j + d) {F : (Fin n → ℤ) → L}
    (hF : ∀ b, F b = algebraMap R L t ^ (∑ p : Fin n × Fin n with p.1 < p.2, b p.1) *
      hallLittlewoodAlternant t x b) :
    ∑ k ∈ range d, algebraMap R L t ^ k *
      (F (a + ((k : ℤ) + 1) • (Pi.single j 1 - Pi.single i 1)) -
        F (a + (k : ℤ) • (Pi.single j 1 - Pi.single i 1))) = 0 := by
  set c := algebraMap R L t
  let H (k : ℤ) : L := hallLittlewoodAlternant t x (a + k • (Pi.single j 1 - Pi.single i 1))
  have hne := hij.1.ne
  have key (k m : ℕ) (hkm : d = k + m + 1) :
      c * (H k + H m) = H (k + 1) + H (m + 1) ∧ (k = m → c * H k = H (k + 1)) := by
    subst hkm
    set b := a + (k : ℤ) • (Pi.single j 1 - Pi.single i 1) - Pi.single i 1 with hb
    have hshift (b : Fin n → ℤ) (k : ℤ) (h : b + Pi.single i 1 =
        a + k • (Pi.single j 1 - Pi.single i 1)) :
        b + Pi.single j 1 = a + (k + 1) • (Pi.single j 1 - Pi.single i 1) := by
      rw [add_smul, one_smul, ← add_assoc, ← h]
      abel
    have h₁ : b + Pi.single i 1 = a + (k : ℤ) • (Pi.single j 1 - Pi.single i 1) :=
      sub_add_cancel _ _
    have h₂ : b ∘ swap i j + Pi.single i 1 =
        a + (m : ℤ) • (Pi.single j 1 - Pi.single i 1) := by
      ext l
      rcases eq_or_ne l i with rfl | hli
      · simp [hb, hne, hne.symm, hd]
        ring
      rcases eq_or_ne l j with rfl | hlj
      · simp [hb, hne, hne.symm, hd]
        ring
      · simp [hb, hli, hlj, swap_apply_of_ne_of_ne]
    constructor
    · have h := mul_hallLittlewoodAlternant_add_eq (t := t) hx hij b
      rwa [hshift _ _ h₁, hshift _ _ h₂, h₁, h₂] at h
    · rintro rfl
      have h := mul_hallLittlewoodAlternant_add_single_eq_of_apply_eq (t := t) hx hij (a := b) (by
        simp [hb, hne, hne.symm, hd]
        ring)
      rwa [hshift _ _ h₁, h₁] at h
  have hterm (k : ℕ) : c ^ k * (F (a + ((k : ℤ) + 1) • (Pi.single j 1 - Pi.single i 1)) -
      F (a + (k : ℤ) • (Pi.single j 1 - Pi.single i 1))) =
      c ^ (∑ p : Fin n × Fin n with p.1 < p.2, a p.1 - 1) * (H (k + 1) - c * H k) := by
    simp only [hF, sum_filter_lt_add_smul_single_sub_single hij, H]
    rw [zpow_sub₀ ht, zpow_sub₀ ht, zpow_sub₀ ht, zpow_add₀ ht, zpow_natCast, zpow_one]
    field_simp
  simp only [hterm, ← mul_sum]
  refine mul_eq_zero_of_right _ (sum_involution (fun k _ ↦ d - 1 - k) (fun k hk ↦ ?_)
    (fun k hk hne ↦ ?_) (fun k hk ↦ ?_) fun k hk ↦ ?_) <;> have hk := mem_range.1 hk
  · linear_combination -(key k (d - 1 - k) (by omega)).1
  · exact fun h ↦ hne (sub_eq_zero.2 ((key k (d - 1 - k) (by omega)).2 h.symm).symm)
  · exact mem_range.2 (by omega)
  · omega

/-- At a decreasing vector `λ` of natural numbers, the alternating sum is the Vandermonde alternant
times `v_λ(t) P_λ(x; t)`, where `v_λ(t)` is the product of the `t`-factorials of the multiplicities
of `λ`. -/
theorem hallLittlewoodAlternant_natCast {t : R} (x : Fin n → L) {lam : Fin n → ℕ}
    (hlam : Antitone lam) :
    hallLittlewoodAlternant t x (fun i ↦ (lam i : ℤ)) =
      aeval x (alternant (Fin n) R fun i ↦ (Fin.rev i).val) *
        (algebraMap R L (∏ b ∈ univ.image lam, qFactorial t #{i | lam i = b}) *
          aeval x (hallLittlewood t lam)) := by
  rw [← Algebra.smul_def, ← map_smul, ← map_mul, prod_qFactorial_smul_hallLittlewood t hlam,
    alternant_mul_symmetrizer, antisymmetrization_apply, map_sum, hallLittlewoodAlternant_def]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [prod_finset_product' _ univ Ioi (by simp)
    (f := fun a b ↦ x (w a) - algebraMap R L t * x (w b))]
  simp [Units.smul_def]

end TauCeti
