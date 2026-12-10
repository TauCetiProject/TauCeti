/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Factorial.BigOperators
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Pólya's theorem on polynomials with small values

A nonzero integer polynomial `g` of degree `k` cannot be small at many integers: at some point of
any set of `k + 1` integers, `|g(d)| ≥ k!/2ᵏ` (Pólya's lemma). As a consequence, an integer
polynomial `f` of degree `n ≥ 1` that takes at `n` distinct integers nonzero values with
`|f(aᵢ)| < m!/2ᵐ`, `m = ⌈n/2⌉`, is irreducible over `ℚ` (Pólya's theorem): a factor of degree
`k ≥ m` would divide these values and contradict Pólya's lemma.

The lemma comes from Lagrange interpolation. The leading coefficient of `g` is the integer
`∑ᵢ g(dᵢ)/∏_{j≠i}(dᵢ - dⱼ)`, of absolute value at least `1`, and for `k + 1` distinct integers the
weights satisfy `∑ᵢ 1/∏_{j≠i}|dᵢ - dⱼ| ≤ 2ᵏ/k!`, with equality for consecutive integers: if `dᵢ`
has `r` nodes below it, then `∏_{j≠i}|dᵢ - dⱼ| ≥ r!(k - r)!`, and `∑_r 1/(r!(k - r)!) = 2ᵏ/k!`.

## Main statements

* `TauCeti.sum_inv_prod_natAbs_sub_le`: the bound `2ᵏ/k!` on the Lagrange weights of `k + 1`
  distinct integers.
* `TauCeti.exists_factorial_div_two_pow_le_abs_eval`: Pólya's lemma.
* `TauCeti.exists_factorial_div_two_pow_le_abs_eval_of_dvd`: the same lower bound for the values
  of a multiple `f` of `g`, at the points where `f` does not vanish.
* `TauCeti.irreducible_of_abs_eval_lt`: Pólya's theorem.

## References

* V. V. Prasolov, *Polynomials*, Springer, 2004, Theorem 2.2.8 and the lemma in its proof, p. 58.
* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Springer, 1976, Part VIII,
  Problem 118, p. 132.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- Distinct integers on one side of `i` have distinct positive distances to `i`, so their product
is at least the factorial of their number. -/
private theorem factorial_card_le_prod_natAbs_sub {t : Finset ℤ} {i : ℤ}
    (ht : (∀ j ∈ t, j < i) ∨ ∀ j ∈ t, i < j) :
    (#t).factorial ≤ ∏ j ∈ t, (i - j).natAbs := by
  have hinj : Set.InjOn (fun j ↦ (i - j).natAbs) t := by
    intro a ha b hb hab
    simp only at hab
    rcases ht with h | h <;> have := h a ha <;> have := h b hb <;> omega
  have hprod := prod_image (f := fun x : ℕ ↦ x) hinj
  rw [← card_image_of_injOn hinj, ← hprod]
  refine factorial_card_le_prod_id fun h0 ↦ ?_
  obtain ⟨j, hj, hj0⟩ := mem_image.1 h0
  rcases ht with h | h <;> have := h j hj <;> omega

/-- If `i ∈ s` has `r` points of `s` below it and `k` other points in all, the product of its
distances to the other points is at least `r! (k - r)!`. -/
private theorem factorial_mul_factorial_le_prod_natAbs_sub {s : Finset ℤ} {k : ℕ}
    (hs : #s = k + 1) {i : ℤ} (hi : i ∈ s) :
    (#(s.filter (· < i))).factorial * (k - #(s.filter (· < i))).factorial ≤
      ∏ j ∈ s.erase i, (i - j).natAbs := by
  classical
  rw [← prod_filter_mul_prod_filter_not (s.erase i) (· < i)]
  have hlow : (s.erase i).filter (· < i) = s.filter (· < i) := by
    ext j
    simp only [mem_filter, mem_erase]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
  have hhigh : #((s.erase i).filter (¬ · < i)) = k - #(s.filter (· < i)) := by
    have := card_filter_add_card_filter_not (s := s.erase i) (· < i)
    rw [card_erase_of_mem hi, hs, hlow] at this
    omega
  refine Nat.mul_le_mul ?_ ?_
  · rw [← hlow]
    exact factorial_card_le_prod_natAbs_sub (Or.inl fun j hj ↦ (mem_filter.1 hj).2)
  · rw [← hhigh]
    refine factorial_card_le_prod_natAbs_sub (Or.inr fun j hj ↦ ?_)
    obtain ⟨hj, hji⟩ := mem_filter.1 hj
    exact lt_of_le_of_ne (not_lt.1 hji) (mem_erase.1 hj).1.symm

/-- The Lagrange weights of `k + 1` distinct integers `dᵢ` satisfy
`∑ᵢ 1/∏_{j≠i}|dᵢ - dⱼ| ≤ 2ᵏ/k!`. -/
theorem sum_inv_prod_natAbs_sub_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s : Finset ℤ} {k : ℕ} (hs : #s = k + 1) :
    ∑ i ∈ s, ((∏ j ∈ s.erase i, (i - j).natAbs : ℕ) : K)⁻¹ ≤ 2 ^ k / k.factorial := by
  classical
  -- the rank `r i` of `i ∈ s` is the number of points of `s` below `i`; it is a bijection from
  -- `s` onto `{0, …, k}`, and bounds the weight of `i` by `1 / (r! (k - r)!)`
  set r : ℤ → ℕ := fun i ↦ #(s.filter (· < i))
  have hr_lt (i : ℤ) (hi : i ∈ s) : r i < k + 1 :=
    hs ▸ card_lt_card (filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩)
  have hr_strict {i i' : ℤ} (hi : i ∈ s) (h : i < i') : r i < r i' := by
    refine card_lt_card ((ssubset_iff_of_subset fun j hj ↦ ?_).2 ⟨i, ?_, ?_⟩)
    · exact mem_filter.2 ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.trans h⟩
    · exact mem_filter.2 ⟨hi, h⟩
    · exact fun hi' ↦ lt_irrefl i (mem_filter.1 hi').2
  have hinj : Set.InjOn r s := by
    intro i hi i' hi' h
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exact absurd h (hr_strict hi hlt).ne
    · exact heq
    · exact absurd h (hr_strict hi' hgt).ne'
  have himage : s.image r = range (k + 1) := by
    refine eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      exact mem_range.2 (hr_lt i hi)
    · rw [card_image_of_injOn hinj, hs, card_range]
  calc ∑ i ∈ s, ((∏ j ∈ s.erase i, (i - j).natAbs : ℕ) : K)⁻¹
      ≤ ∑ i ∈ s, (((r i).factorial * (k - r i).factorial : ℕ) : K)⁻¹ :=
        sum_le_sum fun i hi ↦ inv_anti₀ (by positivity)
          (by exact_mod_cast factorial_mul_factorial_le_prod_natAbs_sub hs hi)
    _ = ∑ a ∈ range (k + 1), ((a.factorial * (k - a).factorial : ℕ) : K)⁻¹ := by
        rw [← himage, sum_image hinj]
    _ = ∑ a ∈ range (k + 1), (k.choose a : K) / k.factorial := by
        refine sum_congr rfl fun a ha ↦ ?_
        rw [Nat.cast_choose K (Nat.lt_succ_iff.1 (mem_range.1 ha))]
        push_cast
        field_simp
    _ = 2 ^ k / k.factorial := by
        rw [← Finset.sum_div]
        exact_mod_cast congrArg (fun n : ℕ ↦ (n : K) / k.factorial) (Nat.sum_range_choose k)

/-- **Pólya's lemma** (Prasolov, Lemma in the proof of Theorem 2.2.8, p. 58): a nonzero integer
polynomial of degree `k` takes, at some point of any set of `k + 1` integers, a value of absolute
value at least `k!/2ᵏ`. -/
theorem exists_factorial_div_two_pow_le_abs_eval {g : ℤ[X]} (hg : g ≠ 0) {s : Finset ℤ}
    (hs : #s = g.natDegree + 1) :
    ∃ d ∈ s, (g.natDegree.factorial : ℚ) / 2 ^ g.natDegree ≤ |((g.eval d : ℤ) : ℚ)| := by
  set k := g.natDegree
  by_contra! h
  set P := g.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  -- the leading coefficient of `g` by Lagrange interpolation at the points of `s`
  have hlc := Lagrange.leadingCoeff_eq_sum (v := ((↑) : ℤ → ℚ)) Int.cast_injective.injOn
    (P := P) (by rw [degree_map_eq_of_injective hinj, degree_eq_natDegree hg, hs]; norm_cast)
  have hlc1 : 1 ≤ |P.leadingCoeff| := by
    rw [leadingCoeff_map_of_injective hinj, eq_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hg)
  have hpos (i : ℤ) : (0 : ℚ) < ∏ j ∈ s.erase i, (i - j).natAbs := by
    refine Nat.cast_pos.2 (prod_pos fun j hj ↦ ?_)
    have := (mem_erase.1 hj).1
    omega
  have hterm (i : ℤ) : |P.eval (i : ℚ) / ∏ j ∈ s.erase i, ((i : ℚ) - j)| =
      |((g.eval i : ℤ) : ℚ)| * ((∏ j ∈ s.erase i, (i - j).natAbs : ℕ) : ℚ)⁻¹ := by
    rw [abs_div, abs_prod, div_eq_mul_inv, eval_intCast_map, eq_intCast]
    push_cast
    simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  have hlt : |P.leadingCoeff| < 1 := by
    rw [hlc]
    calc |∑ i ∈ s, P.eval (i : ℚ) / ∏ j ∈ s.erase i, ((i : ℚ) - j)|
        ≤ ∑ i ∈ s, |P.eval (i : ℚ) / ∏ j ∈ s.erase i, ((i : ℚ) - j)| := abs_sum_le_sum_abs _ _
      _ < ∑ i ∈ s, (k.factorial : ℚ) / 2 ^ k *
            ((∏ j ∈ s.erase i, (i - j).natAbs : ℕ) : ℚ)⁻¹ := by
          refine sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun i hi ↦ ?_
          rw [hterm]
          exact mul_lt_mul_of_pos_right (h i hi) (inv_pos.2 (hpos i))
      _ ≤ (k.factorial : ℚ) / 2 ^ k * (2 ^ k / k.factorial) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inv_prod_natAbs_sub_le hs) (by positivity)
      _ = 1 := by field_simp
  exact absurd hlc1 (not_le.2 hlt)

/-- Pólya's lower bound passes to multiples: if `g ≠ 0` of degree `k` divides `f`, and `f` does
not vanish on a set of more than `k` integers, then `|f(d)| ≥ k!/2ᵏ` at some point `d` of the
set. -/
theorem exists_factorial_div_two_pow_le_abs_eval_of_dvd {f g : ℤ[X]} (hgf : g ∣ f) (hg : g ≠ 0)
    {s : Finset ℤ} (hs : g.natDegree < #s) (hf : ∀ b ∈ s, f.eval b ≠ 0) :
    ∃ d ∈ s, (g.natDegree.factorial : ℚ) / 2 ^ g.natDegree ≤ |((f.eval d : ℤ) : ℚ)| := by
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hs)
  obtain ⟨d, hd, hle⟩ := exists_factorial_div_two_pow_le_abs_eval hg ht
  refine ⟨d, hts hd, hle.trans ?_⟩
  rw [← Int.cast_abs, ← Int.cast_abs, Int.cast_le]
  exact Int.le_of_dvd (abs_pos.2 (hf d (hts hd))) ((abs_dvd_abs _ _).2 (eval_dvd hgf))

/-- **Pólya's theorem** (Prasolov, Theorem 2.2.8, p. 58; Pólya–Szegő, Part VIII, Problem 118,
p. 132): an integer polynomial of degree `n ≥ 1` whose values at `n` distinct integers are nonzero
and smaller in absolute value than `m!/2ᵐ`, `m = ⌈n/2⌉`, is irreducible over `ℚ`. -/
theorem irreducible_of_abs_eval_lt {f : ℤ[X]} (hn : 0 < f.natDegree) {s : Finset ℤ}
    (hs : #s = f.natDegree) (hs0 : ∀ b ∈ s, f.eval b ≠ 0)
    (hsm : ∀ b ∈ s, |((f.eval b : ℤ) : ℚ)| <
      (((f.natDegree + 1) / 2).factorial : ℚ) / 2 ^ ((f.natDegree + 1) / 2)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hn
  -- reduce to the primitive part, which is irreducible over `ℤ` by the size of its factors
  rw [eq_C_content_mul_primPart f, Polynomial.map_mul, map_C,
    irreducible_isUnit_mul (isUnit_C.2 (by simpa using content_eq_zero_iff.not.2 hf0)),
    ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast (isPrimitive_primPart f)]
  refine irreducible_iff.2 ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_primPart] at this
    omega
  by_contra! hu
  have hprim := isPrimitive_primPart f
  have ha := (isPrimitive_of_dvd hprim (Dvd.intro b hab.symm)).natDegree_pos_of_not_isUnit hu.1
  have hb := (isPrimitive_of_dvd hprim (Dvd.intro_left a hab.symm)).natDegree_pos_of_not_isUnit hu.2
  have hab0 : a * b ≠ 0 := hab ▸ (primPart_ne_zero f)
  have hdeg : a.natDegree + b.natDegree = f.natDegree := by
    rw [← natDegree_mul (left_ne_zero_of_mul hab0) (right_ne_zero_of_mul hab0), ← hab,
      natDegree_primPart]
  -- the factor `c` of larger degree `k ≥ ⌈n/2⌉` contradicts Pólya's lemma at the points of `s`
  obtain ⟨c, hcf, hc0, hk, hkn⟩ : ∃ c : ℤ[X], c ∣ f ∧ c ≠ 0 ∧
      (f.natDegree + 1) / 2 ≤ c.natDegree ∧ c.natDegree < f.natDegree := by
    have hdvd : f.primPart ∣ f := ⟨C f.content, by rw [mul_comm]; exact eq_C_content_mul_primPart f⟩
    rcases le_total b.natDegree a.natDegree with hle | hle
    · exact ⟨a, (Dvd.intro b hab.symm).trans hdvd, left_ne_zero_of_mul hab0, by omega, by omega⟩
    · exact ⟨b, (Dvd.intro_left a hab.symm).trans hdvd, right_ne_zero_of_mul hab0, by omega,
        by omega⟩
  obtain ⟨d, hd, hle⟩ := exists_factorial_div_two_pow_le_abs_eval_of_dvd hcf hc0 (hs ▸ hkn) hs0
  -- `m!/2ᵐ ≤ k!/2ᵏ` for `1 ≤ m ≤ k`, since `m! 2^(k - m) ≤ m! (m + 1)^(k - m) ≤ k!`
  set m := (f.natDegree + 1) / 2
  have hmono : (m.factorial : ℚ) / 2 ^ m ≤ c.natDegree.factorial / 2 ^ c.natDegree := by
    have hfac : m.factorial * 2 ^ (c.natDegree - m) ≤ c.natDegree.factorial := by
      refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ m + 1 by omega) _)) ?_
      simpa [Nat.add_sub_cancel' hk] using Nat.factorial_mul_pow_le_factorial (m := m)
        (n := c.natDegree - m)
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← Nat.add_sub_cancel' hk, pow_add]
    calc (m.factorial : ℚ) * (2 ^ m * 2 ^ (c.natDegree - m))
        = (m.factorial * 2 ^ (c.natDegree - m) : ℕ) * 2 ^ m := by push_cast; ring
      _ ≤ (m + (c.natDegree - m)).factorial * 2 ^ m := by
        rw [Nat.add_sub_cancel' hk]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfac) (by positivity)
  exact absurd (hmono.trans hle) (not_le.2 (hsm d hd))

end TauCeti
