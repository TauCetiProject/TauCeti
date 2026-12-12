/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting monic polynomials of a given degree

Over a nontrivial semiring with `q` elements there are `q ^ d` monic polynomials of degree `d`
(`Polynomial.ncard_setOf_monic_natDegree_eq`). Two crude upper bounds follow over a finite
field: at most `q ^ (r - 1)` monic polynomials of degree `r`
vanish at a given point, and at most `r * q ^ (r - 1)` of them are not squarefree.

The values of these polynomials are equidistributed: for `n ≥ 1` the value `g(x)` at a point, and
for `n ≥ 2` the pair of values `(g(x), g(y))` at two points with `y - x` a unit (two distinct
points of a field), takes each possible value equally often, since adding a constant,
respectively an affine polynomial, permutes the monic polynomials of degree `n` and translates
their values.

## Main results

* `Polynomial.ncard_monic_isRoot_le`: at most `Nat.card R ^ (r - 1)` monic polynomials of
  degree `r` over a finite commutative ring vanish at a given point.
* `Polynomial.Monic.exists_eq_mul_self_mul_of_not_squarefree`: a monic polynomial of degree `r`
  over a field that is not squarefree is `g * g * h` with `g`, `h` monic and `1 ≤ deg g ≤ r / 2`.
* `Polynomial.ncard_monic_not_squarefree_le`: at most `r * Nat.card K ^ (r - 1)` monic
  polynomials of degree `r` over a finite field are not squarefree.
* `TauCeti.Polynomial.toFinset_setOf_monic_natDegree_eq_zero`: `1` is the only monic polynomial
  of degree `0`.
* `TauCeti.Polynomial.sum_comp_monic_natDegree_eq_smul_sum`: if translating by polynomials of
  degree `< n` moves a statistic `f` of the monic polynomials of degree `n` over a finite ring
  with `q` elements by every element of a group with `q ^ m` elements, then a sum of a function
  of `f` is `q ^ (n - m)` times the sum over the group.
* `TauCeti.Polynomial.sum_comp_eval_monic_natDegree_eq_smul_sum`,
  `TauCeti.Polynomial.sum_comp_eval_eval_monic_natDegree_eq_smul_sum`: over a finite commutative
  ring with `q` elements, a sum over the monic polynomials `g` of degree `n` of a function of
  `g(x)`, or of `(g(x), g(y))` for `y - x` a unit, is `q ^ (n - 1)`, or `q ^ (n - 2)`, times the
  sum over all values.
* `TauCeti.Polynomial.ncard_monic_eval_ne`: for `n ≥ 1`, the value at a point of a monic
  polynomial of degree `n` over a finite commutative ring avoids a given value for
  `q ^ n - q ^ (n - 1)` of the polynomials.
* `TauCeti.Polynomial.sum_comp_eval_eval_monic_natDegree_one`: in degree `1`, the pair
  `(g(x), g(y))` is `(s, s + (y - x))` for `s` running once through the ring.

## References

* R. Lidl and H. Niederreiter, *Finite Fields* (1983), ch. 3, for the counts of squarefree
  polynomials over a finite field.
-/

public section

namespace Polynomial

/-- A monic polynomial of degree at most `d` is a monic polynomial of some degree in
`Fin (d + 1)`. -/
def boundedMonicEquiv (R : Type*) [Semiring R] (d : ℕ) :
    (Σ n : Fin (d + 1), {p : R[X] // p.Monic ∧ p.natDegree = n.val}) ≃
      {p : R[X] // p.Monic ∧ p.natDegree ≤ d} :=
  let degree (p : {p : R[X] // p.Monic ∧ p.natDegree ≤ d}) : Fin (d + 1) :=
    ⟨p.val.natDegree, Nat.lt_succ_of_le p.property.2⟩
  (Equiv.sigmaCongrRight fun n ↦
    { toFun := fun p ↦
        ⟨⟨p.val, p.property.1, p.property.2.trans_le (Nat.le_of_lt_succ n.isLt)⟩,
          Fin.ext p.property.2⟩
      invFun := fun p ↦ ⟨p.val.val, p.val.property.1, congrArg Fin.val p.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }).trans (Equiv.sigmaFiberEquiv degree)

/-- The forward bounded-degree equivalence preserves the polynomial. -/
@[simp]
theorem coe_boundedMonicEquiv_apply {R : Type*} [Semiring R] {d : ℕ}
    (p : Σ n : Fin (d + 1), {p : R[X] // p.Monic ∧ p.natDegree = n.val}) :
    (boundedMonicEquiv R d p).val = p.2.val := by
  rfl

/-- The inverse bounded-degree equivalence records the degree. -/
@[simp]
theorem boundedMonicEquiv_symm_apply_degree {R : Type*} [Semiring R] {d : ℕ}
    (p : {p : R[X] // p.Monic ∧ p.natDegree ≤ d}) :
    ((boundedMonicEquiv R d).symm p).1.val = p.val.natDegree := by
  rfl

/-- The inverse bounded-degree equivalence preserves the polynomial. -/
@[simp]
theorem coe_boundedMonicEquiv_symm_apply {R : Type*} [Semiring R] {d : ℕ}
    (p : {p : R[X] // p.Monic ∧ p.natDegree ≤ d}) :
    ((boundedMonicEquiv R d).symm p).2.val = p.val := by
  rfl

/-- A monic polynomial of degree at most `d` has a unique degree deficit. -/
def monicWithDegreeDeficitEquiv (R : Type*) [Semiring R] (d : ℕ) :
    {t : ℕ × {p : R[X] // p.Monic} // t.1 + t.2.val.natDegree = d} ≃
      {p : R[X] // p.Monic ∧ p.natDegree ≤ d} where
  toFun t := ⟨t.val.2, t.val.2.property, by have := t.property; omega⟩
  invFun p := ⟨(d - p.val.natDegree, ⟨p.val, p.property.1⟩), Nat.sub_add_cancel p.property.2⟩
  left_inv t := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact Nat.sub_eq_of_eq_add t.property.symm
  right_inv p := Subtype.ext rfl

/-- Dropping the degree deficit preserves the polynomial. -/
@[simp]
theorem coe_monicWithDegreeDeficitEquiv_apply {R : Type*} [Semiring R] {d : ℕ}
    (t : {t : ℕ × {p : R[X] // p.Monic} // t.1 + t.2.val.natDegree = d}) :
    (monicWithDegreeDeficitEquiv R d t).val = t.val.2.val := by
  rfl

/-- The inverse comparison recovers the degree deficit by subtraction. -/
@[simp]
theorem monicWithDegreeDeficitEquiv_symm_apply_fst {R : Type*} [Semiring R] {d : ℕ}
    (p : {p : R[X] // p.Monic ∧ p.natDegree ≤ d}) :
    ((monicWithDegreeDeficitEquiv R d).symm p).val.1 = d - p.val.natDegree := by
  rfl

/-- The inverse comparison leaves the underlying polynomial unchanged. -/
@[simp]
theorem coe_monicWithDegreeDeficitEquiv_symm_apply_snd {R : Type*} [Semiring R] {d : ℕ}
    (p : {p : R[X] // p.Monic ∧ p.natDegree ≤ d}) :
    ((monicWithDegreeDeficitEquiv R d).symm p).val.2.val = p.val := by
  rfl

/-- At most `q ^ (r - 1)` monic polynomials of degree `r` over a finite commutative ring with `q`
elements vanish at a given point `a`: each is `X - C a` times a monic polynomial of degree
`r - 1`. -/
theorem ncard_monic_isRoot_le {R : Type*} [CommRing R] [Finite R] (a : R) (r : ℕ) :
    {f : R[X] | f.Monic ∧ f.natDegree = r ∧ f.IsRoot a}.ncard ≤ Nat.card R ^ (r - 1) := by
  cases subsingleton_or_nontrivial R
  · rw [Nat.card_unique, one_pow]
    exact Set.ncard_le_one_of_subsingleton _
  have hsub : {f : R[X] | f.Monic ∧ f.natDegree = r ∧ f.IsRoot a} ⊆
      ((X - C a) * ·) '' {g : R[X] | g.Monic ∧ g.natDegree = r - 1} := by
    rintro f ⟨hf, hr, ha⟩
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr ha
    have hg : g.Monic := (monic_X_sub_C a).of_mul_monic_left hf
    rw [(monic_X_sub_C a).natDegree_mul hg, natDegree_X_sub_C] at hr
    exact ⟨g, ⟨hg, by omega⟩, rfl⟩
  calc _ ≤ _ := Set.ncard_le_ncard hsub ((finite_setOf_monic_natDegree_eq _ _).image _)
    _ ≤ _ := Set.ncard_image_le (finite_setOf_monic_natDegree_eq _ _)
    _ = _ := ncard_setOf_monic_natDegree_eq _ _

section Field

variable {K : Type*} [Field K]

/-- A monic polynomial of degree `r` over a field that is not squarefree is `g * g * h` with `g`,
`h` monic, `1 ≤ deg g = d ≤ r / 2` and `deg h = r - 2 * d`. -/
theorem Monic.exists_eq_mul_self_mul_of_not_squarefree {r : ℕ} {f : K[X]} (hf : f.Monic)
    (hr : f.natDegree = r) (hsq : ¬Squarefree f) : ∃ d ∈ Finset.Icc 1 (r / 2), ∃ g h : K[X],
      (g.Monic ∧ g.natDegree = d) ∧ (h.Monic ∧ h.natDegree = r - 2 * d) ∧ g * g * h = f := by
  classical
  simp only [Squarefree, not_forall] at hsq
  obtain ⟨x, hxx, hx⟩ := hsq
  have hpos := natDegree_pos_of_not_isUnit_of_dvd_monic hf hx ((dvd_mul_right x x).trans hxx)
  have hg : (normalize x).Monic := monic_normalize (by rintro rfl; simp at hpos)
  obtain ⟨h, hfh⟩ := (mul_dvd_mul (normalize_dvd_iff.mpr dvd_rfl)
    (normalize_dvd_iff.mpr dvd_rfl)).trans hxx
  have hh : h.Monic := (hg.mul hg).of_mul_monic_left (hfh ▸ hf)
  rw [hfh, (hg.mul hg).natDegree_mul hh, hg.natDegree_mul hg, natDegree_normalize] at hr
  exact ⟨x.natDegree, Finset.mem_Icc.mpr ⟨hpos, by omega⟩, normalize x, h,
    ⟨hg, natDegree_normalize⟩, ⟨hh, by omega⟩, hfh.symm⟩

/-- At most `r * q ^ (r - 1)` monic polynomials of degree `r` over a finite field with `q`
elements are not squarefree. (The proof gives `⌊r / 2⌋ * q ^ (r - 1)`.) -/
theorem ncard_monic_not_squarefree_le [Finite K] (r : ℕ) :
    {f : K[X] | f.Monic ∧ f.natDegree = r ∧ ¬Squarefree f}.ncard ≤ r * Nat.card K ^ (r - 1) := by
  set S : ℕ → Set K[X] := fun d ↦ {g : K[X] | g.Monic ∧ g.natDegree = d}
  set T : Finset.Icc 1 (r / 2) → Set K[X] :=
    fun d ↦ Set.image2 (fun g h ↦ g * g * h) (S d) (S (r - 2 * d))
  have hsub : {f : K[X] | f.Monic ∧ f.natDegree = r ∧ ¬Squarefree f} ⊆ ⋃ d, T d := by
    rintro f ⟨hf, hr, hsq⟩
    obtain ⟨d, hd, g, h, hg, hh, rfl⟩ := hf.exists_eq_mul_self_mul_of_not_squarefree hr hsq
    exact Set.mem_iUnion.mpr ⟨⟨d, hd⟩, g, hg, h, hh, rfl⟩
  have hT (d : Finset.Icc 1 (r / 2)) : (T d).ncard ≤ Nat.card K ^ (r - 1) := by
    have hd := Finset.mem_Icc.mp d.property
    calc (T d).ncard ≤ (S d).ncard * (S (r - 2 * d)).ncard :=
          Set.ncard_image2_le (finite_setOf_monic_natDegree_eq _ _)
            (finite_setOf_monic_natDegree_eq _ _)
      _ = Nat.card K ^ ((d : ℕ) + (r - 2 * d)) := by
          rw [ncard_setOf_monic_natDegree_eq, ncard_setOf_monic_natDegree_eq, pow_add]
      _ ≤ Nat.card K ^ (r - 1) := Nat.pow_le_pow_right Nat.card_pos (by omega)
  calc _ ≤ (⋃ d, T d).ncard := Set.ncard_le_ncard hsub
          (Set.finite_iUnion fun d ↦ (finite_setOf_monic_natDegree_eq _ _).image2 _
            (finite_setOf_monic_natDegree_eq _ _))
    _ ≤ ∑ d, (T d).ncard := Set.ncard_iUnion_le_of_fintype T
    _ ≤ ∑ _d : Finset.Icc 1 (r / 2), Nat.card K ^ (r - 1) := Finset.sum_le_sum fun d _ ↦ hT d
    _ ≤ r * Nat.card K ^ (r - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by omega)

end Field

end Polynomial

/-! ### Equidistribution of values -/

open Finset Polynomial

namespace TauCeti.Polynomial

/-- The only monic polynomial of degree `0` is `1`. -/
theorem toFinset_setOf_monic_natDegree_eq_zero (R : Type*) [Semiring R] [Finite R] :
    (finite_setOf_monic_natDegree_eq R 0).toFinset = {1} := by
  ext g
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_singleton]
  exact ⟨fun h ↦ h.1.natDegree_eq_zero.1 h.2, by rintro rfl; simp⟩

section Ring

variable {R : Type*} [Ring R] [Nontrivial R] [Fintype R]

/-- Let `f` map the monic polynomials of degree `n` to a group `β` with `q ^ m` elements, and
suppose that translating by `ℓ b`, of degree `< n`, moves the values of `f` by `b`. Then every
fibre of `f` has `q ^ (n - m)` elements, so a sum over the monic polynomials of a function of `f`
is `q ^ (n - m)` times the sum over `β`. -/
theorem sum_comp_monic_natDegree_eq_smul_sum {β M : Type*} [Fintype β] [AddCommGroup β]
    [AddCommMonoid M] {n m : ℕ} (hm : Fintype.card β = Fintype.card R ^ m)
    (hmn : m ≤ n) (f : R[X] → β) (ℓ : β → R[X]) (hℓ : ∀ b, (ℓ b).degree < n)
    (hf : ∀ b g, f (g + ℓ b) = f g + b) (hℓneg : ∀ b, ℓ (-b) = -ℓ b) (φ : β → M) :
    ∑ g ∈ (finite_setOf_monic_natDegree_eq R n).toFinset, φ (f g) =
      Fintype.card R ^ (n - m) • ∑ b, φ b := by
  classical
  set S := (finite_setOf_monic_natDegree_eq R n).toFinset
  have hS (b : β) (g : R[X]) (hg : g ∈ S) : g + ℓ b ∈ S := by
    rw [Set.Finite.mem_toFinset] at hg ⊢
    have hdeg : (ℓ b).degree < g.degree := by
      rw [degree_eq_natDegree hg.1.ne_zero, hg.2]
      exact hℓ b
    exact ⟨hg.1.add_of_left hdeg, by rw [natDegree_add_eq_left_of_degree_lt hdeg, hg.2]⟩
  -- Translation by `ℓ b` maps the fibre over `0` onto the fibre over `b`.
  have hfib (b : β) : #{g ∈ S | f g = b} = #{g ∈ S | f g = 0} := by
    refine card_nbij' (· + ℓ (-b)) (· + ℓ b) (fun g hg ↦ ?_) (fun g hg ↦ ?_)
      (fun g _ ↦ by simp [hℓneg]) (fun g _ ↦ by simp [hℓneg])
    · rw [coe_filter] at hg ⊢
      exact ⟨hS _ _ hg.1, by rw [hf, hg.2, add_neg_cancel]⟩
    · rw [coe_filter] at hg ⊢
      exact ⟨hS _ _ hg.1, by rw [hf, hg.2, zero_add]⟩
  -- The `q ^ m` fibres, all of the same size, make up the `q ^ n` monic polynomials.
  have hcard : #S = Fintype.card R ^ n := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_setOf_monic_natDegree_eq R n),
      ncard_setOf_monic_natDegree_eq, Nat.card_eq_fintype_card]
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ ↦ mem_univ _,
    sum_congr rfl fun b _ ↦ hfib b, sum_const, card_univ, hm, smul_eq_mul,
    ← Nat.sub_add_cancel hmn, pow_add, mul_comm] at hcard
  have hk := Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos m) hcard
  rw [← sum_fiberwise S f (fun g ↦ φ (f g)), smul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sum_congr rfl fun g hg ↦ by rw [(mem_filter.1 hg).2], sum_const, hfib, hk]

end Ring

variable {R : Type*} [CommRing R] [Nontrivial R] [Fintype R]

/-- **Equidistribution of the value at a point.** For `n ≥ 1`, as `g` runs over the `q ^ n` monic
polynomials of degree `n` over a finite commutative ring with `q` elements, the value `g(x)` takes
every value exactly `q ^ (n - 1)` times. -/
theorem sum_comp_eval_monic_natDegree_eq_smul_sum {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 1 ≤ n) (x : R) (φ : R → M) :
    ∑ g ∈ (finite_setOf_monic_natDegree_eq R n).toFinset, φ (g.eval x) =
      Fintype.card R ^ (n - 1) • ∑ s, φ s := by
  exact sum_comp_monic_natDegree_eq_smul_sum (pow_one _).symm hn _ C
    (fun b ↦ degree_C_le.trans_lt (by exact_mod_cast hn)) (fun b g ↦ by simp) (by simp) φ

/-- **Monic polynomials avoiding a value.** For `n ≥ 1`, the value `g(x)` of a monic polynomial
`g` of degree `n` over a finite commutative ring with `q` elements differs from a given `w` for
`q ^ n - q ^ (n - 1)` of the `q ^ n` polynomials. -/
theorem ncard_monic_eval_ne {n : ℕ} (hn : 1 ≤ n) (x w : R) :
    {g : R[X] | g.Monic ∧ g.natDegree = n ∧ g.eval x ≠ w}.ncard =
      Fintype.card R ^ n - Fintype.card R ^ (n - 1) := by
  classical
  have hset : {g : R[X] | g.Monic ∧ g.natDegree = n ∧ g.eval x ≠ w} =
      ↑((finite_setOf_monic_natDegree_eq R n).toFinset.filter fun g ↦ g.eval x ≠ w) := by
    ext g
    simp [and_assoc]
  rw [hset, Set.ncard_coe_finset, card_filter,
    sum_comp_eval_monic_natDegree_eq_smul_sum hn x (fun s ↦ if s ≠ w then 1 else 0)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [sum_ite, filter_ne', card_univ, pow_succ, Nat.mul_sub_one]

/-- **The values of a monic linear polynomial at two points.** A monic polynomial `g` of degree `1`
satisfies `g(y) = g(x) + (y - x)`, and its value at `x` runs once through `R`. -/
theorem sum_comp_eval_eval_monic_natDegree_one {M : Type*} [AddCommMonoid M] (x y : R)
    (φ : R → R → M) :
    ∑ g ∈ (finite_setOf_monic_natDegree_eq R 1).toFinset, φ (g.eval x) (g.eval y) =
      ∑ s, φ s (s + (y - x)) := by
  refine (sum_congr rfl fun g hg ↦ ?_).trans
    ((sum_comp_eval_monic_natDegree_eq_smul_sum le_rfl x fun s ↦ φ s (s + (y - x))).trans
      (by simp))
  obtain ⟨hm, hd⟩ := (Set.Finite.mem_toFinset _).1 hg
  congr 1
  rw [hm.eq_X_add_C hd]
  simp only [eval_add, eval_X, eval_C]
  ring

/-- **Equidistribution of the values at two points.** For `n ≥ 2` and `x, y` with `y - x` a unit,
as `g` runs over the `q ^ n` monic polynomials of degree `n` over a finite commutative ring with
`q` elements, the pair `(g(x), g(y))` takes every value exactly `q ^ (n - 2)` times. -/
theorem sum_comp_eval_eval_monic_natDegree_eq_smul_sum {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 2 ≤ n) {x y : R} (hxy : IsUnit (y - x)) (φ : R → R → M) :
    ∑ g ∈ (finite_setOf_monic_natDegree_eq R n).toFinset, φ (g.eval x) (g.eval y) =
      Fintype.card R ^ (n - 2) • ∑ s, ∑ t, φ s t := by
  -- The affine polynomial taking the values `s` at `x` and `t` at `y`.
  let ℓ : R × R → R[X] := fun b ↦ C b.1 + C (↑hxy.unit⁻¹ * (b.2 - b.1)) * (X - C x)
  have hℓ (b : R × R) : (ℓ b).degree < n := by
    have hb : (ℓ b).natDegree ≤ 1 := by
      dsimp only [ℓ]
      compute_degree!
    exact (degree_le_of_natDegree_le hb).trans_lt (by exact_mod_cast hn)
  let f : R[X] → R × R := fun g ↦ (g.eval x, g.eval y)
  have hf : ∀ b g, f (g + ℓ b) = f g + b := by
    intro b g
    ext
    · simp [f, ℓ]
    · simp only [f, ℓ, eval_add, eval_C, eval_mul, eval_sub, eval_X, Prod.snd_add]
      rw [mul_right_comm, hxy.val_inv_mul, one_mul, add_sub_cancel]
  have hneg : ∀ b, ℓ (-b) = -ℓ b := by
    intro b
    simp only [ℓ, Prod.fst_neg, Prod.snd_neg, map_neg]
    rw [neg_sub_neg, ← neg_sub b.2 b.1, mul_neg, map_neg]
    ring
  have h := sum_comp_monic_natDegree_eq_smul_sum (by simp [sq]) hn f ℓ hℓ hf hneg
    fun b ↦ φ b.1 b.2
  rwa [Fintype.sum_prod_type] at h

end TauCeti.Polynomial
