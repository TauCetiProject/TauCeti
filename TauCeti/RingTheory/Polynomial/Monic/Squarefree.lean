/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Algebra.Squarefree

/-!
# Counting squarefree monic polynomials over a finite field

Over a finite field `𝔽_q` the number `s_n` of monic squarefree polynomials of degree `n` is
`s₀ = 1`, `s₁ = q` and `s_n = q ^ n - q ^ (n - 1)` for `n ≥ 2`. This is the count behind the
proportion `1 - 1/q` of squarefree polynomials among monic ones, and it is what turns
squarefreeness conditions on binary forms over finite fields (nonvanishing discriminants) into
explicit counts.

The count is classical (M. Rosen, *Number Theory in Function Fields*, Chapter 2; it is
also recalled in Ellenberg, Venkatesh and Westerland, *Homological stability for Hurwitz spaces
and the Cohen–Lenstra conjecture over function fields*, §8.7). The argument here avoids
generating functions: every monic `g` factors uniquely as `g = e ^ 2 * d` with `e` monic and `d`
monic squarefree. Sorting the `q ^ n` monic polynomials of degree `n`
(`Polynomial.ncard_setOf_monic_natDegree_eq`) by the degree `j` of `e`
gives `q ^ n = ∑_{0 ≤ j ≤ n/2} q ^ j * s_{n - 2j}`. Subtracting `q` times the same identity in
degree `n - 2` isolates `s_n` without solving the recursion. The existence of the factorization is
Mathlib's `exists_sq_mul_squarefree`, normalized to monic factors; its uniqueness is
`Squarefree.associated_of_associated_sq_mul`.

## Main definitions

* `Polynomial.monicSquarefreePolysOfDegree R n`: the monic squarefree polynomials of degree `n`.
* `Polynomial.squarefreePolysOfDegree R n`: the squarefree polynomials of degree `n`, monic or not.
* `Polynomial.sqMulSquarefreeEquiv n`: the monic polynomials of degree `n` as the products
  `e ^ 2 * d` with `e` monic of degree `j ≤ n / 2` and `d` monic squarefree of degree `n - 2 * j`.
* `TauCeti.Polynomial.squarefreeEquivUnitsProdMonic p`: over a field, the squarefree polynomials
  whose degree satisfies `p` as the products `C u * h` with `u` a unit and `h` monic squarefree.

## Main results

* `Polynomial.Monic.exists_sq_mul_squarefree`, `Polynomial.Monic.eq_of_sq_mul_eq_sq_mul`: over a
  domain whose polynomial ring has unique factorization, a monic polynomial is `e ^ 2 * d` with
  `e` monic and `d` monic squarefree, and `e`, `d` are unique.
* `Polynomial.monicSquarefreePolysOfDegree_zero`, `Polynomial.monicSquarefreePolysOfDegree_one`:
  in degree zero only `1` is monic squarefree, and over a domain every monic linear polynomial is
  squarefree.
* `TauCeti.Polynomial.sum_monic_natDegree_eq_sum_mul_sum_squarefree`: over a finite field, for a
  multiplicative weight `w`, the sum of `w` over the monic polynomials of degree `n` is
  `∑_{j ≤ n/2} (∑_{deg e = j} w(e) ^ 2) (∑_{deg d = n - 2j} w(d))`, with `d` monic squarefree.
* `Polynomial.sum_pow_mul_ncard_monicSquarefreePolysOfDegree`: over a finite field,
  `∑_{j ≤ n/2} q ^ j * s_{n - 2j} = q ^ n`, the case `w = 1`.
* `Polynomial.ncard_monicSquarefreePolysOfDegree`: over a finite field,
  `s_n = q ^ n - q ^ (n - 1)` for `n ≥ 2`; `Polynomial.ncard_monicSquarefreePolysOfDegree_one`
  gives `s₁ = q`, and more generally `#R` over any domain `R`.
* `Polynomial.ncard_squarefreePolysOfDegree`: over a finite field there are `(q - 1) s_n`
  squarefree polynomials of degree `n`, monic or not; over any field
  `Polynomial.C_mul_mem_squarefreePolysOfDegree_iff` says that nonzero constants act on them.
* `Polynomial.ncard_setOf_squarefree_natDegree_eq_or_eq_sub_one`: over a finite field there are
  `(q - 1)(s_n + s_(n-1))` squarefree polynomials of degree `n` or `n - 1`, for `n ≥ 1`, and
  `Polynomial.ncard_setOf_squarefree_natDegree_eq_or_eq_sub_one_of_three_le` evaluates this as
  `(q - 1)(q ^ n - q ^ (n - 2))` for `n ≥ 3`. These are the dehomogenizations of the squarefree
  binary forms of degree `n`.
* `Polynomial.taylor_mem_monicSquarefreePolysOfDegree_iff`: over a commutative ring, translating
  the variable preserves and reflects being monic squarefree of degree `n`.
* `Polynomial.ncard_monicSquarefree_eval_ne_zero_eq`: over a field, the number of monic
  squarefree polynomials of degree `m` not vanishing at `r` does not depend on `r`.
* `Polynomial.ncard_monicSquarefree_eval_zero_ne_zero_add`: over a finite field, the numbers
  `s'_n` of monic squarefree polynomials of degree `n` with nonzero constant term satisfy
  `s'_(m+1) + s'_m = s_(m+1)`.
* `Polynomial.natCast_card_add_one_mul_ncard_monicSquarefree_eval_zero_ne_zero`: over a finite
  field, the number `s'_(m+1)` of monic squarefree polynomials of degree `m + 1` not divisible by
  `X` satisfies `(q + 1) s'_(m+1) = (q - 1) (q ^ (m + 1) - (-1) ^ (m + 1))`.
* `Polynomial.injOn_X_sub_C_sq_mul`: over a field, `(X - r) ^ 2 g` with `g` squarefree and
  `g(r) ≠ 0` determines `r` and `g`.
* `Polynomial.ncard_X_sub_C_sq_mul_monicSquarefree`: over a finite field there are `q s'_m`
  polynomials `(X - r) ^ 2 g` with `g` monic squarefree of degree `m` and `g(r) ≠ 0`.
* `Polynomial.ncard_monic_natDegree_eq_X_sub_C_sq_mul_squarefree`: the same count, stated for the
  monic polynomials of degree `m + 2` of this form.
-/

public section

namespace Polynomial

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The monic squarefree polynomials of degree `n` over `R`. Over a finite field this is the
finite set counted by `Polynomial.ncard_monicSquarefreePolysOfDegree`. -/
def monicSquarefreePolysOfDegree (n : ℕ) : Set R[X] :=
  {g | g.Monic ∧ Squarefree g ∧ g.natDegree = n}

variable {R} in
/-- Membership in `monicSquarefreePolysOfDegree` is the conjunction defining it. -/
@[simp]
theorem mem_monicSquarefreePolysOfDegree_iff {n : ℕ} {g : R[X]} :
    g ∈ monicSquarefreePolysOfDegree R n ↔ g.Monic ∧ Squarefree g ∧ g.natDegree = n :=
  Iff.rfl

/-- The squarefree polynomials of degree `n` over `R`, monic or not. Over a field they are the
nonzero constant multiples of `Polynomial.monicSquarefreePolysOfDegree`, and over a finite field
they are counted by `Polynomial.ncard_squarefreePolysOfDegree`. -/
def squarefreePolysOfDegree (n : ℕ) : Set R[X] :=
  {g | Squarefree g ∧ g.natDegree = n}

variable {R} in
/-- Membership in `squarefreePolysOfDegree` is the conjunction defining it. -/
@[simp]
theorem mem_squarefreePolysOfDegree_iff {n : ℕ} {g : R[X]} :
    g ∈ squarefreePolysOfDegree R n ↔ Squarefree g ∧ g.natDegree = n :=
  Iff.rfl

/-- Over a finite semiring there are finitely many monic squarefree polynomials of each degree. -/
theorem finite_monicSquarefreePolysOfDegree [Finite R] (n : ℕ) :
    (monicSquarefreePolysOfDegree R n).Finite :=
  (finite_setOf_monic_natDegree_eq R n).subset fun _ hg => ⟨hg.1, hg.2.2⟩

/-- `Polynomial.finite_monicSquarefreePolysOfDegree` as a `Finite` instance on the subtype. -/
instance [Finite R] (n : ℕ) : Finite (monicSquarefreePolysOfDegree R n) :=
  (finite_monicSquarefreePolysOfDegree R n).to_subtype

/-- The only monic squarefree polynomial of degree zero is `1`. -/
@[simp]
theorem monicSquarefreePolysOfDegree_zero : monicSquarefreePolysOfDegree R 0 = {1} := by
  ext g
  rw [mem_monicSquarefreePolysOfDegree_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hg, _, hdeg⟩ => eq_one_of_monic_natDegree_zero hg hdeg, ?_⟩
  rintro rfl
  exact ⟨monic_one, squarefree_one, natDegree_one⟩

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Translating the variable by `r` preserves monic squarefree polynomials of degree `n`. -/
theorem taylor_mem_monicSquarefreePolysOfDegree_iff {n : ℕ} {r : R} {g : R[X]} :
    taylor r g ∈ monicSquarefreePolysOfDegree R n ↔ g ∈ monicSquarefreePolysOfDegree R n := by
  rw [mem_monicSquarefreePolysOfDegree_iff, mem_monicSquarefreePolysOfDegree_iff, Monic,
    Monic, leadingCoeff_taylor, natDegree_taylor,
    ← coe_taylorEquiv, AlgEquiv.toLinearMap_apply, TauCeti.squarefree_map_iff]

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

variable (R) in
/-- Over a domain every monic linear polynomial is irreducible, hence squarefree. -/
theorem monicSquarefreePolysOfDegree_one :
    monicSquarefreePolysOfDegree R 1 = {g : R[X] | g.Monic ∧ g.natDegree = 1} := by
  ext g
  simp only [mem_monicSquarefreePolysOfDegree_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hg, _, hdeg⟩ => ⟨hg, hdeg⟩, fun ⟨hg, hdeg⟩ => ⟨hg, ?_, hdeg⟩⟩
  exact (hg.irreducible_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos one_pos |>.2 hdeg)
    ).squarefree

variable (R) in
/-- **Count of squarefree monic polynomials of degree one.** Over a domain `R` there are `#R`
monic squarefree linear polynomials; for a finite field with `q` elements this is `q`. -/
theorem ncard_monicSquarefreePolysOfDegree_one :
    (monicSquarefreePolysOfDegree R 1).ncard = Nat.card R := by
  rw [monicSquarefreePolysOfDegree_one, ncard_setOf_monic_natDegree_eq, pow_one]

variable [UniqueFactorizationMonoid R[X]]

/-- **Square times squarefree factorization of a monic polynomial.** Over a domain whose
polynomial ring has unique factorization, every monic polynomial is `e ^ 2 * d` with `e` monic and
`d` monic squarefree. -/
theorem Monic.exists_sq_mul_squarefree {g : R[X]} (hg : g.Monic) :
    ∃ e d : R[X], e.Monic ∧ d.Monic ∧ Squarefree d ∧ e ^ 2 * d = g := by
  obtain ⟨e, d, rfl, hd⟩ := _root_.exists_sq_mul_squarefree g
  -- The leading coefficients satisfy `lc(e) ^ 2 * lc(d) = 1`, so `lc(e)` is a unit by which `e`
  -- can be normalized, the square of that unit moving into `d`.
  have hlc : e.leadingCoeff * (e.leadingCoeff * d.leadingCoeff) = 1 := by
    rw [← mul_assoc, ← sq, ← leadingCoeff_pow, ← leadingCoeff_mul]
    exact hg
  obtain ⟨c, hc⟩ : ∃ c : R, c * e.leadingCoeff = 1 := ⟨_, (IsUnit.of_mul_eq_one _ hlc).val_inv_mul⟩
  have he : (C c * e).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one hc
  have hprod : (C c * e) ^ 2 * (C (e.leadingCoeff ^ 2) * d) = e ^ 2 * d := by
    calc (C c * e) ^ 2 * (C (e.leadingCoeff ^ 2) * d)
        = C ((c * e.leadingCoeff) ^ 2) * (e ^ 2 * d) := by
          simp only [map_pow, map_mul]
          ring
      _ = e ^ 2 * d := by rw [hc, one_pow, C_1, one_mul]
  refine ⟨_, _, he, (he.pow 2).of_mul_monic_left (hprod ▸ hg), ?_, hprod⟩
  have hu : IsUnit (C (e.leadingCoeff ^ 2)) :=
    isUnit_C.2 ((IsUnit.of_mul_eq_one _ hlc).pow 2)
  exact (associated_unit_mul_left d _ hu).squarefree_iff.2 hd

/-- **Uniqueness of the square times squarefree factorization of a monic polynomial.** If
`e₁ ^ 2 * d₁ = e₂ ^ 2 * d₂` with `e₁`, `e₂` monic and `d₁`, `d₂` squarefree, then `e₁ = e₂` and
`d₁ = d₂`. -/
theorem Monic.eq_of_sq_mul_eq_sq_mul {e₁ e₂ d₁ d₂ : R[X]} (he₁ : e₁.Monic) (he₂ : e₂.Monic)
    (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂) (h : e₁ ^ 2 * d₁ = e₂ ^ 2 * d₂) :
    e₁ = e₂ ∧ d₁ = d₂ := by
  have he : e₁ = e₂ :=
    eq_of_monic_of_associated he₁ he₂
      (hd₁.associated_of_associated_sq_mul hd₂ he₁.ne_zero (Associated.of_eq h)).1
  subst he
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero 2 he₁.ne_zero) h⟩

/-- Sorting the monic polynomials of degree `n` by their square times squarefree factorization
`g = e ^ 2 * d`: the index `j` is the degree of `e`. -/
noncomputable def sqMulSquarefreeEquiv (n : ℕ) :
    (Σ j : Fin (n / 2 + 1), {e : R[X] // e.Monic ∧ e.natDegree = j} ×
      monicSquarefreePolysOfDegree R (n - 2 * j)) ≃ {g : R[X] // g.Monic ∧ g.natDegree = n} :=
  Equiv.ofBijective
    (fun ⟨⟨j, hj⟩, ⟨e, he, hej⟩, ⟨d, hd, _, hdj⟩⟩ => ⟨e ^ 2 * d, (he.pow 2).mul hd, by
      rw [(he.pow 2).natDegree_mul hd, he.natDegree_pow, hej, hdj]
      omega⟩)
    (by
      constructor
      · rintro ⟨j, ⟨e, he, hej⟩, ⟨d, hd, hds, hdj⟩⟩ ⟨j', ⟨e', he', hej'⟩, ⟨d', hd', hds', hdj'⟩⟩ h
        obtain ⟨rfl, rfl⟩ := he.eq_of_sq_mul_eq_sq_mul he' hds hds' (congrArg Subtype.val h)
        obtain rfl : j = j' := Fin.ext (hej.symm.trans hej')
        rfl
      · rintro ⟨g, hg, hgn⟩
        obtain ⟨e, d, he, hd, hds, rfl⟩ := hg.exists_sq_mul_squarefree
        have hdeg : 2 * e.natDegree + d.natDegree = n := by
          rw [← hgn, (he.pow 2).natDegree_mul hd, he.natDegree_pow, mul_comm]
        exact ⟨⟨⟨e.natDegree, by omega⟩, ⟨e, he, rfl⟩, ⟨d, hd, hds, by simp only; omega⟩⟩, rfl⟩)

/-- The polynomial attached to `⟨j, e, d⟩` by `Polynomial.sqMulSquarefreeEquiv` is `e ^ 2 * d`. -/
@[simp]
theorem coe_sqMulSquarefreeEquiv_apply {n : ℕ}
    (x : Σ j : Fin (n / 2 + 1), {e : R[X] // e.Monic ∧ e.natDegree = j} ×
      monicSquarefreePolysOfDegree R (n - 2 * j)) :
    (sqMulSquarefreeEquiv n x : R[X]) = (x.2.1 : R[X]) ^ 2 * x.2.2 :=
  (rfl)

end Domain

section FiniteField

variable (K : Type*) [Field K] [Finite K]

variable {K} in
open Finset in
/-- **The weighted square times squarefree decomposition.** For a multiplicative weight `w` on
`K[X]`, the sum of `w` over the monic polynomials of degree `n` is
`∑_{j ≤ n/2} (∑_{deg e = j} w(e) ^ 2) (∑_{deg d = n - 2j} w(d))`, with `e` running over the monic
polynomials and `d` over the monic squarefree polynomials of the given degrees: each monic
polynomial is uniquely `e ^ 2 * d` (`Polynomial.sqMulSquarefreeEquiv`). -/
theorem _root_.TauCeti.Polynomial.sum_monic_natDegree_eq_sum_mul_sum_squarefree {M : Type*}
    [Semiring M] (w : K[X] →* M) (n : ℕ) :
    ∑ g ∈ (finite_setOf_monic_natDegree_eq K n).toFinset, w g =
      ∑ j ∈ range (n / 2 + 1), (∑ e ∈ (finite_setOf_monic_natDegree_eq K j).toFinset, w e ^ 2) *
        ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (n - 2 * j)).toFinset, w d := by
  -- Pass to sums over the subtypes on both sides of `sqMulSquarefreeEquiv n`.
  let (m : ℕ) : Fintype {g : K[X] // g.Monic ∧ g.natDegree = m} := .ofFinite _
  let (m : ℕ) : Fintype (monicSquarefreePolysOfDegree K m) := .ofFinite _
  rw [sum_subtype (p := fun g : K[X] ↦ g.Monic ∧ g.natDegree = n) _
      fun _ ↦ Set.Finite.mem_toFinset _,
    ← Fintype.sum_equiv (sqMulSquarefreeEquiv n) (fun x ↦ w (sqMulSquarefreeEquiv n x : K[X]))
      (fun g : {g : K[X] // g.Monic ∧ g.natDegree = n} ↦ w (g : K[X])) fun _ ↦ rfl,
    Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  rw [Fintype.sum_prod_type, sum_subtype (p := fun g : K[X] ↦ g.Monic ∧ g.natDegree = j) _
      fun _ ↦ Set.Finite.mem_toFinset _,
    sum_subtype (p := (· ∈ monicSquarefreePolysOfDegree K (n - 2 * j))) _
      fun _ ↦ Set.Finite.mem_toFinset _, sum_mul_sum]
  · simp [map_mul, map_pow]
  all_goals infer_instance

/-- **The square times squarefree count.** Over a finite field `K` with `q` elements, with `s_m`
the number of monic squarefree polynomials of degree `m`,
`∑_{0 ≤ j ≤ n/2} q ^ j * s_{n - 2j} = q ^ n`: each monic polynomial of degree `n` is uniquely
`e ^ 2 * d` with `e` monic of some degree `j` and `d` monic squarefree of degree `n - 2j`. -/
theorem sum_pow_mul_ncard_monicSquarefreePolysOfDegree (n : ℕ) :
    ∑ j ∈ Finset.range (n / 2 + 1),
        Nat.card K ^ j * (monicSquarefreePolysOfDegree K (n - 2 * j)).ncard = Nat.card K ^ n := by
  have h := TauCeti.Polynomial.sum_monic_natDegree_eq_sum_mul_sum_squarefree (1 : K[X] →* ℕ) n
  simp only [one_apply, one_pow, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card, ncard_setOf_monic_natDegree_eq] at h
  exact h.symm

/-- **Count of squarefree monic polynomials over a finite field.** Over a finite field with `q`
elements there are `q ^ n - q ^ (n - 1)` monic squarefree polynomials of each degree `n ≥ 2`. -/
theorem ncard_monicSquarefreePolysOfDegree {n : ℕ} (hn : 2 ≤ n) :
    (monicSquarefreePolysOfDegree K n).ncard = Nat.card K ^ n - Nat.card K ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := sum_pow_mul_ncard_monicSquarefreePolysOfDegree K (m + 2)
  rw [show (m + 2) / 2 + 1 = m / 2 + 1 + 1 by omega, Finset.sum_range_succ'] at h
  -- The terms with `j ≥ 1` are `q` times the identity in degree `m`.
  have htail : ∑ j ∈ Finset.range (m / 2 + 1),
      Nat.card K ^ (j + 1) * (monicSquarefreePolysOfDegree K (m + 2 - 2 * (j + 1))).ncard =
        Nat.card K ^ (m + 1) := by
    rw [pow_succ', ← sum_pow_mul_ncard_monicSquarefreePolysOfDegree K m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show m + 2 - 2 * (j + 1) = m - 2 * j by omega, pow_succ']
    ring
  rw [htail, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero] at h
  rw [show m + 2 - 1 = m + 1 by omega]
  omega

omit [Finite K] in
variable {K} in
/-- **Normalizing squarefree polynomials.** Over a field, a squarefree polynomial `g` whose degree
satisfies `p` is uniquely `C u * h` with `u` a unit and `h` monic squarefree of the same degree:
`u` is the leading coefficient of `g` and `h = C u⁻¹ * g`. -/
noncomputable def _root_.TauCeti.Polynomial.squarefreeEquivUnitsProdMonic (p : ℕ → Prop) :
    {g : K[X] // Squarefree g ∧ p g.natDegree} ≃
      Kˣ × {h : K[X] // h.Monic ∧ Squarefree h ∧ p h.natDegree} where
  toFun g :=
    have hc : g.val.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr g.property.1.ne_zero
    (Units.mk0 _ hc, ⟨C g.val.leadingCoeff⁻¹ * g.val,
      monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc),
      (associated_unit_mul_right _ _ (isUnit_C.mpr (inv_ne_zero hc).isUnit)).squarefree_iff.mp
        g.property.1,
      (natDegree_C_mul (inv_ne_zero hc)).symm ▸ g.property.2⟩)
  invFun x := ⟨C (x.fst : K) * x.snd.val,
    (associated_unit_mul_right _ _ (isUnit_C.mpr x.fst.isUnit)).squarefree_iff.mp
      x.snd.property.2.1,
    (natDegree_C_mul x.fst.ne_zero).symm ▸ x.snd.property.2.2⟩
  left_inv := by
    rintro ⟨g, hg, -⟩
    ext1
    simp [← mul_assoc, ← C_mul, leadingCoeff_ne_zero.mpr hg.ne_zero]
  right_inv := by
    rintro ⟨u, h, hm, -, -⟩
    ext1
    · ext1
      simp [hm.leadingCoeff]
    · ext1
      simp [hm.leadingCoeff, ← mul_assoc, ← C_mul]

omit [Finite K] in
variable {K} in
/-- The unit attached to a squarefree polynomial by
`TauCeti.Polynomial.squarefreeEquivUnitsProdMonic` is its leading coefficient. -/
@[simp]
theorem _root_.TauCeti.Polynomial.coe_squarefreeEquivUnitsProdMonic_apply_fst {p : ℕ → Prop}
    (g : {g : K[X] // Squarefree g ∧ p g.natDegree}) :
    ((TauCeti.Polynomial.squarefreeEquivUnitsProdMonic p g).fst : K) = g.val.leadingCoeff := (rfl)

omit [Finite K] in
variable {K} in
/-- The monic polynomial attached to a squarefree polynomial `g` by
`TauCeti.Polynomial.squarefreeEquivUnitsProdMonic` is `C g.leadingCoeff⁻¹ * g`. -/
@[simp]
theorem _root_.TauCeti.Polynomial.coe_squarefreeEquivUnitsProdMonic_apply_snd {p : ℕ → Prop}
    (g : {g : K[X] // Squarefree g ∧ p g.natDegree}) :
    ((TauCeti.Polynomial.squarefreeEquivUnitsProdMonic p g).snd : K[X]) =
      C g.val.leadingCoeff⁻¹ * g.val := (rfl)

omit [Finite K] in
variable {K} in
/-- The inverse of `TauCeti.Polynomial.squarefreeEquivUnitsProdMonic` multiplies the monic
polynomial by the unit. -/
@[simp]
theorem _root_.TauCeti.Polynomial.coe_squarefreeEquivUnitsProdMonic_symm_apply {p : ℕ → Prop}
    (x : Kˣ × {h : K[X] // h.Monic ∧ Squarefree h ∧ p h.natDegree}) :
    ((TauCeti.Polynomial.squarefreeEquivUnitsProdMonic p).symm x : K[X]) =
      C (x.fst : K) * x.snd := (rfl)

omit [Finite K] in
variable {K} in
/-- Over a field, multiplying by a nonzero constant preserves and reflects being squarefree of
degree `n`. -/
theorem C_mul_mem_squarefreePolysOfDegree_iff {n : ℕ} {c : K} (hc : c ≠ 0) {g : K[X]} :
    C c * g ∈ squarefreePolysOfDegree K n ↔ g ∈ squarefreePolysOfDegree K n := by
  rw [mem_squarefreePolysOfDegree_iff, mem_squarefreePolysOfDegree_iff, natDegree_C_mul hc,
    ← (associated_unit_mul_right g _ (isUnit_C.mpr hc.isUnit)).squarefree_iff]

omit [Finite K] in
/-- `TauCeti.Polynomial.squarefreeEquivUnitsProdMonic` for the degree-`n` sets: a squarefree
polynomial of degree `n` is a unique nonzero constant times a monic squarefree one. -/
private noncomputable def squarefreePolysOfDegreeEquiv (n : ℕ) :
    squarefreePolysOfDegree K n ≃ Kˣ × monicSquarefreePolysOfDegree K n :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_squarefreePolysOfDegree_iff).trans <|
    (TauCeti.Polynomial.squarefreeEquivUnitsProdMonic (· = n)).trans <|
      .prodCongr (.refl _) (Equiv.subtypeEquivRight fun _ ↦
        mem_monicSquarefreePolysOfDegree_iff.symm)

/-- Over a finite field there are finitely many squarefree polynomials of each degree: each is a
nonzero constant times a monic squarefree one. -/
instance (n : ℕ) : Finite (squarefreePolysOfDegree K n) :=
  .of_equiv _ (squarefreePolysOfDegreeEquiv K n).symm

omit [Finite K] in
/-- **Count of squarefree polynomials of a given degree.** A squarefree polynomial of degree `n`
over a field is a unique nonzero constant times a monic squarefree one. Over a finite field with
`q` elements there are therefore `(q - 1) s_n` of them, where `s_n` counts the monic ones. -/
theorem ncard_squarefreePolysOfDegree (n : ℕ) :
    (squarefreePolysOfDegree K n).ncard =
      (Nat.card K - 1) * (monicSquarefreePolysOfDegree K n).ncard := by
  rw [← Nat.card_units, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (squarefreePolysOfDegreeEquiv K n)

/-- **Count of squarefree polynomials of degree `n` or `n - 1`.** Over a finite field with `q`
elements and for `n ≥ 1` there are `(q - 1)(s_n + s_(n-1))` squarefree polynomials of degree `n`
or `n - 1`, where `s_d` counts the monic ones of degree `d`. These are the dehomogenizations
`F(x, 1)` of the squarefree binary forms `F` of degree `n`. -/
theorem ncard_setOf_squarefree_natDegree_eq_or_eq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    {g : K[X] | Squarefree g ∧ (g.natDegree = n ∨ g.natDegree = n - 1)}.ncard =
      (Nat.card K - 1) * ((monicSquarefreePolysOfDegree K n).ncard +
        (monicSquarefreePolysOfDegree K (n - 1)).ncard) := by
  classical
  rw [← Nat.card_units, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_sum, ← Nat.card_prod]
  refine Nat.card_congr ((TauCeti.Polynomial.squarefreeEquivUnitsProdMonic
    (fun d ↦ d = n ∨ d = n - 1)).trans (.prodCongr (.refl _) ?_))
  refine (Equiv.subtypeEquivRight fun h ↦ ?_).trans (Equiv.Set.union (Set.disjoint_left.2
    fun h h₁ h₂ ↦ by rw [mem_monicSquarefreePolysOfDegree_iff] at h₁ h₂; omega))
  simp only [Set.mem_union, mem_monicSquarefreePolysOfDegree_iff, ← and_or_left]

/-- **Count of squarefree polynomials of degree `n` or `n - 1`, for `n ≥ 3`.** Over a finite field
with `q` elements there are `(q - 1)(q ^ n - q ^ (n - 2))` squarefree polynomials of degree `n` or
`n - 1`. -/
theorem ncard_setOf_squarefree_natDegree_eq_or_eq_sub_one_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    {g : K[X] | Squarefree g ∧ (g.natDegree = n ∨ g.natDegree = n - 1)}.ncard =
      (Nat.card K - 1) * (Nat.card K ^ n - Nat.card K ^ (n - 2)) := by
  rw [ncard_setOf_squarefree_natDegree_eq_or_eq_sub_one K (by omega),
    ncard_monicSquarefreePolysOfDegree K (by omega),
    ncard_monicSquarefreePolysOfDegree K (show 2 ≤ n - 1 by omega), show n - 1 - 1 = n - 2 by omega,
    tsub_add_tsub_cancel (Nat.pow_le_pow_right Nat.card_pos (by omega))
      (Nat.pow_le_pow_right Nat.card_pos (by omega))]

/-! ### Squarefree polynomials prime to a linear factor -/

omit [Finite K] in
/-- Translating by `r` matches the monic squarefree polynomials of degree `m` not vanishing at
`r` with those not vanishing at `0`, so their number does not depend on `r`. -/
theorem ncard_monicSquarefree_eval_ne_zero_eq (r : K) (m : ℕ) :
    {g ∈ monicSquarefreePolysOfDegree K m | g.eval r ≠ 0}.ncard =
      {g ∈ monicSquarefreePolysOfDegree K m | g.eval 0 ≠ 0}.ncard := by
  rw [← Set.ncard_image_of_injective _ (taylor_injective r)]
  congr 1
  ext h
  simp only [Set.mem_image, Set.mem_sep_iff]
  constructor
  · rintro ⟨g, ⟨hg, hr⟩, rfl⟩
    exact ⟨taylor_mem_monicSquarefreePolysOfDegree_iff.mpr hg, by rwa [taylor_eval, zero_add]⟩
  · rintro ⟨hh, h0⟩
    refine ⟨taylor (-r) h, ⟨taylor_mem_monicSquarefreePolysOfDegree_iff.mpr hh,
      by rwa [taylor_eval, add_neg_cancel]⟩, ?_⟩
    rw [taylor_taylor, add_neg_cancel, taylor_zero]

/-- Over a finite field, the monic squarefree polynomials of degree `m + 1` vanishing at `0` are
the products `X h` with `h` monic squarefree of degree `m` and `h(0) ≠ 0`. Writing `s_n` for the
number of monic squarefree polynomials of degree `n` and `s'_n` for those with nonzero constant
term, this gives `s'_(m+1) + s'_m = s_(m+1)`. -/
theorem ncard_monicSquarefree_eval_zero_ne_zero_add (m : ℕ) :
    {g ∈ monicSquarefreePolysOfDegree K (m + 1) | g.eval 0 ≠ 0}.ncard +
      {g ∈ monicSquarefreePolysOfDegree K m | g.eval 0 ≠ 0}.ncard =
      (monicSquarefreePolysOfDegree K (m + 1)).ncard := by
  set A := {g ∈ monicSquarefreePolysOfDegree K (m + 1) | g.eval 0 ≠ 0}
  set B := {g ∈ monicSquarefreePolysOfDegree K (m + 1) | g.eval 0 = 0}
  have hB : B = (X * ·) '' {g ∈ monicSquarefreePolysOfDegree K m | g.eval 0 ≠ 0} := by
    ext g
    simp only [B, Set.mem_image, mem_monicSquarefreePolysOfDegree_iff]
    constructor
    · rintro ⟨⟨hm, hs, hd⟩, h0⟩
      obtain ⟨h, rfl⟩ := (X_dvd_iff (f := g)).mpr (by rwa [coeff_zero_eq_eval_zero])
      have hh : h.Monic := monic_X.of_mul_monic_left hm
      refine ⟨h, ⟨⟨hh, hs.of_mul_right, ?_⟩, fun h0 ↦ not_isUnit_X (hs X ?_)⟩, rfl⟩
      · rw [monic_X.natDegree_mul hh, natDegree_X] at hd
        omega
      · exact mul_dvd_mul_left X (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero]))
    · rintro ⟨h, ⟨⟨hm, hs, hd⟩, h0⟩, rfl⟩
      refine ⟨⟨monic_X.mul hm, squarefree_mul_iff.mpr ⟨?_, irreducible_X.squarefree, hs⟩,
        by rw [monic_X.natDegree_mul hm, natDegree_X, hd, add_comm]⟩, by simp⟩
      exact (irreducible_X.isRelPrime_iff_not_dvd).mpr
        (by rwa [X_dvd_iff, coeff_zero_eq_eval_zero])
  have hunion : monicSquarefreePolysOfDegree K (m + 1) = A ∪ B := by
    ext g
    simp only [A, B, Set.mem_union, Set.mem_sep_iff]
    tauto
  have hfin := finite_monicSquarefreePolysOfDegree K (m + 1)
  rw [hunion, Set.ncard_union_eq
    (Set.disjoint_left.mpr fun g (hA : g ∈ A) (hB : g ∈ B) ↦ hA.2 hB.2)
    (hfin.subset (Set.sep_subset _ _)) (hfin.subset (Set.sep_subset _ _)), hB,
    Set.ncard_image_of_injective _ (mul_right_injective₀ X_ne_zero)]

/-- **Monic squarefree polynomials not divisible by `X`.** Over a finite field with `q` elements,
the number `s'_(m+1)` of monic squarefree polynomials of degree `m + 1` with nonzero constant term
satisfies `(q + 1) s'_(m+1) = (q - 1) (q ^ (m + 1) - (-1) ^ (m + 1))`. In degree `0` there is the
single polynomial `1`. -/
theorem natCast_card_add_one_mul_ncard_monicSquarefree_eval_zero_ne_zero (m : ℕ) :
    ((Nat.card K : ℤ) + 1) * {g ∈ monicSquarefreePolysOfDegree K (m + 1) | g.eval 0 ≠ 0}.ncard =
      ((Nat.card K : ℤ) - 1) * ((Nat.card K : ℤ) ^ (m + 1) - (-1) ^ (m + 1)) := by
  have hq1 : 1 ≤ Nat.card K := Nat.card_pos
  induction m with
  | zero =>
    have h0 : {g ∈ monicSquarefreePolysOfDegree K 0 | g.eval 0 ≠ 0} = {1} := by
      ext g
      simp only [mem_monicSquarefreePolysOfDegree_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hm, -, hd⟩, -⟩
        exact eq_one_of_monic_natDegree_zero hm hd
      · rintro rfl
        exact ⟨⟨monic_one, squarefree_one, natDegree_one⟩, by simp⟩
    have h := ncard_monicSquarefree_eval_zero_ne_zero_add K 0
    rw [h0, Set.ncard_singleton, ncard_monicSquarefreePolysOfDegree_one] at h
    generalize {g ∈ monicSquarefreePolysOfDegree K (0 + 1) | g.eval 0 ≠ 0}.ncard = N at h ⊢
    have h' : (N : ℤ) + 1 = Nat.card K := by exact_mod_cast h
    linear_combination ((Nat.card K : ℤ) + 1) * h'
  | succ m ih =>
    have h := ncard_monicSquarefree_eval_zero_ne_zero_add K (m + 1)
    rw [ncard_monicSquarefreePolysOfDegree K (by omega), show m + 1 + 1 - 1 = m + 1 by omega] at h
    have hle : Nat.card K ^ (m + 1) ≤ Nat.card K ^ (m + 1 + 1) :=
      Nat.pow_le_pow_right hq1 (by omega)
    generalize {g ∈ monicSquarefreePolysOfDegree K (m + 1 + 1) | g.eval 0 ≠ 0}.ncard = N at h ⊢
    generalize {g ∈ monicSquarefreePolysOfDegree K (m + 1) | g.eval 0 ≠ 0}.ncard = N' at h ih
    have h' : (N : ℤ) + N' = (Nat.card K : ℤ) ^ (m + 1 + 1) - (Nat.card K : ℤ) ^ (m + 1) := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub hle]
      exact_mod_cast h
    linear_combination ((Nat.card K : ℤ) + 1) * h' - ih

omit [Finite K] in
variable {K} in
/-- A polynomial `(X - r) ^ 2 g` with `g` squarefree and `g(r) ≠ 0` determines `r` and `g`. -/
theorem injOn_X_sub_C_sq_mul :
    Set.InjOn (fun x : K × K[X] ↦ (X - C x.1) ^ 2 * x.2)
      {x | Squarefree x.2 ∧ x.2.eval x.1 ≠ 0} := by
  rintro ⟨r, g⟩ ⟨-, hgr⟩ ⟨s, h⟩ ⟨hs, -⟩ hrs
  simp only at hrs hgr hs
  obtain rfl : r = s := by
    by_contra hne
    -- `(X - r) ^ 2` is coprime to `(X - s) ^ 2`, so it divides the squarefree `h`.
    have hcop : IsCoprime ((X - C r) ^ 2) ((X - C s) ^ 2) :=
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
    have hdvd : (X - C r) ^ 2 ∣ h := hcop.dvd_of_dvd_mul_left ⟨g, hrs.symm⟩
    exact not_isUnit_X_sub_C r (hs _ (by rwa [← sq]))
  exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero r)) hrs)

/-- **Polynomials with a single double root.** Over a finite field with `q` elements there are
`q s'_m` polynomials `(X - r) ^ 2 g` with `g` monic squarefree of degree `m` and `g(r) ≠ 0`, where
`s'_m` counts the monic squarefree polynomials of degree `m` with nonzero constant term. These are
the monic polynomials of degree `m + 2` with exactly one repeated root, a rational double root. -/
theorem ncard_X_sub_C_sq_mul_monicSquarefree (m : ℕ) :
    {F : K[X] | ∃ (r : K) (g : K[X]), g ∈ monicSquarefreePolysOfDegree K m ∧ g.eval r ≠ 0 ∧
        F = (X - C r) ^ 2 * g}.ncard =
      Nat.card K * {g ∈ monicSquarefreePolysOfDegree K m | g.eval 0 ≠ 0}.ncard := by
  have := Fintype.ofFinite K
  set T := {x : K × K[X] | x.2 ∈ monicSquarefreePolysOfDegree K m ∧ x.2.eval x.1 ≠ 0}
  have himage : {F : K[X] | ∃ (r : K) (g : K[X]), g ∈ monicSquarefreePolysOfDegree K m ∧
      g.eval r ≠ 0 ∧ F = (X - C r) ^ 2 * g} = (fun x : K × K[X] ↦ (X - C x.1) ^ 2 * x.2) '' T := by
    ext F
    simp only [T, Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨r, g, hg, hr, hF⟩ ↦ ⟨r, g, ⟨hg, hr⟩, hF.symm⟩,
      fun ⟨r, g, ⟨hg, hr⟩, hF⟩ ↦ ⟨r, g, hg, hr, hF.symm⟩⟩
  have hinj : Set.InjOn (fun x : K × K[X] ↦ (X - C x.1) ^ 2 * x.2) T :=
    injOn_X_sub_C_sq_mul.mono fun x hx ↦
      (⟨hx.1.2.1, hx.2⟩ : Squarefree x.2 ∧ x.2.eval x.1 ≠ 0)
  -- Sort the pairs `(r, g)` by `r`; each fibre has `s'_m` elements, by translation.
  set A : K → Set K[X] := fun r ↦ {g ∈ monicSquarefreePolysOfDegree K m | g.eval r ≠ 0}
  have hA (r : K) : Finite (A r) :=
    ((finite_monicSquarefreePolysOfDegree K m).subset (Set.sep_subset _ _)).to_subtype
  have hT : Nat.card T = Nat.card (Σ r, A r) :=
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun r g ↦ g ∈ A r)
  rw [himage, hinj.ncard_image, ← Nat.card_coe_set_eq, hT, Nat.card_sigma]
  simp_rw [A, Nat.card_coe_set_eq, ncard_monicSquarefree_eval_ne_zero_eq]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- **Monic polynomials with a single double root.** Over a finite field with `q` elements there
are `q s'_m` monic polynomials of degree `m + 2` of the form `(X - r) ^ 2 g` with `g` monic
squarefree and `g(r) ≠ 0`, where `s'_m` counts the monic squarefree polynomials of degree `m` with
nonzero constant term. -/
theorem ncard_monic_natDegree_eq_X_sub_C_sq_mul_squarefree (m : ℕ) :
    {F : K[X] | F.Monic ∧ F.natDegree = m + 2 ∧ ∃ (r : K) (g : K[X]),
        g.Monic ∧ Squarefree g ∧ g.eval r ≠ 0 ∧ F = (X - C r) ^ 2 * g}.ncard =
      Nat.card K * {g ∈ monicSquarefreePolysOfDegree K m | g.eval 0 ≠ 0}.ncard := by
  rw [← ncard_X_sub_C_sq_mul_monicSquarefree]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, mem_monicSquarefreePolysOfDegree_iff]
  constructor
  · rintro ⟨-, hd, r, g, hg, hs, hr, rfl⟩
    rw [hg.natDegree_X_sub_C_pow_mul] at hd
    exact ⟨r, g, ⟨hg, hs, by omega⟩, hr, rfl⟩
  · rintro ⟨r, g, ⟨hg, hs, hd⟩, hr, rfl⟩
    exact ⟨((monic_X_sub_C r).pow 2).mul hg, by rw [hg.natDegree_X_sub_C_pow_mul, hd],
      r, g, hg, hs, hr, rfl⟩

end FiniteField

end Polynomial
