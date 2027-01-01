/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Algebra.Order.BigOperators.Dominance
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Data.Rat.NumDenDvd

/-!
# Newton vectors of `GL_n` and the admissible set `B(GL_n, μ)`

By the Dieudonné–Manin classification, an isocrystal of height `n` over an algebraically closed
field of characteristic `p` is determined up to isomorphism by its *Newton vector*: the decreasing
list `ν = (ν₀ ≥ ν₁ ≥ ⋯ ≥ νₙ₋₁)` of its rational slopes, counted with multiplicity. A slope `λ`
occurs with a multiplicity `m` such that `m λ ∈ ℤ`, since the simple isocrystal of slope `r / s` in
lowest terms has height `s`. This identifies the set `B(GL_n)` of `σ`-conjugacy classes of
`GL_n(L)` with the set of such vectors; under it, the Kottwitz invariant is the total slope.

This file develops the combinatorics of these vectors that the Newton stratification uses. It
builds on the dominance order and the pairing with `2ρ` of
`TauCeti.Algebra.Order.BigOperators.Dominance`.

* The pairing `⟨2ρ, ν⟩ = ∑_{i < j} (νᵢ - νⱼ)` with the sum of the positive roots of `GL_n`
  (`TauCeti.twoRhoPairing`). For the Newton vector `ν_b` of a Newton stratum of a Shimura variety
  of PEL type, `d_b = ⟨2ρ, ν_b⟩` is the dimension of its central leaves.
* The order `ν ≼ ν'` on Newton vectors is the dominance order `TauCeti.Dominates ν ν'`: equal
  totals, and leading partial sums of `ν` at most those of `ν'`. The pairing with `2ρ` is
  monotone (`TauCeti.Dominates.twoRhoPairing_le`) and strictly monotone
  (`TauCeti.Dominates.twoRhoPairing_lt`) for it.
* For an integral vector `μ`, `TauCeti.admissibleNewtonVectors μ` consists of the Newton vectors
  `ν ≼ μ`, that is `TauCeti.Dominates ν μ`. The vector `μ` is used in its given order: when `μ` is
  decreasing, the dominant representative of an integral cocharacter, this is the admissible set
  `B(GL_n, μ)`; for other `μ` it is only the set of Newton vectors dominated by `μ`. It is finite
  for every `μ` (`TauCeti.finite_admissibleNewtonVectors`): its slopes lie between the last and
  the first coordinates of `μ`, and have denominators dividing `n!`. When `μ` is decreasing it is
  itself the largest element of `B(GL_n, μ)`, the ordinary class. Every Newton vector `ν ≼ μ` has
  `⟨2ρ, ν⟩ ≤ ⟨2ρ, μ⟩` (`TauCeti.Dominates.twoRhoPairing_le`), and in a product of general linear
  groups the sums of these pairings agree only for `ν = μ`
  (`TauCeti.sum_twoRhoPairing_eq_sum_twoRhoPairing_intCast_iff`).

Reversing the order of the slopes and changing their signs, `ν ↦ (-νₙ₋₁₋ᵢ)ᵢ`, maps Newton vectors
to Newton vectors and is an involution (`TauCeti.isNewtonVector_neg_comp_rev_iff`). It preserves
and reflects the dominance order, so it maps the set of Newton vectors `ν ≼ μ` onto the set of
Newton vectors `ν ≼ μ'` with `μ' = (-μₙ₋₁₋ᵢ)ᵢ`
(`TauCeti.neg_comp_rev_mem_admissibleNewtonVectors_iff`).

For instance `B(GL₂, (1, 0))` consists of the ordinary vector `(1, 0)` and the basic vector
`(1/2, 1/2)` (`TauCeti.admissibleNewtonVectors_one_zero`), with pairings `1` and `0`; the vector
`(1/2, 0)` is not a Newton vector, since the slope `1/2` would occur only once.

## Main definitions

* `TauCeti.IsNewtonVector ν`: `ν` is decreasing and each slope `λ` of multiplicity `m` has
  `m λ ∈ ℤ`.
* `TauCeti.admissibleNewtonVectors μ`: the Newton vectors `ν ≼ μ` for an integral vector `μ`;
  for decreasing `μ` this is `B(GL_n, μ)`.

## Main results

* `TauCeti.exists_equiv_sigma_fin_and_eq_div`: the coordinates of a Newton vector grouped by their
  slopes, with every slope written as a quotient `m / k` for its multiplicity `k`.
* `TauCeti.exists_natCast_eq_sum_max_neg`: the sum of the negative parts of the coordinates is a
  natural number.
* `TauCeti.isNewtonVector_iff_antitone_and_forall_den_dvd`: a Newton vector is a decreasing tuple in
  which the denominator of every rational number divides its multiplicity.
* `TauCeti.IsNewtonVector.exists_int_factorial_mul_eq`: `n! νᵢ` is an integer.
* `TauCeti.IsNewtonVector.exists_int_eq_of_card_eq_one`: a slope of multiplicity one is an
  integer.
* `TauCeti.IsNewtonVector.neg_comp_rev`, `TauCeti.isNewtonVector_neg_comp_rev_iff`: reversal with a
  change of sign preserves Newton vectors, and is an involution.
* `TauCeti.neg_comp_rev_mem_admissibleNewtonVectors_iff`: reversal with a change of sign
  identifies the Newton vectors dominated by `μ` with those dominated by the reversed negative.
* `TauCeti.const_mem_admissibleNewtonVectors_iff`: for decreasing `μ`, the constant vector
  `(c, …, c)` lies in the admissible set exactly when `n c` is the total of `μ`.
* `TauCeti.dominates_const_of_mem_admissibleNewtonVectors`: if `n c` is the total of `μ`, then
  `(c, …, c)` lies below every member of the admissible set.
* `TauCeti.existsUnique_const_mem_admissibleNewtonVectors`: for `n ≠ 0` and decreasing `μ`, exactly
  one constant vector lies in the admissible set.
* `TauCeti.finite_admissibleNewtonVectors`: for every integral vector `μ`, the Newton vectors
  `ν ≼ μ` form a finite set; for decreasing `μ` this is `B(GL_n, μ)`.
* `TauCeti.sum_twoRhoPairing_eq_sum_twoRhoPairing_intCast_iff`: for Newton vectors `ν_w ≼ μ_w`,
  the sums of the pairings with `2ρ` of `ν` and of `μ` agree only for `ν = μ`; for decreasing
  `μ_w` these are the families in `∏_w B(GL_n, μ_w)`.
* `TauCeti.admissibleNewtonVectors_one_zero`: `B(GL₂, (1, 0)) = {(1, 0), (1/2, 1/2)}`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§4–6.
* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), §§1–2.
* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), §3.1.
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ}

/-! ### Newton vectors -/

/-- `ν` is a **Newton vector**: the slope vector of an isocrystal of height `n`. Its coordinates
decrease, and each slope `λ = νᵢ`, occurring with multiplicity `m`, satisfies `m λ ∈ ℤ`. -/
structure IsNewtonVector (ν : Fin n → ℚ) : Prop where
  /-- The slopes are listed in decreasing order. -/
  antitone : Antitone ν
  /-- A slope `λ` of multiplicity `m` has `m λ ∈ ℤ`. -/
  exists_int_card_mul_eq : ∀ i, ∃ z : ℤ, (#{j | ν j = ν i} : ℚ) * ν i = z

/-- **Grouping a tuple by its slopes.** Let `s` be a finite tuple of rationals in which each slope
`λ` of multiplicity `k` has `k λ ∈ ℤ`, for instance a Newton vector. Then the index set is the
disjoint union, over the slopes `q` of `s`, of sets of `k q ≠ 0` indices at which `s` has the
value `q`, and `q = m q / k q` for an integer `m q`. -/
theorem exists_equiv_sigma_fin_and_eq_div {ι : Type*} [Fintype ι] {s : ι → ℚ}
    (hs : ∀ i, ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z) :
    ∃ (k : Set.range s → ℕ) (m : Set.range s → ℤ) (ε : ι ≃ Σ q, Fin (k q)),
      (∀ q, k q ≠ 0) ∧ (∀ q : Set.range s, (q : ℚ) = m q / k q) ∧ ∀ i, ((ε i).1 : ℚ) = s i := by
  let f := Set.rangeFactorization s
  let k (q : Set.range s) : ℕ := Fintype.card {i // f i = q}
  have hk (q : Set.range s) : k q ≠ 0 := by
    obtain ⟨i, hi⟩ := Set.rangeFactorization_surjective q
    have : Nonempty {i // f i = q} := ⟨⟨i, hi⟩⟩
    exact Fintype.card_ne_zero
  have hz (q : Set.range s) : ∃ z : ℤ, (k q : ℚ) * q = z := by
    obtain ⟨i, rfl⟩ := Set.rangeFactorization_surjective q
    have hki : k (Set.rangeFactorization s i) = #{j | s j = s i} := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)
    simpa only [hki, Set.subtypeVal_rangeFactorization] using hs i
  choose m hm using hz
  refine ⟨k, m, (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun q ↦ Fintype.equivFin _), hk, fun q ↦ ?_, fun i ↦ ?_⟩
  · rw [← hm, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (hk q))]
  · simp [f]

/-- **The sum of the negative parts of a tuple is an integer.** If each slope `λ` of multiplicity
`k` in the finite tuple `s` has `k λ ∈ ℤ`, for instance for a Newton vector, then
`∑ i, max (-s i) 0` is a natural number. -/
theorem exists_natCast_eq_sum_max_neg {ι : Type*} [Fintype ι] {s : ι → ℚ}
    (hs : ∀ i, ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z) :
    ∃ d : ℕ, (d : ℚ) = ∑ i, max (-s i) 0 := by
  obtain ⟨k, m, ε, hk, hq, hε⟩ := exists_equiv_sigma_fin_and_eq_div hs
  refine ⟨∑ q, (-m q).toNat, ?_⟩
  have h (q : Set.range s) : ((-m q).toNat : ℚ) = k q * max (-(q : ℚ)) 0 := by
    have hnat : (((-m q).toNat : ℤ) : ℚ) = max (-m q : ℚ) 0 := by
      exact_mod_cast Int.ofNat_toNat (-m q)
    rw [mul_max_of_nonneg _ _ (k q).cast_nonneg, mul_zero, mul_neg, hq q,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (hk q)), ← hnat, Int.cast_natCast]
  simp only [← hε]
  rw [ε.sum_comp fun x ↦ max (-(x.1 : ℚ)) 0, Fintype.sum_sigma, Nat.cast_sum]
  simp [h]

/-- A Newton vector is a decreasing tuple of rationals in which the denominator of every rational
number divides its multiplicity. -/
theorem isNewtonVector_iff_antitone_and_forall_den_dvd {ν : Fin n → ℚ} :
    IsNewtonVector ν ↔ Antitone ν ∧ ∀ q : ℚ, q.den ∣ #{i | ν i = q} := by
  simp only [← Finset.univ.forall_exists_int_card_mul_eq_iff_forall_den_dvd, Finset.mem_univ,
    forall_const]
  exact ⟨fun h ↦ ⟨h.antitone, h.exists_int_card_mul_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A decreasing integral vector is a Newton vector. -/
theorem isNewtonVector_intCast {μ : Fin n → ℤ} (hμ : Antitone μ) :
    IsNewtonVector fun i ↦ (μ i : ℚ) := by
  refine ⟨fun i j hij ↦ Int.cast_le.mpr (hμ hij), fun i ↦ ?_⟩
  exact ⟨#{j | (μ j : ℚ) = μ i} * μ i, by simp⟩

/-- A constant vector `(c, …, c)` of height `n` is a Newton vector exactly when `n c ∈ ℤ`. These
are the basic Newton vectors. -/
theorem isNewtonVector_const_iff {c : ℚ} :
    IsNewtonVector (fun _ : Fin n ↦ c) ↔ ∃ z : ℤ, n * c = z := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨z, by simpa using hz⟩⟩⟩
  rcases n with _ | n
  · exact ⟨0, by simp⟩
  · simpa using h.exists_int_card_mul_eq 0

/-- **Denominators of slopes.** The coordinates of a Newton vector of height `n` become integers
after multiplication by `n!`. -/
theorem IsNewtonVector.exists_int_factorial_mul_eq {ν : Fin n → ℚ} (hν : IsNewtonVector ν)
    (i : Fin n) : ∃ z : ℤ, (n.factorial : ℚ) * ν i = z := by
  obtain ⟨z, hz⟩ := hν.exists_int_card_mul_eq i
  have hpos : 0 < #{j | ν j = ν i} := card_pos.mpr ⟨i, by simp⟩
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hpos (card_le_univ _ |>.trans (Fintype.card_fin n).le)
  exact ⟨c * z, by rw [hc]; push_cast; rw [mul_comm (#_ : ℚ), mul_assoc, hz]⟩

/-- A slope of multiplicity one is an integer. -/
theorem IsNewtonVector.exists_int_eq_of_card_eq_one {ν : Fin n → ℚ} (hν : IsNewtonVector ν)
    {i : Fin n} (h : #{j | ν j = ν i} = 1) : ∃ z : ℤ, ν i = z := by
  simpa [h] using hν.exists_int_card_mul_eq i

/-! ### The admissible set -/

/-- The Newton vectors `ν` dominated by an integral vector `μ`, `ν ≼ μ` (`TauCeti.Dominates ν μ`),
that is with the same total slope as `μ` and leading partial sums at most those of `μ`. The
vector `μ` is not sorted. When `μ` is decreasing, the dominant representative of an integral
cocharacter, this is the **admissible set** `B(GL_n, μ)`: the set of Newton vectors of the
`μ`-admissible classes in `B(GL_n)`. For other `μ` it is only the set of Newton vectors dominated
by `μ`. -/
def admissibleNewtonVectors (μ : Fin n → ℤ) : Set (Fin n → ℚ) :=
  {ν | IsNewtonVector ν ∧ Dominates ν fun i ↦ (μ i : ℚ)}

/-- Membership in `TauCeti.admissibleNewtonVectors μ`: a Newton vector `ν` with `ν ≼ μ`. -/
@[simp]
theorem mem_admissibleNewtonVectors {μ : Fin n → ℤ} {ν : Fin n → ℚ} :
    ν ∈ admissibleNewtonVectors μ ↔ IsNewtonVector ν ∧ Dominates ν fun i ↦ (μ i : ℚ) :=
  Iff.rfl

/-- A decreasing integral cocharacter lies in its own admissible set: it is the ordinary class. -/
theorem intCast_mem_admissibleNewtonVectors {μ : Fin n → ℤ} (hμ : Antitone μ) :
    (fun i ↦ (μ i : ℚ)) ∈ admissibleNewtonVectors μ :=
  ⟨isNewtonVector_intCast hμ, Dominates.refl _⟩

/-- **The basic Newton vector.** For a decreasing integral vector `μ`, the constant vector
`(c, …, c)` is a Newton vector dominated by `μ` exactly when `n c` is the total of `μ`. -/
theorem const_mem_admissibleNewtonVectors_iff {μ : Fin n → ℤ} (hμ : Antitone μ) {c : ℚ} :
    (fun _ : Fin n ↦ c) ∈ admissibleNewtonVectors μ ↔ n * c = ((∑ i, μ i : ℤ) : ℚ) := by
  have hμ' : Antitone fun i ↦ (μ i : ℚ) := fun _ _ hij ↦ Int.cast_le.mpr (hμ hij)
  rw [mem_admissibleNewtonVectors, dominates_const_iff_nsmul_eq_sum hμ', nsmul_eq_mul,
    Int.cast_sum, isNewtonVector_const_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨∑ i, μ i, by simpa using h⟩, h⟩⟩

/-- **The basic Newton vector is the minimum of the admissible set.** If `n c` is the total of `μ`,
then the constant vector `(c, …, c)` lies below every member of `TauCeti.admissibleNewtonVectors μ`
in the Newton order. For decreasing `μ` it is itself a member
(`TauCeti.const_mem_admissibleNewtonVectors_iff`). -/
theorem dominates_const_of_mem_admissibleNewtonVectors {μ : Fin n → ℤ} {ν : Fin n → ℚ}
    (hν : ν ∈ admissibleNewtonVectors μ) {c : ℚ} (hc : n * c = ((∑ i, μ i : ℤ) : ℚ)) :
    Dominates (fun _ : Fin n ↦ c) ν := by
  obtain ⟨hN, hdom⟩ := mem_admissibleNewtonVectors.mp hν
  rw [dominates_const_iff_nsmul_eq_sum hN.antitone, nsmul_eq_mul, hc, Int.cast_sum]
  exact (dominates_def.mp hdom).1

/-- **The unique constant admissible Newton vector.** If `n ≠ 0` and `μ` is a decreasing integral
vector, exactly one constant vector lies in `TauCeti.admissibleNewtonVectors μ`. Its entry `c` is
determined by `TauCeti.const_mem_admissibleNewtonVectors_iff`. -/
theorem existsUnique_const_mem_admissibleNewtonVectors {μ : Fin n → ℤ} (hn : n ≠ 0)
    (hμ : Antitone μ) : ∃! c : ℚ, (fun _ : Fin n ↦ c) ∈ admissibleNewtonVectors μ := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨((∑ i, μ i : ℤ) : ℚ) / n, ?_, fun c hc ↦ ?_⟩
  · exact (const_mem_admissibleNewtonVectors_iff hμ).mpr (mul_div_cancel₀ _ hn')
  · rw [eq_div_iff hn', mul_comm]
    exact (const_mem_admissibleNewtonVectors_iff hμ).mp hc

/-- **Finiteness of the admissible set.** For every integral vector `μ`, the set of Newton
vectors `ν ≼ μ` is finite: their coordinates lie between the last and the first coordinates of
`μ`, and in `(1 / n!) ℤ`. For decreasing `μ` this is the admissible set `B(GL_n, μ)`. -/
theorem finite_admissibleNewtonVectors (μ : Fin n → ℤ) : (admissibleNewtonVectors μ).Finite := by
  rcases n with _ | n
  · exact Set.toFinite _
  refine (Set.Finite.pi (t := fun _ ↦ {q : ℚ | q ∈ Set.Icc (μ (Fin.last n) : ℚ) (μ 0) ∧
      ∃ m : ℤ, ((n + 1).factorial : ℚ) * q = m}) fun _ ↦
    finite_setOf_mem_Icc_natCast_mul_eq_intCast (Nat.factorial_ne_zero _) _ _).subset ?_
  rintro ν ⟨hν, hdom⟩ i -
  exact ⟨⟨hdom.apply_last_le_apply hν.antitone i, hdom.apply_le_apply_zero hν.antitone i⟩,
    hν.exists_int_factorial_mul_eq i⟩

/-- **The ordinary class in a product of general linear groups.** Let `ν = (ν_w)_w` be a finite
family of Newton vectors with `ν_w ≼ μ_w` for every `w`. Then
`∑_w ⟨2ρ, ν_w⟩ = ∑_w ⟨2ρ, μ_w⟩` only for `ν_w = μ_w` for every `w`. Since each
`⟨2ρ, ν_w⟩ ≤ ⟨2ρ, μ_w⟩` (`TauCeti.Dominates.twoRhoPairing_le`), for decreasing `μ_w` and the group
`∏_w GL_n` this says that the ordinary class is the only admissible class whose dimension `d_b`
attains the maximum. -/
theorem sum_twoRhoPairing_eq_sum_twoRhoPairing_intCast_iff {W : Type*} [Fintype W]
    {μ : W → Fin n → ℤ} {ν : W → Fin n → ℚ} (hν : ∀ w, ν w ∈ admissibleNewtonVectors (μ w)) :
    ∑ w, twoRhoPairing (ν w) = ∑ w, twoRhoPairing (fun i ↦ (μ w i : ℚ)) ↔
      ν = fun w i ↦ (μ w i : ℚ) :=
  sum_twoRhoPairing_eq_sum_twoRhoPairing_iff fun w ↦ (hν w).2

/-- **`B(GL₂, (1, 0))`.** The admissible set of the cocharacter `(1, 0)` of `GL₂` consists of the
ordinary vector `(1, 0)` and the basic vector `(1/2, 1/2)`. -/
theorem admissibleNewtonVectors_one_zero :
    admissibleNewtonVectors ![1, 0] = {![1, 0], ![1 / 2, 1 / 2]} := by
  ext ν
  simp only [mem_admissibleNewtonVectors, dominates_iff_fin_two, Set.mem_insert_iff,
    Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero]
  constructor
  · rintro ⟨hN, htot, h₀⟩
    have h₁₀ : ν 1 ≤ ν 0 := hN.antitone (Fin.zero_le 1)
    by_cases heq : ν 0 = ν 1
    · -- equal slopes: the basic vector
      right
      ext i
      fin_cases i <;> simp <;> linarith
    · -- distinct slopes: each occurs once, so is an integer, which forces `(1, 0)`
      left
      obtain ⟨z, hz⟩ := hN.exists_int_eq_of_card_eq_one (i := 0)
        (card_eq_one.mpr ⟨0, by ext j; fin_cases j <;> simp [Ne.symm heq]⟩)
      have hz₁ : z ≤ 1 := by exact_mod_cast hz ▸ h₀
      have hz₀ : 0 < z := by exact_mod_cast (show (0 : ℚ) < z by linarith)
      have hν₀ : ν 0 = 1 := by rw [hz, show z = 1 by omega, Int.cast_one]
      ext i
      fin_cases i <;> simp <;> linarith
  · rintro (rfl | rfl)
    · refine ⟨?_, by norm_num, by norm_num⟩
      have : (![1, 0] : Fin 2 → ℚ) = fun i ↦ ((![1, 0] : Fin 2 → ℤ) i : ℚ) := by
        ext i; fin_cases i <;> simp
      rw [this]
      exact isNewtonVector_intCast (by simp [antitone_vecCons])
    · refine ⟨?_, by norm_num, by norm_num⟩
      have : (![1 / 2, 1 / 2] : Fin 2 → ℚ) = fun _ ↦ 1 / 2 := by
        ext i; fin_cases i <;> simp
      rw [this, isNewtonVector_const_iff]
      exact ⟨1, by norm_num⟩

/-! ### Reversal with a change of sign -/

/-- **Reversal with a change of sign preserves Newton vectors.** If `ν` is a Newton vector, then
so is `i ↦ -ν (n - 1 - i)`: the slopes decrease again, and the multiplicity of each slope is
unchanged. -/
theorem IsNewtonVector.neg_comp_rev {ν : Fin n → ℚ} (hν : IsNewtonVector ν) :
    IsNewtonVector fun i ↦ -ν i.rev := by
  refine ⟨fun i j hij ↦ neg_le_neg (hν.antitone (Fin.rev_anti hij)), fun i ↦ ?_⟩
  obtain ⟨z, hz⟩ := hν.exists_int_card_mul_eq i.rev
  -- the reversal matches the indices of the slope `-ν i.rev` with those of the slope `ν i.rev`
  have hcard : #{j : Fin n | -ν j.rev = -ν i.rev} = #{j | ν j = ν i.rev} :=
    card_equiv Fin.revPerm fun j ↦ by simp
  have h2 : (#{j : Fin n | -ν j.rev = -ν i.rev} : ℚ) * ν i.rev = z := by
    rw [hcard]
    exact hz
  refine ⟨-z, ?_⟩
  -- state the goal with the reversed negative written out, so that `rw` finds the multiplicity
  show (#{j : Fin n | -ν j.rev = -ν i.rev} : ℚ) * -ν i.rev = ((-z : ℤ) : ℚ)
  rw [Int.cast_neg, mul_neg, h2]

/-- Reversal with a change of sign is an involution that preserves and reflects Newton vectors:
`ν` is a Newton vector exactly when `i ↦ -ν (n - 1 - i)` is. -/
theorem isNewtonVector_neg_comp_rev_iff {ν : Fin n → ℚ} :
    IsNewtonVector (fun i ↦ -ν i.rev) ↔ IsNewtonVector ν :=
  ⟨fun h ↦ by simpa only [neg_neg, Fin.rev_rev] using h.neg_comp_rev,
    IsNewtonVector.neg_comp_rev⟩

/-- **Reversal with a change of sign transports the admissible set.** A vector `ν` is a Newton
vector dominated by `μ` exactly when `i ↦ -ν (n - 1 - i)` is a Newton vector dominated by
`i ↦ -μ (n - 1 - i)`. -/
theorem neg_comp_rev_mem_admissibleNewtonVectors_iff {μ : Fin n → ℤ} {ν : Fin n → ℚ} :
    (fun i ↦ -ν i.rev) ∈ admissibleNewtonVectors (fun i ↦ -μ i.rev) ↔
      ν ∈ admissibleNewtonVectors μ := by
  rw [mem_admissibleNewtonVectors, mem_admissibleNewtonVectors]
  exact and_congr isNewtonVector_neg_comp_rev_iff
    (by simpa only [Int.cast_neg] using
      dominates_neg_comp_rev_iff (a := ν) (g := fun i ↦ (μ i : ℚ)))

end TauCeti
