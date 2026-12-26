/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.RingTheory.Nullstellensatz
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.RingTheory.MvPolynomial.Line.Restriction
import TauCeti.RingTheory.MvPolynomial.VanishingOnFinset

/-!
# Surfaces of low degree through lines

A line of `Kⁿ` is an affine subspace of `σ → K` whose direction has dimension one, and the zero
set of a polynomial `P` is Mathlib's `MvPolynomial.zeroLocus K (Ideal.span {P})`. A polynomial of
total degree `d` that vanishes at `d + 1` points of a line vanishes on the whole line. This turns
vanishing on lines into finitely many linear conditions, and so gives two basic facts about zero
sets of polynomials of low degree containing given lines, over every field:

* finitely many lines lie in the zero set of a nonzero polynomial of total degree at most `b` as
  soon as `b + 1` times their number is less than `(b + n choose n)`, the dimension of the space of
  polynomials of total degree at most `b`; in particular any three lines of `Kⁿ`, `n ≥ 3`, lie in
  the zero set of a nonzero polynomial of total degree at most two;
* a polynomial that vanishes on more pairwise disjoint sets than its total degree vanishes on
  every line meeting all of them; in particular a polynomial of total degree at most two that
  vanishes on three pairwise disjoint lines vanishes on every line that meets all three.

Together, three pairwise disjoint lines of `Kⁿ`, `n ≥ 3`, lie in the zero set of a nonzero
polynomial of total degree at most two, and that zero set contains every line meeting all three.
Informally, over `ℝ` this is the quadric through three skew lines that is used, for instance, in
Guth and Katz's work on the Erdős distinct distances problem; nothing here proves that the zero set
is a surface.

## Main results

* `MvPolynomial.line_subset_zeroLocus_of_totalDegree_lt_card`: a polynomial vanishing at more
  points of a line than its total degree vanishes on the line.
* `TauCeti.exists_ne_zero_totalDegree_le_lines_subset_zeroLocus`: finitely many lines lie in
  the zero set of a nonzero polynomial of total degree at most `b` when
  `(number of lines) * (b + 1) < (b + n choose n)`.
* `TauCeti.exists_ne_zero_totalDegree_le_two_three_lines_subset_zeroLocus`: for `n ≥ 3`, any three
  lines of `Kⁿ` lie in the zero set of a nonzero polynomial of total degree at most `2`.
* `MvPolynomial.line_subset_zeroLocus_of_pairwise_disjoint`: a polynomial vanishing on pairwise
  disjoint sets, more of them than its total degree, vanishes on every line meeting all of them.

## References

* L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math.
  181 (2015), 155–190.
-/

public section

open Finset Function

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- A polynomial that vanishes at more points of a line than its total degree vanishes at every
point of the line. Here a line is an affine subspace whose direction has dimension one. -/
theorem line_subset_zeroLocus_of_totalDegree_lt_card (P : MvPolynomial σ K)
    {ℓ : AffineSubspace K (σ → K)} (hℓ : Module.finrank K ℓ.direction = 1) {S : Finset (σ → K)}
    (hSℓ : (S : Set (σ → K)) ⊆ ℓ) (hSP : (S : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}))
    (hS : P.totalDegree < #S) : (ℓ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}) := by
  classical
  obtain ⟨p, v, hv, rfl⟩ := AffineSubspace.exists_eq_mk'_span_singleton hℓ
  -- The parameters of the points of `S` on the line `t ↦ t • v +ᵥ p`.
  set T := S.preimage (fun t : K ↦ t • v +ᵥ p) (TauCeti.smul_vadd_left_injective hv p).injOn
  have hT : #S ≤ #T := by
    refine (card_le_card fun x hx ↦ ?_).trans (card_image_le (f := fun t : K ↦ t • v +ᵥ p))
    obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 (hSℓ hx)
    exact mem_image_of_mem _ (mem_preimage.2 hx)
  simp only [zeroLocus_span, Set.subset_def, Set.mem_singleton_iff, forall_eq,
    Set.mem_ofPred_eq, aeval_eq_eval, SetLike.mem_coe] at hSP ⊢
  intro x hx
  obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hx
  -- `eval_eq_zero_of_eval_eq_zero_on_line` parametrises the line as `p + t • v`.
  rw [vadd_eq_add, add_comm]
  refine eval_eq_zero_of_eval_eq_zero_on_line P p v T (hS.trans_le hT) (fun s hs ↦ ?_) t
  rw [add_comm, ← vadd_eq_add]
  exact hSP _ ((mem_preimage (f := fun t : K ↦ t • v +ᵥ p)).1 hs)

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- Finitely many lines of `Kⁿ`, where `n = card σ`, lie in the zero set of a nonzero polynomial of
total degree at most `b` as soon as `b + 1` times their number is less than `(b + n choose n)`,
the dimension of the space of polynomials of total degree at most `b`. The field `K` is
arbitrary. -/
theorem exists_ne_zero_totalDegree_le_lines_subset_zeroLocus [Fintype σ] {ι : Type*} [Fintype ι]
    (ℓ : ι → AffineSubspace K (σ → K)) (hℓ : ∀ i, Module.finrank K (ℓ i).direction = 1) (b : ℕ)
    (hcard : Fintype.card ι * (b + 1) < (b + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ Q.totalDegree ≤ b ∧
      ∀ i, (ℓ i : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
  classical
  -- A set `T` of at most `b + 1` parameters: exactly `b + 1` of them, or all of `K`.
  obtain ⟨T, hTb, hT⟩ : ∃ T : Finset K, #T ≤ b + 1 ∧ (#T = b + 1 ∨ ∀ t, t ∈ T) := by
    by_cases h : ∃ T : Finset K, #T = b + 1
    · obtain ⟨T, hT⟩ := h
      exact ⟨T, hT.le, Or.inl hT⟩
    · have : Finite K := not_infinite_iff_finite.1 fun _ ↦ h (Infinite.exists_subset_card_eq K _)
      have := Fintype.ofFinite K
      refine ⟨univ, ?_, Or.inr mem_univ⟩
      by_contra hlt
      obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := b + 1) (by omega)
      exact h ⟨T, hT⟩
  choose p v hv hpv using fun i ↦ AffineSubspace.exists_eq_mk'_span_singleton (hℓ i)
  -- On each line, the points with parameter in `T`.
  let S : ι → Finset (σ → K) := fun i ↦ T.image fun t ↦ t • v i +ᵥ p i
  have hSℓ (i : ι) : (S i : Set (σ → K)) ⊆ ℓ i := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := mem_image.1 hx
    rw [hpv i]
    exact AffineSubspace.mem_mk'_span_singleton_iff.2 ⟨t, rfl⟩
  obtain ⟨Q, hQ, hQb, hQS⟩ := exists_ne_zero_totalDegree_le_eval_eq_zero (univ.biUnion S) b
    (lt_of_le_of_lt (card_biUnion_le_card_mul _ _ _ fun i _ ↦ card_image_le.trans hTb) hcard)
  have hQS' (i : ι) : (S i : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
    intro x hx
    simpa [zeroLocus_span] using hQS x (mem_biUnion.2 ⟨i, mem_univ _, hx⟩)
  refine ⟨Q, hQ, hQb, fun i ↦ ?_⟩
  rcases hT with hT | hT
  · refine line_subset_zeroLocus_of_totalDegree_lt_card Q (hℓ i) (hSℓ i) (hQS' i) ?_
    rw [card_image_of_injective _ (smul_vadd_left_injective (hv i) (p i)), hT]
    omega
  · -- Every point of the line has its parameter in `T = K`.
    intro x hx
    rw [hpv i] at hx
    obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hx
    exact hQS' i (mem_image_of_mem _ (hT t))

/-- For `n = card σ ≥ 3`, any three lines of `Kⁿ` lie in the zero set of a nonzero polynomial of
total degree at most `2`. This is the case of three lines and degree two of
`TauCeti.exists_ne_zero_totalDegree_le_lines_subset_zeroLocus`, as `3 * 3 < (n + 2 choose 2)`. -/
theorem exists_ne_zero_totalDegree_le_two_three_lines_subset_zeroLocus [Fintype σ]
    (hσ : 3 ≤ Fintype.card σ) {ℓ₁ ℓ₂ ℓ₃ : AffineSubspace K (σ → K)}
    (h₁ : Module.finrank K ℓ₁.direction = 1) (h₂ : Module.finrank K ℓ₂.direction = 1)
    (h₃ : Module.finrank K ℓ₃.direction = 1) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
      (ℓ₁ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) ∧
      (ℓ₂ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) ∧
      (ℓ₃ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
  have hcard : Fintype.card (Fin 3) * (2 + 1) < (2 + Fintype.card σ).choose (Fintype.card σ) := by
    rw [Nat.choose_symm_of_eq_add (add_comm 2 _)]
    calc Fintype.card (Fin 3) * (2 + 1) < Nat.choose 5 2 := by decide
      _ ≤ (2 + Fintype.card σ).choose 2 := Nat.choose_le_choose 2 (by omega)
  obtain ⟨Q, hQ, hQ2, hQℓ⟩ := exists_ne_zero_totalDegree_le_lines_subset_zeroLocus ![ℓ₁, ℓ₂, ℓ₃]
    (fun i ↦ by fin_cases i <;> assumption) 2 hcard
  exact ⟨Q, hQ, hQ2, hQℓ 0, hQℓ 1, hQℓ 2⟩

end TauCeti

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- A polynomial that vanishes on pairwise disjoint sets `s i`, more of them than its total degree,
vanishes on every line that meets all of them. In particular a polynomial of total degree at most
`2` that vanishes on three pairwise disjoint lines vanishes on every line meeting all three. -/
theorem line_subset_zeroLocus_of_pairwise_disjoint {ι : Type*} [Fintype ι] (P : MvPolynomial σ K)
    {s : ι → Set (σ → K)} (hs : Pairwise (Disjoint on s))
    (hsP : ∀ i, s i ⊆ zeroLocus K (Ideal.span {P})) (hP : P.totalDegree < Fintype.card ι)
    {ℓ : AffineSubspace K (σ → K)} (hℓ : Module.finrank K ℓ.direction = 1)
    (hℓs : ∀ i, ((ℓ : Set (σ → K)) ∩ s i).Nonempty) :
    (ℓ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}) := by
  classical
  choose x hxℓ hxs using hℓs
  -- The chosen meeting points are distinct, since the sets `s i` are pairwise disjoint.
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hs hne) (hxs i) (hij ▸ hxs j)
  refine line_subset_zeroLocus_of_totalDegree_lt_card P hℓ (S := univ.image x) ?_ ?_ ?_
  · simpa [Set.range_subset_iff] using hxℓ
  · simpa [Set.range_subset_iff] using fun i ↦ hsP i (hxs i)
  · rwa [card_image_of_injective _ hinj, card_univ]

end MvPolynomial
