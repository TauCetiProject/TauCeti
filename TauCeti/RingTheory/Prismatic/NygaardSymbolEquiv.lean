/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSymbolRange

/-!
# Polynomial presentation of the Nygaard graded ring

For a principal ideal with regular generator `d`, the graded comparison embeds the
full Nygaard graded ring in `(B/(d))[X]`. A surjection onto the residue ring and a
lift of `d` modulo `d²` suffice for it to be an isomorphism. If `φ(e) = d` then
`eⁿ a` represents the monomial with coefficient `φ(a) mod d` and exponent `n`.

This gives the multiplicative graded comparison of Bhatt and Scholze, Theorem 12.2,
over a perfect prism itself after choosing an orientation.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial

variable {B : Type*} [CommRing B] (φ : B →+* B) {d : B} (hd : IsRegular d)

local notation "π" => Ideal.Quotient.mk (span {(d : B)})
local notation "N" => filtration φ (span {(d : B)})

/-- The divided Frobenius ring map for the Nygaard filtration itself. -/
@[expose] def symbol : (N).AssociatedGraded →+* (B ⧸ span {d})[X] :=
  gradedSymbol φ hd N (fun _ ↦ by rw [filtration_ideal])

theorem symbol_injective : Function.Injective (symbol φ hd) :=
  (gradedSymbol_injective_iff φ hd N (fun _ ↦ by rw [filtration_ideal])).mpr filtration_ideal

/-- The image is graded. A polynomial lifts if and only if all its monomials lift. -/
theorem mem_range_symbol_iff (P : (B ⧸ span {d})[X]) :
    P ∈ (symbol φ hd).range ↔ ∀ n, monomial n (P.coeff n) ∈ (symbol φ hd).range := by
  simp only [symbol, mem_range_gradedSymbol_iff φ hd N _ P, monomial_mem_range_gradedSymbol_iff]

/-- Lifting a monomial of degree `n` amounts to a single congruence modulo `dⁿ⁺¹`.
The congruence forces the candidate to belong to the correct Nygaard step. -/
theorem monomial_mk_mem_range_symbol_iff (n : ℕ) (y : B) :
    monomial n (π y) ∈ (symbol φ hd).range ↔
      ∃ x, φ x - d ^ n * y ∈ span {d} ^ (n + 1) := by
  rw [symbol, monomial_mem_range_gradedSymbol_iff, mk_mem_range_grDividedFrobeniusOfLE_iff,
    filtration_ideal]
  refine ⟨fun ⟨x, _, h⟩ ↦ ⟨x, h⟩, ?_⟩
  rintro ⟨x, hx⟩
  refine ⟨x, ?_, hx⟩
  rw [mem_fil_iff, ← sub_add_cancel (φ x) (d ^ n * y)]
  refine add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) hx) ?_
  rw [span_singleton_pow, mem_span_singleton]
  exact dvd_mul_right _ _


/-- No exact lift of the generator is needed for surjectivity. -/
theorem symbol_surjective_iff :
    Function.Surjective (symbol φ hd) ↔
      Function.Surjective ((π).comp φ) ∧ ∃ e, φ e - d ∈ span {d} ^ 2 := by
  rw [symbol, gradedSymbol_surjective_iff, filtration_ideal]
  refine and_congr_right fun _ ↦ ⟨fun ⟨e, _, h⟩ ↦ ⟨e, h⟩, ?_⟩
  rintro ⟨e, he⟩
  refine ⟨e, ?_, he⟩
  rw [fil_one, mem_comap, ← sub_add_cancel (φ e) d]
  exact add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) he) (mem_span_singleton_self d)

/-- The polynomial presentation under the degree-zero and degree-one lifting tests. -/
def symbolEquivOfLift (h₀ : Function.Surjective ((π).comp φ))
    (h₁ : ∃ e, φ e - d ∈ span {d} ^ 2) :
    (N).AssociatedGraded ≃+* (B ⧸ span {d})[X] :=
  RingEquiv.ofBijective (symbol φ hd)
    ⟨symbol_injective φ hd, (symbol_surjective_iff φ hd).mpr ⟨h₀, h₁⟩⟩

@[simp]
theorem symbolEquivOfLift_apply (h₀ : Function.Surjective ((π).comp φ))
    (h₁ : ∃ e, φ e - d ∈ span {d} ^ 2) (x : (N).AssociatedGraded) :
    symbolEquivOfLift φ hd h₀ h₁ x = symbol φ hd x := (rfl)

/-- Surjective endomorphisms satisfy both lifting tests. In particular this applies
to the Frobenius automorphism of an oriented perfect prism. -/
def symbolEquiv (hφ : Function.Surjective φ) :
    (N).AssociatedGraded ≃+* (B ⧸ span {d})[X] :=
  symbolEquivOfLift φ hd ((Ideal.Quotient.mk_surjective).comp hφ) <| by
    obtain ⟨e, he⟩ := hφ d
    exact ⟨e, by rw [he, sub_self]; exact zero_mem _⟩

@[simp]
theorem symbolEquiv_apply (hφ : Function.Surjective φ) (x : (N).AssociatedGraded) :
    symbolEquiv φ hd hφ x = symbol φ hd x := (rfl)

/-- An exact lift of `d` gives a lift of every monomial with coefficient in the
residue image. This does not need surjectivity of the endomorphism. -/
theorem symbol_of_pow_mul {e : B} (he : φ e = d) (n : ℕ) (a : B) :
    let x : (N).ideal n := ⟨e ^ n * a, by
      rw [filtration_ideal, mem_fil_span_singleton_iff, map_mul, map_pow, he]
      exact dvd_mul_right _ _⟩
    symbol φ hd (DirectSum.of (N).GradedPiece n (x : (N).GradedPiece n)) =
      monomial n (π (φ a)) := by
  intro x
  rw [symbol, gradedSymbol_of]
  let h : ∀ i, (N).ideal i ≤ fil φ (span {d}) i := fun _ ↦ by rw [filtration_ideal]
  change monomial n (grDividedFrobeniusOfLE φ hd (N).ideal h n (Submodule.Quotient.mk x)) = _
  rw [grDividedFrobeniusOfLE_mk, Ideal.Quotient.mk_eq_mk]
  exact congrArg (fun b ↦ monomial n (π b)) (dividedFrobenius_pow_mul hd he n a _)

/-- The inverse comparison on a monomial, for any choices of lifts of the generator
and the coefficient. -/
theorem symbolEquiv_symm_monomial (hφ : Function.Surjective φ)
    {e : B} (he : φ e = d) (n : ℕ) (a : B) :
    let x : (N).ideal n := ⟨e ^ n * a, by
      rw [filtration_ideal, mem_fil_span_singleton_iff, map_mul, map_pow, he]
      exact dvd_mul_right _ _⟩
    (symbolEquiv φ hd hφ).symm (monomial n (π (φ a))) =
      DirectSum.of (N).GradedPiece n (x : (N).GradedPiece n) := by
  apply (symbolEquiv φ hd hφ).symm_apply_eq.mpr
  exact (symbol_of_pow_mul φ hd he n a).symm

end TauCeti.Prismatic.Nygaard
