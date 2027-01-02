/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSymbol

/-!
# The image of the graded divided Frobenius ring map

Surjectivity of the entire polynomial comparison can be tested in degrees zero
and one. The first test asks for surjectivity of the endomorphism after reduction,
the second for a lift of the generator modulo its square in filtration degree one.
In particular, for perfect prisms one obtains an isomorphism of graded rings after
choosing a regular generator, as predicted by Bhatt and Scholze, Theorem 12.2.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial

variable {B : Type*} [CommRing B] (φ : B →+* B) {d : B} (hd : IsRegular d)
  (F : AlgFiltration B) (hF : ∀ n, F.ideal n ≤ fil φ (span {d}) n)

local notation "γ" => grDividedFrobeniusOfLE φ hd F.ideal hF
local notation "Φ" => gradedSymbol φ hd F hF
local notation "π" => Ideal.Quotient.mk (span {(d : B)})

/-- The degree-`n` image can be tested without division by a congruence one step deeper. -/
theorem mk_mem_range_grDividedFrobeniusOfLE_iff (n : ℕ) (y : B) :
    π y ∈ Set.range (γ n) ↔ ∃ x ∈ F.ideal n, φ x - d ^ n * y ∈ span {d} ^ (n + 1) := by
  have he (x : F.ideal n) :
      γ n (Submodule.Quotient.mk x) = π y ↔
        φ x - d ^ n * y ∈ span {d} ^ (n + 1) := by
    rw [grDividedFrobeniusOfLE_mk, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq,
      span_singleton_pow, mem_span_singleton, mem_span_singleton]
    have hx := pow_mul_dividedFrobenius hd (φ := φ) (i := n) ⟨x, hF n x.property⟩
    change _ = φ x at hx
    rw [← hx, ← mul_sub, pow_succ, (hd.pow n).left.dvd_cancel_left]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨x, x.property, (he x).mp hz⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨_, (he ⟨x, hx⟩).mpr hxy⟩

/-- Each monomial has a homogeneous preimage whenever it has a preimage. -/
theorem monomial_mem_range_gradedSymbol_iff (n : ℕ) (a : B ⧸ span {d}) :
    monomial n a ∈ (Φ).range ↔ a ∈ Set.range (γ n) := by
  constructor
  · intro h
    have h' := (mem_range_gradedSymbol_iff φ hd F hF _).mp h n
    rwa [coeff_monomial, Finsupp.single_eq_same] at h'
  · rintro ⟨x, rfl⟩
    exact ⟨DirectSum.of F.GradedPiece n x, gradedSymbol_of φ hd F hF n x⟩

/-- Degree zero sees exactly the endomorphism followed by reduction modulo the generator. -/
theorem C_mem_range_gradedSymbol_iff (a : B ⧸ span {d}) :
    C a ∈ (Φ).range ↔ a ∈ Set.range ((π).comp φ) := by
  rw [← monomial_zero_left, monomial_mem_range_gradedSymbol_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [grDividedFrobeniusOfLE_mk, dividedFrobenius_zero_apply, Ideal.Quotient.mk_eq_mk] at hz
    exact ⟨x, hz⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Submodule.Quotient.mk (⟨x, by simp [F.ideal_zero]⟩ : F.ideal 0), ?_⟩
    rw [grDividedFrobeniusOfLE_mk, dividedFrobenius_zero_apply]
    rfl

/-- The variable lifts precisely when the generator lifts modulo its square. -/
theorem X_mem_range_gradedSymbol_iff :
    X ∈ (Φ).range ↔ ∃ x ∈ F.ideal 1, φ x - d ∈ span {d} ^ 2 := by
  have h := monomial_mem_range_gradedSymbol_iff φ hd F hF 1 (π 1)
  rw [mk_mem_range_grDividedFrobeniusOfLE_iff, ← C_mul_X_pow_eq_monomial, map_one, map_one,
    one_mul, pow_one, pow_one, mul_one] at h
  exact h

/-- It suffices to lift constants and the degree-one variable. -/
theorem gradedSymbol_surjective_iff :
    Function.Surjective (Φ) ↔ Function.Surjective ((π).comp φ) ∧
      ∃ x ∈ F.ideal 1, φ x - d ∈ span {d} ^ 2 := by
  constructor
  · intro h
    exact ⟨fun a ↦ (C_mem_range_gradedSymbol_iff φ hd F hF a).mp (h _),
      (X_mem_range_gradedSymbol_iff φ hd F hF).mp (h _)⟩
  rintro ⟨h₀, h₁⟩ P
  change P ∈ (Φ).range
  induction P using Polynomial.induction_on' with
  | add p q hp hq => exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact mul_mem ((C_mem_range_gradedSymbol_iff φ hd F hF a).mpr (h₀ a))
      (pow_mem ((X_mem_range_gradedSymbol_iff φ hd F hF).mpr h₁) n)

end TauCeti.Prismatic.Nygaard
