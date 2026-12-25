/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ring
public import TauCeti.RingTheory.Jacobson.DimensionLEOne

import Mathlib.Algebra.CharP.Quotient
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.Jacobson.FiniteType

/-!
# Residue fields of finite-type algebras over the integers

The integers are a Jacobson ring (`Int.instIsJacobsonRing`). Consequently, maximal ideals of
finitely generated algebras over the integers have finite residue fields, and so contain a prime
number. An integer that is not nilpotent in such an algebra is nonzero in some residue field, so
the algebra has residue fields of a characteristic different from any given prime that is not
nilpotent in it (`Ideal.exists_isMaximal_charP_quotient_ne_of_finiteType_int`).
-/

public section

/-- The residue field at a maximal ideal of a finite-type `ℤ`-algebra is finite. -/
theorem Ideal.finite_quotient_of_isMaximal_of_finiteType_int {A : Type*} [CommRing A]
    [inst : Algebra ℤ A] [Algebra.FiniteType ℤ A] (P : Ideal A) [P.IsMaximal] :
    Finite (A ⧸ P) := by
  -- Use the canonical integer action when passing between the quotient modules.
  cases Subsingleton.elim inst (Ring.toIntAlgebra A)
  let := Ideal.Quotient.field P
  have hP : (P.under ℤ).IsMaximal := P.isMaximal_under_of_finiteType ℤ
  have : Finite (ℤ ⧸ P.under ℤ) := Ring.HasFiniteQuotients.finiteQuotient
    (Ring.ne_bot_of_isMaximal_of_not_isField hP Int.not_isField)
  have : Module.Finite ℤ (A ⧸ P) := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ P)
  have : Module.Finite (ℤ ⧸ P.under ℤ) (A ⧸ P) := .of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ℤ ⧸ P.under ℤ)

/-- The residue field at a maximal ideal of a finite-type `ℤ`-algebra has prime characteristic. -/
theorem Ideal.exists_prime_charP_quotient_of_isMaximal_of_finiteType_int {A : Type*} [CommRing A]
    [Algebra ℤ A] [Algebra.FiniteType ℤ A] (P : Ideal A) [P.IsMaximal] :
    ∃ p : ℕ, p.Prime ∧ CharP (A ⧸ P) p := by
  have := P.finite_quotient_of_isMaximal_of_finiteType_int
  exact ⟨ringChar (A ⧸ P), CharP.char_is_prime (A ⧸ P) _, inferInstance⟩

/-- Every maximal ideal of a finite-type `ℤ`-algebra contains a prime number. -/
theorem Ideal.exists_prime_natCast_mem_of_isMaximal_of_finiteType_int {A : Type*} [CommRing A]
    [Algebra ℤ A] [Algebra.FiniteType ℤ A] (P : Ideal A) [P.IsMaximal] :
    ∃ p : ℕ, p.Prime ∧ (p : A) ∈ P := by
  obtain ⟨p, hp, _⟩ := P.exists_prime_charP_quotient_of_isMaximal_of_finiteType_int
  exact ⟨p, hp, Ideal.natCast_mem_of_charP_quotient _ P⟩

/-- If a natural number `n` is not nilpotent in a finite-type `ℤ`-algebra, then the algebra has a
residue field whose characteristic is a prime different from `n`. -/
theorem Ideal.exists_isMaximal_charP_quotient_ne_of_finiteType_int {A : Type*} [CommRing A]
    [Algebra ℤ A] [Algebra.FiniteType ℤ A] {n : ℕ} (hn : ¬ IsNilpotent (n : A)) :
    ∃ (P : Ideal A) (p : ℕ), P.IsMaximal ∧ p.Prime ∧ CharP (A ⧸ P) p ∧ p ≠ n := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ)
  have hn' : (n : A) ∉ (⊥ : Ideal A).radical := by
    simpa only [Ideal.mem_radical_iff, Ideal.mem_bot, IsNilpotent] using hn
  obtain ⟨P, ⟨-, hP⟩, hnP⟩ := Ideal.eq_jacobson_iff_notMem.mp
    (IsJacobsonRing.out ‹_› (Ideal.radical_isRadical ⊥)) _ hn'
  obtain ⟨p, hp, _⟩ := P.exists_prime_charP_quotient_of_isMaximal_of_finiteType_int
  exact ⟨P, p, hP, hp, inferInstance, fun h ↦ hnP (h ▸ Ideal.natCast_mem_of_charP_quotient p P)⟩
