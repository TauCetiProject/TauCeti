/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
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

Let `A` be such an algebra and `A → k` a homomorphism to a commutative ring. If its kernel is
maximal then the image of `A` is integral over `ℤ` (`Ideal.IsMaximal.isIntegral_algebraMap_of_ker`).
So the kernel is not maximal when `k` has characteristic zero
(`RingHom.not_isMaximal_ker_algebraMap_of_charZero`), or when the image of `A` has an element
transcendental over a subfield of `k`, in any characteristic
(`RingHom.not_isMaximal_ker_algebraMap_of_transcendental`).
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

/-- Let `A` be a finite-type `ℤ`-algebra. If the kernel of `A → k` is maximal, then the image of `A`
in `k` is integral over `ℤ`. -/
theorem Ideal.IsMaximal.isIntegral_algebraMap_of_ker {A k : Type*} [CommRing A]
    [inst : Algebra ℤ A] [Algebra.FiniteType ℤ A] [CommRing k] [Algebra A k]
    (hk : (RingHom.ker (algebraMap A k)).IsMaximal) (x : A) : IsIntegral ℤ (algebraMap A k x) := by
  -- Use the canonical integer action when passing between the quotient modules.
  cases Subsingleton.elim inst (Ring.toIntAlgebra A)
  have := (RingHom.ker (algebraMap A k)).finite_quotient_of_isMaximal_of_finiteType_int
  have h : IsIntegral ℤ (Ideal.Quotient.mk (RingHom.ker (algebraMap A k)) x) :=
    Algebra.IsIntegral.isIntegral _
  simpa using h.map (RingHom.kerLift (algebraMap A k)).toIntAlgHom

/-- The kernel of a homomorphism from a finite-type `ℤ`-algebra to a ring of characteristic zero is
not maximal. -/
theorem RingHom.not_isMaximal_ker_algebraMap_of_charZero (A k : Type*) [CommRing A]
    [Algebra ℤ A] [Algebra.FiniteType ℤ A] [CommRing k] [CharZero k] [Algebra A k] :
    ¬ (RingHom.ker (algebraMap A k)).IsMaximal := by
  intro hk
  obtain ⟨p, hp, h⟩ :=
    (RingHom.ker (algebraMap A k)).exists_prime_natCast_mem_of_isMaximal_of_finiteType_int
  rw [RingHom.mem_ker, map_natCast, Nat.cast_eq_zero] at h
  exact hp.ne_zero h

/-- The kernel of a homomorphism `A → k` from a finite-type `ℤ`-algebra is not maximal when the
image of some element of `A` is transcendental over a nontrivial ring `F` over which `k` is an
algebra. -/
theorem RingHom.not_isMaximal_ker_algebraMap_of_transcendental {A k : Type*} [CommRing A]
    [Algebra ℤ A] [Algebra.FiniteType ℤ A] [CommRing k] [Algebra A k] (F : Type*) [CommRing F]
    [Nontrivial F] [Algebra F k] {x : A} (hx : Transcendental F (algebraMap A k x)) :
    ¬ (RingHom.ker (algebraMap A k)).IsMaximal := fun hk ↦
  hx (hk.isIntegral_algebraMap_of_ker x).tower_top.isAlgebraic
