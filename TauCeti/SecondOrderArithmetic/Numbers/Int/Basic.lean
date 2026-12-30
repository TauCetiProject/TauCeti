/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Pairing
import Mathlib.Tactic.Ring
import TauCeti.ModelTheory.Semantics

/-!
# Canonical codes and `Σ⁰₀`-definability of integers in models of `RCA₀`

This file formalizes the coding of integers `ℤ` inside an arbitrary model of the basic arithmetic
axioms and `Σ⁰₀` induction (and `Σ⁰₀` comprehension for coded-set existence, hence every model of
`RCA₀`) [S, II.4.1].

Pairs `(m, n)` encoded by the quadratic pairing map `L2.pair m n` represent formal differences
`m - n` modulo `L2.IntEq m₁ n₁ m₂ n₂` (`m₁ + n₂ = m₂ + n₁`). A code `z` satisfies `L2.IsCodedInt z`
when it is a `<`-minimal representative of its equivalence class. In any model of `basicAxioms` and
`Σ⁰₀` induction, the canonical codes are precisely the pairs `L2.pair m n` with `m = 0 ∨ n = 0`
(`L2.isCodedInt_iff_exists_zero_or_zero`), and every pair `(m, n)` has a unique canonical code
(`L2.existsUnique_isCodedInt`).

The predicate `L2.IsCodedInt` and the graphs of `+`, `-`, `·`, and `<` on canonical codes are all
`Σ⁰₀`-definable (`L2.isCodedIntFormula`, `L2.intAddRelFormula`, `L2.intNegRelFormula`,
`L2.intMulRelFormula`, `L2.intLtRelFormula`), built via `L2.exPairFormula` from
`TauCeti.SecondOrderArithmetic.Coding.Pairing`, and therefore exist as coded sets in any model of
`basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.4.1.
-/

public section

universe u' u'' v' v'' w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-! ### Equivalence relation, order, and canonical codes -/

/-- Integer equivalence `(m₁, n₁) =_ℤ (m₂, n₂)` given by `m₁ + n₂ = m₂ + n₁` [S, II.4.1]. -/
def IntEq {N : Type w} [L2.Structure N] (m₁ n₁ m₂ n₂ : N) : Prop :=
  add m₁ n₂ = add m₂ n₁

theorem intEq_def {N : Type w} [L2.Structure N] (m₁ n₁ m₂ n₂ : N) :
    IntEq m₁ n₁ m₂ n₂ ↔ add m₁ n₂ = add m₂ n₁ :=
  (Iff.rfl)

theorem intEq_refl {N : Type w} [L2.Structure N] (m n : N) : IntEq m n m n :=
  (intEq_def m n m n).mpr rfl

theorem intEq_symm {N : Type w} [L2.Structure N] {m₁ n₁ m₂ n₂ : N}
    (h : IntEq m₁ n₁ m₂ n₂) : IntEq m₂ n₂ m₁ n₁ :=
  (intEq_def _ _ _ _).mpr ((intEq_def _ _ _ _).mp h).symm

/-- Integer strict order `(m₁, n₁) <_ℤ (m₂, n₂)` given by `m₁ + n₂ < m₂ + n₁`. -/
def IntLt {N : Type w} [L2.Structure N] (m₁ n₁ m₂ n₂ : N) : Prop :=
  lt (add m₁ n₂) (add m₂ n₁)

theorem intLt_def {N : Type w} [L2.Structure N] (m₁ n₁ m₂ n₂ : N) :
    IntLt m₁ n₁ m₂ n₂ ↔ lt (add m₁ n₂) (add m₂ n₁) :=
  (Iff.rfl)

/-- Integer non-strict order `(m₁, n₁) ≤_ℤ (m₂, n₂)` given by `m₁ + n₂ ≤ m₂ + n₁`. -/
def IntLe {N : Type w} [L2.Structure N] (m₁ n₁ m₂ n₂ : N) : Prop :=
  le (add m₁ n₂) (add m₂ n₁)

theorem intLe_def {N : Type w} [L2.Structure N] (m₁ n₁ m₂ n₂ : N) :
    IntLe m₁ n₁ m₂ n₂ ↔ le (add m₁ n₂) (add m₂ n₁) :=
  (Iff.rfl)

theorem intLe_iff_intLt_or_intEq {N : Type w} [L2.Structure N] (m₁ n₁ m₂ n₂ : N) :
    IntLe m₁ n₁ m₂ n₂ ↔ IntLt m₁ n₁ m₂ n₂ ∨ IntEq m₁ n₁ m₂ n₂ := by
  rw [intLe_def, intLt_def, intEq_def, le_def]

/-- `z` is a canonical coded integer if it is a `<`-minimal pair code `L2.pair m n` in its
`IntEq`-equivalence class [S, II.4.1]. -/
def IsCodedInt {N : Type w} [L2.Structure N] (z : N) : Prop :=
  ∃ m n : N, z = pair m n ∧
    ∀ z' m' n' : N, z' = pair m' n' → IntEq m n m' n' → ¬ lt z' z

theorem isCodedInt_def {N : Type w} [L2.Structure N] (z : N) :
    IsCodedInt z ↔
      ∃ m n : N, z = pair m n ∧
        ∀ z' m' n' : N, z' = pair m' n' → IntEq m n m' n' → ¬ lt z' z :=
  (Iff.rfl)

/-- `L2.pair 0 0` is a canonical coded integer in any model of `basicAxioms`. -/
theorem isCodedInt_zero {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) : IsCodedInt (pair (zero : N) zero) := by
  refine ⟨zero, zero, rfl, fun z' _ _ _ _ => ?_⟩
  rw [pair_def, add_zero hB, add_zero hB, mul_zero hB]
  exact not_lt_zero hB z'

section IntOrderProps

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- `IntEq` is transitive in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem intEq_trans {m₁ n₁ m₂ n₂ m₃ n₃ : N}
    (h₁₂ : IntEq m₁ n₁ m₂ n₂) (h₂₃ : IntEq m₂ n₂ m₃ n₃) : IntEq m₁ n₁ m₃ n₃ := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [intEq_def] at h₁₂ h₂₃ ⊢
  simp only [add_eq] at h₁₂ h₂₃ ⊢
  apply add_right_cancel hB hI (z := add m₂ n₂)
  simp only [add_eq]
  calc
    m₁ + n₃ + (m₂ + n₂) = (m₁ + n₂) + (m₂ + n₃) := by ring
    _ = (m₂ + n₁) + (m₃ + n₂) := by rw [h₁₂, h₂₃]
    _ = m₃ + n₁ + (m₂ + n₂) := by ring

/-- `IntLt` is irreflexive. -/
theorem intLt_irrefl (m n : N) : ¬ IntLt m n m n :=
  lt_irrefl hB hI _

/-- `IntLt` is transitive. -/
theorem intLt_trans {m₁ n₁ m₂ n₂ m₃ n₃ : N}
    (h₁₂ : IntLt m₁ n₁ m₂ n₂) (h₂₃ : IntLt m₂ n₂ m₃ n₃) : IntLt m₁ n₁ m₃ n₃ := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [intLt_def] at h₁₂ h₂₃ ⊢
  simp only [lt_iff, add_eq] at h₁₂ h₂₃ ⊢
  have hsum : m₁ + n₂ + (m₂ + n₃) < m₂ + n₁ + (m₃ + n₂) := _root_.add_lt_add h₁₂ h₂₃
  rw [show m₁ + n₂ + (m₂ + n₃) = m₁ + n₃ + (m₂ + n₂) by ring,
    show m₂ + n₁ + (m₃ + n₂) = m₃ + n₁ + (m₂ + n₂) by ring] at hsum
  exact _root_.lt_of_add_lt_add_right hsum

/-- `IntLt` respects `IntEq` in both arguments. -/
theorem intLt_congr {m₁ n₁ m₁' n₁' m₂ n₂ m₂' n₂' : N}
    (h₁ : IntEq m₁ n₁ m₁' n₁') (h₂ : IntEq m₂ n₂ m₂' n₂') :
    IntLt m₁ n₁ m₂ n₂ ↔ IntLt m₁' n₁' m₂' n₂' := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [intEq_def] at h₁ h₂
  simp only [intLt_def, lt_iff, add_eq] at h₁ h₂ ⊢
  have hL : m₁ + n₂ + (n₁' + n₂') = m₁' + n₂' + (n₁ + n₂) := by
    calc
      m₁ + n₂ + (n₁' + n₂') = (m₁ + n₁') + (n₂ + n₂') := by ring
      _ = (m₁' + n₁) + (n₂ + n₂') := by rw [h₁]
      _ = m₁' + n₂' + (n₁ + n₂) := by ring
  have hR : m₂ + n₁ + (n₁' + n₂') = m₂' + n₁' + (n₁ + n₂) := by
    calc
      m₂ + n₁ + (n₁' + n₂') = (m₂ + n₂') + (n₁ + n₁') := by ring
      _ = (m₂' + n₂) + (n₁ + n₁') := by rw [h₂]
      _ = m₂' + n₁' + (n₁ + n₂) := by ring
  rw [← _root_.add_lt_add_iff_right (n₁' + n₂'), hL, hR, _root_.add_lt_add_iff_right]

/-- `IntLt` satisfies trichotomy modulo `IntEq`. -/
theorem intLt_trichotomy (m₁ n₁ m₂ n₂ : N) :
    IntLt m₁ n₁ m₂ n₂ ∨ IntEq m₁ n₁ m₂ n₂ ∨ IntLt m₂ n₂ m₁ n₁ :=
  lt_trichotomy hB hI (add m₁ n₂) (add m₂ n₁)

/-- A pair `(m, n)` with `m = 0` or `n = 0` is `<`-minimal in its `IntEq`-class. -/
theorem isCodedInt_of_zero_or_zero {m n : N} (h : m = zero ∨ n = zero) :
    IsCodedInt (pair m n) := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  have : CanonicallyOrderedAdd N := canonicallyOrderedAdd hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  refine ⟨m, n, rfl, fun z' m' n' hz' heq hlt => ?_⟩
  subst hz'
  rw [intEq_def] at heq
  simp only [add_eq] at heq
  rcases h with rfl | rfl
  · rw [zero_eq, _root_.zero_add] at heq
    have hsum : (0 : N) + n ≤ m' + n' := by
      rw [heq, _root_.zero_add, ← _root_.add_assoc]; exact _root_.le_add_self
    rcases _root_.lt_or_eq_of_le hsum with hgt | hsum_eq
    · exact lt_asymm hB hI hlt (pair_lt_pair_of_add_lt_add hB hI (by simpa using hgt))
    · have hm' : m' = 0 := by
        rw [heq, _root_.zero_add] at hsum_eq
        have h1 : (0 : N) + n = (m' + m') + n := by
          rw [_root_.zero_add]; exact hsum_eq.trans (by ring)
        have h2 : m' + m' = 0 := (_root_.add_right_cancel h1).symm
        exact _root_.le_antisymm (h2 ▸ _root_.le_self_add)
          ((L2.le_iff (0 : N) m').mp (by rw [← zero_eq]; exact zero_le hB hI m'))
      have hn' : n' = n := by rw [hm', _root_.zero_add] at heq; exact heq
      rw [hm', hn', zero_eq] at hlt
      exact lt_irrefl hB hI _ hlt
  · rw [zero_eq, _root_.add_zero] at heq
    have hsum : m + (0 : N) ≤ m' + n' := by
      rw [← heq, _root_.add_zero, _root_.add_assoc]; exact _root_.le_self_add
    rcases _root_.lt_or_eq_of_le hsum with hgt | hsum_eq
    · exact lt_asymm hB hI hlt (pair_lt_pair_of_add_lt_add hB hI (by simpa using hgt))
    · have hn' : n' = 0 := by
        rw [← heq, _root_.add_zero] at hsum_eq
        have h1 : m + (0 : N) = m + (n' + n') := by
          rw [_root_.add_zero]; exact hsum_eq.trans (by ring)
        have h2 : n' + n' = 0 := (_root_.add_left_cancel h1).symm
        exact _root_.le_antisymm (h2 ▸ _root_.le_self_add)
          ((L2.le_iff (0 : N) n').mp (by rw [← zero_eq]; exact zero_le hB hI n'))
      have hm' : m' = m := by rw [hn', _root_.add_zero] at heq; exact heq.symm
      rw [hm', hn', zero_eq] at hlt
      exact lt_irrefl hB hI _ hlt

/-- The canonical coded integers are precisely the pairs `(m, n)` with `m = 0` or `n = 0`
[S, II.4.1]. -/
theorem isCodedInt_iff_exists_zero_or_zero {z : N} :
    IsCodedInt z ↔ ∃ m n : N, z = pair m n ∧ (m = zero ∨ n = zero) := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  have : CanonicallyOrderedAdd N := canonicallyOrderedAdd hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  refine ⟨?_, fun ⟨m, n, hz, h⟩ => hz ▸ isCodedInt_of_zero_or_zero hB hI h⟩
  rintro ⟨m, n, rfl, hmin⟩
  rcases le_total hB hI n m with hnm | hmn
  · obtain ⟨d, hd⟩ := (le_iff_exists_add hB hI).mp hnm
    refine ⟨m, n, rfl, .inr ?_⟩
    by_contra hn
    have hpos : (0 : N) < n := (lt_iff _ _).mp (by simpa using zero_lt_of_ne_zero hB hI hn)
    have hsum : lt (add d zero) (add m n) := by
      simp only [lt_iff, add_eq, zero_eq]; simp only [add_eq] at hd
      rw [hd, _root_.add_zero, show n + d + n = d + (n + n) by ring]
      exact lt_add_of_pos_right d (add_pos hpos hpos)
    exact hmin (pair d zero) d zero rfl
      (by rw [intEq_def]; simp only [add_eq, zero_eq]; simp only [add_eq] at hd; rw [hd]; ring)
      (pair_lt_pair_of_add_lt_add hB hI hsum)
  · obtain ⟨d, hd⟩ := (le_iff_exists_add hB hI).mp hmn
    refine ⟨m, n, rfl, .inl ?_⟩
    by_contra hm
    have hpos : (0 : N) < m := (lt_iff _ _).mp (by simpa using zero_lt_of_ne_zero hB hI hm)
    have hsum : lt (add zero d) (add m n) := by
      simp only [lt_iff, add_eq, zero_eq]; simp only [add_eq] at hd
      rw [hd, _root_.zero_add, show m + (m + d) = d + (m + m) by ring]
      exact lt_add_of_pos_right d (add_pos hpos hpos)
    exact hmin (pair zero d) zero d rfl
      (by rw [intEq_def]; simp only [add_eq, zero_eq]; simp only [add_eq] at hd; rw [hd]; ring)
      (pair_lt_pair_of_add_lt_add hB hI hsum)

/-- Every pair `(m, n)` has a unique canonical coded integer representative [S, II.4.1]. -/
theorem existsUnique_isCodedInt (m n : N) :
    ∃! z : N, IsCodedInt z ∧ ∃ m' n' : N, z = pair m' n' ∧ IntEq m n m' n' := by
  have hex : ∃ z : N, IsCodedInt z ∧ ∃ m' n' : N, z = pair m' n' ∧ IntEq m n m' n' := by
    rcases le_total hB hI n m with hnm | hmn
    · obtain ⟨d, hd⟩ := (le_iff_exists_add hB hI).mp hnm
      refine ⟨pair d zero, isCodedInt_of_zero_or_zero hB hI (.inr rfl), d, zero, rfl, ?_⟩
      rw [intEq_def, add_zero hB, add_comm hB hI d n, hd]
    · obtain ⟨d, hd⟩ := (le_iff_exists_add hB hI).mp hmn
      refine ⟨pair zero d, isCodedInt_of_zero_or_zero hB hI (.inl rfl), zero, d, rfl, ?_⟩
      rw [intEq_def, zero_add hB hI, hd]
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, hz, fun z' hz' => ?_⟩
  obtain ⟨m₁, n₁, rfl, heq₁⟩ := hz.2
  obtain ⟨m₂, n₂, rfl, heq₂⟩ := hz'.2
  have heq₁₂ : IntEq m₁ n₁ m₂ n₂ := intEq_trans hB hI (intEq_symm heq₁) heq₂
  rcases lt_trichotomy hB hI (pair m₂ n₂) (pair m₁ n₁) with hlt | heq | hgt
  · obtain ⟨a, b, hab, hmin⟩ := hz.1
    obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp hab
    exact absurd hlt (hmin (pair m₂ n₂) m₂ n₂ rfl heq₁₂)
  · exact heq
  · obtain ⟨a, b, hab, hmin⟩ := hz'.1
    obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp hab
    exact absurd hgt (hmin (pair m₁ n₁) m₁ n₁ rfl (intEq_symm heq₁₂))

end IntOrderProps

/-! ### Semantic operation relations on canonical codes -/

/-- Graph relation for addition on canonical coded integers. -/
def IntAddRel {N : Type w} [L2.Structure N] (z₁ z₂ z₃ : N) : Prop :=
  IsCodedInt z₁ ∧ IsCodedInt z₂ ∧ IsCodedInt z₃ ∧
    ∃ m₁ n₁ m₂ n₂ m₃ n₃ : N, z₁ = pair m₁ n₁ ∧ z₂ = pair m₂ n₂ ∧ z₃ = pair m₃ n₃ ∧
      IntEq (add m₁ m₂) (add n₁ n₂) m₃ n₃

theorem intAddRel_def {N : Type w} [L2.Structure N] (z₁ z₂ z₃ : N) :
    IntAddRel z₁ z₂ z₃ ↔
      IsCodedInt z₁ ∧ IsCodedInt z₂ ∧ IsCodedInt z₃ ∧
        ∃ m₁ n₁ m₂ n₂ m₃ n₃ : N, z₁ = pair m₁ n₁ ∧ z₂ = pair m₂ n₂ ∧ z₃ = pair m₃ n₃ ∧
          IntEq (add m₁ m₂) (add n₁ n₂) m₃ n₃ :=
  (Iff.rfl)

/-- Graph relation for negation on canonical coded integers. -/
def IntNegRel {N : Type w} [L2.Structure N] (z₁ z₂ : N) : Prop :=
  IsCodedInt z₁ ∧ IsCodedInt z₂ ∧
    ∃ m₁ n₁ m₂ n₂ : N, z₁ = pair m₁ n₁ ∧ z₂ = pair m₂ n₂ ∧ IntEq n₁ m₁ m₂ n₂

theorem intNegRel_def {N : Type w} [L2.Structure N] (z₁ z₂ : N) :
    IntNegRel z₁ z₂ ↔
      IsCodedInt z₁ ∧ IsCodedInt z₂ ∧
        ∃ m₁ n₁ m₂ n₂ : N, z₁ = pair m₁ n₁ ∧ z₂ = pair m₂ n₂ ∧ IntEq n₁ m₁ m₂ n₂ :=
  (Iff.rfl)

/-- Graph relation for multiplication on canonical coded integers. -/
def IntMulRel {N : Type w} [L2.Structure N] (z₁ z₂ z₃ : N) : Prop :=
  IsCodedInt z₁ ∧ IsCodedInt z₂ ∧ IsCodedInt z₃ ∧
    ∃ m₁ n₁ m₂ n₂ m₃ n₃ : N, z₁ = pair m₁ n₁ ∧ z₂ = pair m₂ n₂ ∧ z₃ = pair m₃ n₃ ∧
      IntEq (add (mul m₁ m₂) (mul n₁ n₂)) (add (mul m₁ n₂) (mul n₁ m₂)) m₃ n₃

theorem intMulRel_def {N : Type w} [L2.Structure N] (z₁ z₂ z₃ : N) :
    IntMulRel z₁ z₂ z₃ ↔
      IsCodedInt z₁ ∧ IsCodedInt z₂ ∧ IsCodedInt z₃ ∧
        ∃ m₁ n₁ m₂ n₂ m₃ n₃ : N, z₁ = pair m₁ n₁ ∧ z₂ = pair m₂ n₂ ∧ z₃ = pair m₃ n₃ ∧
          IntEq (add (mul m₁ m₂) (mul n₁ n₂)) (add (mul m₁ n₂) (mul n₁ m₂)) m₃ n₃ :=
  (Iff.rfl)

/-- Strict order relation on canonical coded integers. -/
def IntLtRel {N : Type w} [L2.Structure N] (z₁ z₂ : N) : Prop :=
  IsCodedInt z₁ ∧ IsCodedInt z₂ ∧
    ∃ m₁ n₁ m₂ n₂ : N, z₁ = pair m₁ n₁ ∧ z₂ = pair m₂ n₂ ∧ IntLt m₁ n₁ m₂ n₂

theorem intLtRel_def {N : Type w} [L2.Structure N] (z₁ z₂ : N) :
    IntLtRel z₁ z₂ ↔
      IsCodedInt z₁ ∧ IsCodedInt z₂ ∧
        ∃ m₁ n₁ m₂ n₂ : N, z₁ = pair m₁ n₁ ∧ z₂ = pair m₂ n₂ ∧ IntLt m₁ n₁ m₂ n₂ :=
  (Iff.rfl)

/-! ### Bounded `Σ⁰₀` formulas and coded-set existence -/

/-- Bounded `Σ⁰₀` formula expressing `L2.IntEq` on open terms. -/
def intEqFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  .equal (m₁ + n₂) (m₂ + n₁)

theorem intEqFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intEqFormula (β := β) (s := s) m₁ n₁ m₂ n₂) = .equal (m₁ + n₂) (m₂ + n₁) :=
  (rfl)

@[simp] theorem subst_intEqFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intEqFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      intEqFormula (m₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (n₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (m₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (n₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [intEqFormula_def, term_add_def]

@[simp] theorem substBoundN_intEqFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin m')) :
    (intEqFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      intEqFormula (m₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (n₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (m₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (n₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [intEqFormula_def, term_add_def]

@[simp] theorem relabel_intEqFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intEqFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      intEqFormula (m₁.relabel (Sum.map f id)) (n₁.relabel (Sum.map f id))
        (m₂.relabel (Sum.map f id)) (n₂.relabel (Sum.map f id)) := by
  simp [intEqFormula_def, term_add_def, Term.relabel_eq_subst]

@[simp] theorem renameS_intEqFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intEqFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      intEqFormula m₁ n₁ m₂ n₂ := by
  simp [intEqFormula_def]

@[simp] theorem isSigma00_intEqFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intEqFormula (β := β) (s := s) m₁ n₁ m₂ n₂).IsSigma00 := by
  rw [intEqFormula_def]; simp

@[simp] theorem realize_intEqFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intEqFormula m₁ n₁ m₂ n₂).Realize M v xs V Xs ↔
      IntEq (m₁.realize (Sum.elim v xs)) (n₁.realize (Sum.elim v xs))
        (m₂.realize (Sum.elim v xs)) (n₂.realize (Sum.elim v xs)) := by
  simp [intEqFormula_def, intEq_def]

/-- Bounded `Σ⁰₀` formula expressing `L2.IntLt` on open terms. -/
def intLtFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  ltFormula (m₁ + n₂) (m₂ + n₁)

theorem intLtFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLtFormula (β := β) (s := s) m₁ n₁ m₂ n₂) = ltFormula (m₁ + n₂) (m₂ + n₁) :=
  (rfl)

@[simp] theorem subst_intLtFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLtFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      intLtFormula (m₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (n₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (m₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (n₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [intLtFormula_def, term_add_def]

@[simp] theorem substBoundN_intLtFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin m')) :
    (intLtFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      intLtFormula (m₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (n₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (m₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (n₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [intLtFormula_def, term_add_def]

@[simp] theorem relabel_intLtFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLtFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      intLtFormula (m₁.relabel (Sum.map f id)) (n₁.relabel (Sum.map f id))
        (m₂.relabel (Sum.map f id)) (n₂.relabel (Sum.map f id)) := by
  simp [intLtFormula_def, term_add_def, Term.relabel_eq_subst]

@[simp] theorem renameS_intLtFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLtFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      intLtFormula m₁ n₁ m₂ n₂ := by
  simp [intLtFormula_def]

@[simp] theorem isSigma00_intLtFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLtFormula (β := β) (s := s) m₁ n₁ m₂ n₂).IsSigma00 := by
  rw [intLtFormula_def]; simp

@[simp] theorem realize_intLtFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLtFormula m₁ n₁ m₂ n₂).Realize M v xs V Xs ↔
      IntLt (m₁.realize (Sum.elim v xs)) (n₁.realize (Sum.elim v xs))
        (m₂.realize (Sum.elim v xs)) (n₂.realize (Sum.elim v xs)) := by
  simp [intLtFormula_def, intLt_def]

/-- Bounded `Σ⁰₀` formula expressing `L2.IsCodedInt t` via `m = 0 ∨ n = 0`. -/
def isCodedIntFormula {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  exPairFormula t
    (.equal (&(Fin.last n).castSucc) 0 ⊔ .equal (&(Fin.last (n + 1))) 0)

theorem isCodedIntFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n)) :
    (isCodedIntFormula (β := β) (s := s) t) =
      exPairFormula t
        (.equal (&(Fin.last n).castSucc) 0 ⊔ .equal (&(Fin.last (n + 1))) 0) :=
  (rfl)

@[simp] theorem subst_isCodedIntFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t : L2.Term (α ⊕ Fin n)) :
    (isCodedIntFormula t : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      isCodedIntFormula (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isCodedIntFormula_def, term_zero_def]

@[simp] theorem substBoundN_isCodedIntFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (t : L2.Term (α ⊕ Fin m')) :
    (isCodedIntFormula t : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      isCodedIntFormula (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isCodedIntFormula_def, term_zero_def]

@[simp] theorem relabel_isCodedIntFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (t : L2.Term (α ⊕ Fin n)) :
    (isCodedIntFormula t : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      isCodedIntFormula (t.relabel (Sum.map f id)) := by
  simp [isCodedIntFormula_def, term_zero_def, Term.relabel_eq_subst]

@[simp] theorem renameS_isCodedIntFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t : L2.Term (α ⊕ Fin n)) :
    (isCodedIntFormula t : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      isCodedIntFormula t := by
  simp [isCodedIntFormula_def]

@[simp] theorem isSigma00_isCodedIntFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t : L2.Term (α ⊕ Fin n)) :
    (isCodedIntFormula (β := β) (s := s) t).IsSigma00 := by
  rw [isCodedIntFormula_def]; simp

@[simp] theorem realize_isCodedIntFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) :
    (isCodedIntFormula t).Realize M v xs V Xs ↔ IsCodedInt (t.realize (Sum.elim v xs)) := by
  rw [isCodedIntFormula_def, realize_exPairFormula hB hI,
    isCodedInt_iff_exists_zero_or_zero hB hI]
  simp

/-- Bounded `Σ⁰₀` formula expressing `L2.IntAddRel t₁ t₂ t₃`. -/
def intAddRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  isCodedIntFormula t₁ ⊓ isCodedIntFormula t₂ ⊓ isCodedIntFormula t₃ ⊓
    exPairFormula t₁ (exPairFormula (t₂.liftAt 2 n) (exPairFormula (t₃.liftAt 4 n)
      (intEqFormula
        (&(Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc +
          &(Fin.last (n + 2)).castSucc.castSucc.castSucc)
        (&(Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc +
          &(Fin.last (n + 3)).castSucc.castSucc)
        (&(Fin.last (n + 4)).castSucc) (&(Fin.last (n + 5))))))

theorem intAddRelFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intAddRelFormula (β := β) (s := s) t₁ t₂ t₃) =
      isCodedIntFormula t₁ ⊓ isCodedIntFormula t₂ ⊓ isCodedIntFormula t₃ ⊓
        exPairFormula t₁ (exPairFormula (t₂.liftAt 2 n) (exPairFormula (t₃.liftAt 4 n)
          (intEqFormula
            (&(Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc +
              &(Fin.last (n + 2)).castSucc.castSucc.castSucc)
            (&(Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc +
              &(Fin.last (n + 3)).castSucc.castSucc)
            (&(Fin.last (n + 4)).castSucc) (&(Fin.last (n + 5)))))) :=
  (rfl)

@[simp] theorem isSigma00_intAddRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intAddRelFormula (β := β) (s := s) t₁ t₂ t₃).IsSigma00 := by
  rw [intAddRelFormula_def]; simp

@[simp] theorem realize_intAddRelFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intAddRelFormula t₁ t₂ t₃).Realize M v xs V Xs ↔
      IntAddRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs))
        (t₃.realize (Sum.elim v xs)) := by
  have hcast : ∀ (a b c d : N),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d) ∘ Fin.castAdd 4 = xs := by
    intro a b c d; funext i; simp only [Function.comp_apply, Fin.snoc_castAdd]
    exact Fin.snoc_castSucc (α := fun _ => N) a xs i
  rw [intAddRelFormula_def, intAddRel_def]
  simp only [SecondOrder.BoundedFormula.realize_inf, realize_isCodedIntFormula hB hI,
    realize_exPairFormula hB hI, realize_intEqFormula, realize_add, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 2), Term.realize_liftAt_self (k := 4),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, hcast, and_assoc]
  simp only [exists_and_left]

/-- Bounded `Σ⁰₀` formula expressing `L2.IntNegRel t₁ t₂`. -/
def intNegRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  isCodedIntFormula t₁ ⊓ isCodedIntFormula t₂ ⊓
    exPairFormula t₁ (exPairFormula (t₂.liftAt 2 n)
      (intEqFormula (&(Fin.last (n + 1)).castSucc.castSucc)
        (&(Fin.last n).castSucc.castSucc.castSucc)
        (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3)))))

theorem intNegRelFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intNegRelFormula (β := β) (s := s) t₁ t₂) =
      isCodedIntFormula t₁ ⊓ isCodedIntFormula t₂ ⊓
        exPairFormula t₁ (exPairFormula (t₂.liftAt 2 n)
          (intEqFormula (&(Fin.last (n + 1)).castSucc.castSucc)
            (&(Fin.last n).castSucc.castSucc.castSucc)
            (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3))))) :=
  (rfl)

@[simp] theorem isSigma00_intNegRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intNegRelFormula (β := β) (s := s) t₁ t₂).IsSigma00 := by
  rw [intNegRelFormula_def]; simp

@[simp] theorem realize_intNegRelFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intNegRelFormula t₁ t₂).Realize M v xs V Xs ↔
      IntNegRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [intNegRelFormula_def, intNegRel_def]
  simp [realize_exPairFormula hB hI, realize_isCodedIntFormula hB hI,
    Term.realize_liftAt_self (k := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, and_assoc]

/-- Bounded `Σ⁰₀` formula expressing `L2.IntMulRel t₁ t₂ t₃`. -/
def intMulRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  isCodedIntFormula t₁ ⊓ isCodedIntFormula t₂ ⊓ isCodedIntFormula t₃ ⊓
    exPairFormula t₁ (exPairFormula (t₂.liftAt 2 n) (exPairFormula (t₃.liftAt 4 n)
      (intEqFormula
        (&(Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc *
            &(Fin.last (n + 2)).castSucc.castSucc.castSucc +
          &(Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc *
            &(Fin.last (n + 3)).castSucc.castSucc)
        (&(Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc *
            &(Fin.last (n + 3)).castSucc.castSucc +
          &(Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc *
            &(Fin.last (n + 2)).castSucc.castSucc.castSucc)
        (&(Fin.last (n + 4)).castSucc) (&(Fin.last (n + 5))))))

theorem intMulRelFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intMulRelFormula (β := β) (s := s) t₁ t₂ t₃) =
      isCodedIntFormula t₁ ⊓ isCodedIntFormula t₂ ⊓ isCodedIntFormula t₃ ⊓
        exPairFormula t₁ (exPairFormula (t₂.liftAt 2 n) (exPairFormula (t₃.liftAt 4 n)
          (intEqFormula
            (&(Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc *
                &(Fin.last (n + 2)).castSucc.castSucc.castSucc +
              &(Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc *
                &(Fin.last (n + 3)).castSucc.castSucc)
            (&(Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc *
                &(Fin.last (n + 3)).castSucc.castSucc +
              &(Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc *
                &(Fin.last (n + 2)).castSucc.castSucc.castSucc)
            (&(Fin.last (n + 4)).castSucc) (&(Fin.last (n + 5)))))) :=
  (rfl)

@[simp] theorem isSigma00_intMulRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intMulRelFormula (β := β) (s := s) t₁ t₂ t₃).IsSigma00 := by
  rw [intMulRelFormula_def]; simp

@[simp] theorem realize_intMulRelFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intMulRelFormula t₁ t₂ t₃).Realize M v xs V Xs ↔
      IntMulRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs))
        (t₃.realize (Sum.elim v xs)) := by
  have hcast : ∀ (a b c d : N),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d) ∘ Fin.castAdd 4 = xs := by
    intro a b c d; funext i; simp only [Function.comp_apply, Fin.snoc_castAdd]
    exact Fin.snoc_castSucc (α := fun _ => N) a xs i
  rw [intMulRelFormula_def, intMulRel_def]
  simp only [SecondOrder.BoundedFormula.realize_inf, realize_isCodedIntFormula hB hI,
    realize_exPairFormula hB hI, realize_intEqFormula, realize_add, realize_mul,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 2), Term.realize_liftAt_self (k := 4),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, hcast, and_assoc]
  simp only [exists_and_left]

/-- Bounded `Σ⁰₀` formula expressing `L2.IntLtRel t₁ t₂`. -/
def intLtRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  isCodedIntFormula t₁ ⊓ isCodedIntFormula t₂ ⊓
    exPairFormula t₁ (exPairFormula (t₂.liftAt 2 n)
      (intLtFormula (&(Fin.last n).castSucc.castSucc.castSucc)
        (&(Fin.last (n + 1)).castSucc.castSucc)
        (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3)))))

theorem intLtRelFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intLtRelFormula (β := β) (s := s) t₁ t₂) =
      isCodedIntFormula t₁ ⊓ isCodedIntFormula t₂ ⊓
        exPairFormula t₁ (exPairFormula (t₂.liftAt 2 n)
          (intLtFormula (&(Fin.last n).castSucc.castSucc.castSucc)
            (&(Fin.last (n + 1)).castSucc.castSucc)
            (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3))))) :=
  (rfl)

@[simp] theorem isSigma00_intLtRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intLtRelFormula (β := β) (s := s) t₁ t₂).IsSigma00 := by
  rw [intLtRelFormula_def]; simp

@[simp] theorem realize_intLtRelFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intLtRelFormula t₁ t₂).Realize M v xs V Xs ↔
      IntLtRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [intLtRelFormula_def, intLtRel_def]
  simp [realize_exPairFormula hB hI, realize_isCodedIntFormula hB hI,
    Term.realize_liftAt_self (k := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, and_assoc]

section CodedSets

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
include hB hI hCA

/-- The set of canonical coded integers exists in any model of `basicAxioms`, `Σ⁰₀` induction, and
`Σ⁰₀` comprehension [S, II.4.1]. -/
theorem exists_codedSet_isCodedInt :
    ∃ Z : CodedSet M, ∀ z : N, z ∈ Z ↔ IsCodedInt z := by
  let φ : BareFormula L2 1 0 := isCodedIntFormula (&0)
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨Z, hZ⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
  exact ⟨Z, fun z => by
    simpa [φ, BareFormula.Realize, realize_isCodedIntFormula hB hI, Fin.snoc] using hZ z⟩

/-- The graph of integer addition on canonical codes exists as a coded set. -/
theorem exists_codedSet_intAdd_graph :
    ∃ G : CodedSet M, ∀ p : N, p ∈ G ↔
      ∃ z₁ z₂ z₃ : N, p = pair (pair z₁ z₂) z₃ ∧ IntAddRel z₁ z₂ z₃ := by
  let φ : BareFormula L2 1 0 :=
    exPairFormula (&0) (exPairFormula (&1) (intAddRelFormula (&3) (&4) (&2)))
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨G, hG⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
  refine ⟨G, fun p => (hG p).trans ?_⟩
  simp only [φ, BareFormula.Realize, realize_exPairFormula hB hI, realize_intAddRelFormula hB hI]
  constructor
  · rintro ⟨w, z₃, hp, z₁, z₂, hw, hrel⟩
    exact ⟨z₁, z₂, z₃, by simpa [Fin.snoc] using hw ▸ hp, by simpa [Fin.snoc] using hrel⟩
  · rintro ⟨z₁, z₂, z₃, hp, hrel⟩
    exact ⟨pair z₁ z₂, z₃, by simpa [Fin.snoc] using hp,
      z₁, z₂, by simp [Fin.snoc], by simpa [Fin.snoc] using hrel⟩

/-- The graph of integer negation on canonical codes exists as a coded set. -/
theorem exists_codedSet_intNeg_graph :
    ∃ G : CodedSet M, ∀ p : N, p ∈ G ↔
      ∃ z₁ z₂ : N, p = pair z₁ z₂ ∧ IntNegRel z₁ z₂ := by
  let φ : BareFormula L2 1 0 := exPairFormula (&0) (intNegRelFormula (&1) (&2))
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨G, hG⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
  refine ⟨G, fun p => (hG p).trans ?_⟩
  simp [φ, BareFormula.Realize, realize_exPairFormula hB hI, realize_intNegRelFormula hB hI,
    Fin.snoc]

/-- The graph of integer multiplication on canonical codes exists as a coded set. -/
theorem exists_codedSet_intMul_graph :
    ∃ G : CodedSet M, ∀ p : N, p ∈ G ↔
      ∃ z₁ z₂ z₃ : N, p = pair (pair z₁ z₂) z₃ ∧ IntMulRel z₁ z₂ z₃ := by
  let φ : BareFormula L2 1 0 :=
    exPairFormula (&0) (exPairFormula (&1) (intMulRelFormula (&3) (&4) (&2)))
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨G, hG⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
  refine ⟨G, fun p => (hG p).trans ?_⟩
  simp only [φ, BareFormula.Realize, realize_exPairFormula hB hI, realize_intMulRelFormula hB hI]
  constructor
  · rintro ⟨w, z₃, hp, z₁, z₂, hw, hrel⟩
    exact ⟨z₁, z₂, z₃, by simpa [Fin.snoc] using hw ▸ hp, by simpa [Fin.snoc] using hrel⟩
  · rintro ⟨z₁, z₂, z₃, hp, hrel⟩
    exact ⟨pair z₁ z₂, z₃, by simpa [Fin.snoc] using hp,
      z₁, z₂, by simp [Fin.snoc], by simpa [Fin.snoc] using hrel⟩

/-- The strict order relation on canonical coded integers exists as a coded set. -/
theorem exists_codedSet_intLt_graph :
    ∃ G : CodedSet M, ∀ p : N, p ∈ G ↔
      ∃ z₁ z₂ : N, p = pair z₁ z₂ ∧ IntLtRel z₁ z₂ := by
  let φ : BareFormula L2 1 0 := exPairFormula (&0) (intLtRelFormula (&1) (&2))
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨G, hG⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
  refine ⟨G, fun p => (hG p).trans ?_⟩
  simp [φ, BareFormula.Realize, realize_exPairFormula hB hI, realize_intLtRelFormula hB hI,
    Fin.snoc]

end CodedSets

end TauCeti.SecondOrderArithmetic.L2
