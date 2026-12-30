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

The predicate `L2.IsCodedInt`, the order formulas `L2.intEqFormula`, `L2.intLtFormula`,
`L2.intLeFormula`, and the graphs of `+`, `-`, `·`, and `<` on canonical codes are all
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

@[simp] theorem intEq_refl {N : Type w} [L2.Structure N] (m n : N) : IntEq m n m n :=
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

/-- Addition of formal differences respects `IntEq` in both arguments. -/
theorem intEq_add {m₁ n₁ m₁' n₁' m₂ n₂ m₂' n₂' : N}
    (h₁ : IntEq m₁ n₁ m₁' n₁') (h₂ : IntEq m₂ n₂ m₂' n₂') :
    IntEq (add m₁ m₂) (add n₁ n₂) (add m₁' m₂') (add n₁' n₂') := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [intEq_def] at h₁ h₂ ⊢
  simp only [add_eq] at h₁ h₂ ⊢
  calc
    m₁ + m₂ + (n₁' + n₂') = (m₁ + n₁') + (m₂ + n₂') := by ring
    _ = (m₁' + n₁) + (m₂' + n₂) := by rw [h₁, h₂]
    _ = m₁' + m₂' + (n₁ + n₂) := by ring

/-- Swapping coordinates (negation of formal differences) respects `IntEq`. -/
theorem intEq_swap {m₁ n₁ m₂ n₂ : N} (h : IntEq m₁ n₁ m₂ n₂) : IntEq n₁ m₁ n₂ m₂ := by
  rw [intEq_def] at h ⊢
  rw [add_comm hB hI n₁ m₂, add_comm hB hI n₂ m₁]
  exact h.symm

/-- Multiplication of formal differences respects `IntEq` in both arguments. -/
theorem intEq_mul {m₁ n₁ m₁' n₁' m₂ n₂ m₂' n₂' : N}
    (h₁ : IntEq m₁ n₁ m₁' n₁') (h₂ : IntEq m₂ n₂ m₂' n₂') :
    IntEq (add (mul m₁ m₂) (mul n₁ n₂)) (add (mul m₁ n₂) (mul n₁ m₂))
      (add (mul m₁' m₂') (mul n₁' n₂')) (add (mul m₁' n₂') (mul n₁' m₂')) := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  have hleft : ∀ {a₁ b₁ a₁' b₁' a₂ b₂ : N}, IntEq a₁ b₁ a₁' b₁' →
      IntEq (add (mul a₁ a₂) (mul b₁ b₂)) (add (mul a₁ b₂) (mul b₁ a₂))
        (add (mul a₁' a₂) (mul b₁' b₂)) (add (mul a₁' b₂) (mul b₁' a₂)) := by
    intro a₁ b₁ a₁' b₁' a₂ b₂ h
    rw [intEq_def] at h ⊢; simp only [add_eq, mul_eq] at h ⊢
    calc
      a₁ * a₂ + b₁ * b₂ + (a₁' * b₂ + b₁' * a₂) = (a₁ + b₁') * a₂ + (a₁' + b₁) * b₂ := by ring
      _ = (a₁' + b₁) * a₂ + (a₁ + b₁') * b₂ := by rw [h]
      _ = a₁' * a₂ + b₁' * b₂ + (a₁ * b₂ + b₁ * a₂) := by ring
  have hswap : ∀ (a b c d : N),
      add (mul a c) (mul b d) = add (mul c a) (mul d b) ∧
      add (mul a d) (mul b c) = add (mul c b) (mul d a) := fun a b c d =>
    ⟨by rw [mul_comm hB hI a c, mul_comm hB hI b d],
      by rw [mul_comm hB hI a d, mul_comm hB hI b c, add_comm hB hI]⟩
  refine intEq_trans hB hI (hleft h₁) ?_
  have hs₁ := hswap m₁' n₁' m₂ n₂
  have hs₂ := hswap m₁' n₁' m₂' n₂'
  rw [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
  exact hleft h₂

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
  have hle : m ≤ m' ∧ n ≤ n' := by
    rcases h with rfl | rfl
    · rw [zero_eq, _root_.zero_add] at heq
      exact ⟨(le_iff (0 : N) m').mp (by rw [← zero_eq]; exact zero_le hB hI m'),
        heq ▸ _root_.le_add_self⟩
    · rw [zero_eq, _root_.add_zero] at heq
      exact ⟨heq.symm ▸ _root_.le_self_add,
        (le_iff (0 : N) n').mp (by rw [← zero_eq]; exact zero_le hB hI n')⟩
  have hpair : pair m n ≤ pair m' n' := by
    rw [pair_eq, pair_eq]
    exact _root_.add_le_add
      (mul_self_le_mul_self
        ((le_iff (0 : N) _).mp (by rw [← zero_eq]; exact zero_le hB hI _))
        (_root_.add_le_add hle.1 hle.2))
      hle.1
  exact not_lt_of_ge hpair ((lt_iff _ _).mp hlt)

/-- Every pair `(m, n)` is `IntEq`-equivalent to a pair with at least one zero coordinate. -/
private theorem exists_intEq_zero_or_zero (m n : N) :
    ∃ m' n' : N, (m' = zero ∨ n' = zero) ∧ IntEq m n m' n' := by
  rcases le_total hB hI n m with hnm | hmn
  · obtain ⟨d, hd⟩ := (le_iff_exists_add hB hI).mp hnm
    refine ⟨d, zero, .inr rfl, ?_⟩
    rw [intEq_def, add_zero hB, add_comm hB hI d n, hd]
  · obtain ⟨d, hd⟩ := (le_iff_exists_add hB hI).mp hmn
    refine ⟨zero, d, .inl rfl, ?_⟩
    rw [intEq_def, zero_add hB hI, hd]

/-- Every pair `(m, n)` has a unique canonical coded integer representative [S, II.4.1]. -/
theorem existsUnique_isCodedInt (m n : N) :
    ∃! z : N, IsCodedInt z ∧ ∃ m' n' : N, z = pair m' n' ∧ IntEq m n m' n' := by
  obtain ⟨m₀, n₀, hzero, heq₀⟩ := exists_intEq_zero_or_zero hB hI m n
  have hz : IsCodedInt (pair m₀ n₀) ∧
      ∃ m' n' : N, pair m₀ n₀ = pair m' n' ∧ IntEq m n m' n' :=
    ⟨isCodedInt_of_zero_or_zero hB hI hzero, m₀, n₀, rfl, heq₀⟩
  refine ⟨pair m₀ n₀, hz, fun z' hz' => ?_⟩
  obtain ⟨m₁, n₁, h₁, heq₁⟩ := hz.2
  obtain ⟨m₂, n₂, rfl, heq₂⟩ := hz'.2
  have heq₁₂ : IntEq m₁ n₁ m₂ n₂ := intEq_trans hB hI (intEq_symm heq₁) heq₂
  rcases lt_trichotomy hB hI (pair m₂ n₂) (pair m₁ n₁) with hlt | heq | hgt
  · obtain ⟨a, b, hab, hmin⟩ := hz.1
    obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp (h₁.symm.trans hab)
    exact absurd (h₁ ▸ hlt) (hmin (pair m₂ n₂) m₂ n₂ rfl heq₁₂)
  · exact h₁ ▸ heq
  · obtain ⟨a, b, hab, hmin⟩ := hz'.1
    obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp hab
    exact absurd hgt (hmin (pair m₁ n₁) m₁ n₁ rfl (intEq_symm heq₁₂))

/-- The canonical coded integers are precisely the pairs `(m, n)` with `m = 0` or `n = 0`
[S, II.4.1]. -/
theorem isCodedInt_iff_exists_zero_or_zero {z : N} :
    IsCodedInt z ↔ ∃ m n : N, z = pair m n ∧ (m = zero ∨ n = zero) := by
  refine ⟨?_, fun ⟨m, n, hz, h⟩ => hz ▸ isCodedInt_of_zero_or_zero hB hI h⟩
  intro hz
  obtain ⟨m, n, rfl, -⟩ := (isCodedInt_def z).mp hz
  obtain ⟨m', n', hzero, heq⟩ := exists_intEq_zero_or_zero hB hI m n
  have huniq : pair m n = pair m' n' := (existsUnique_isCodedInt hB hI m n).unique
    ⟨hz, m, n, rfl, intEq_refl m n⟩
    ⟨isCodedInt_of_zero_or_zero hB hI hzero, m', n', rfl, heq⟩
  exact ⟨m', n', huniq, hzero⟩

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

/-- `intEqFormula m₁ n₁ m₂ n₂` holds in any `L2.Structure` iff `L2.IntEq` holds of the realized
terms. -/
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

/-- `intLtFormula m₁ n₁ m₂ n₂` holds in any `L2.Structure` iff `L2.IntLt` holds of the realized
terms. -/
@[simp] theorem realize_intLtFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLtFormula m₁ n₁ m₂ n₂).Realize M v xs V Xs ↔
      IntLt (m₁.realize (Sum.elim v xs)) (n₁.realize (Sum.elim v xs))
        (m₂.realize (Sum.elim v xs)) (n₂.realize (Sum.elim v xs)) := by
  simp [intLtFormula_def, intLt_def]

/-- Bounded `Σ⁰₀` formula expressing `L2.IntLe` on open terms. -/
def intLeFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  leFormula (m₁ + n₂) (m₂ + n₁)

theorem intLeFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLeFormula (β := β) (s := s) m₁ n₁ m₂ n₂) = leFormula (m₁ + n₂) (m₂ + n₁) :=
  (rfl)

@[simp] theorem subst_intLeFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLeFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      intLeFormula (m₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (n₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (m₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (n₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [intLeFormula_def, term_add_def]

@[simp] theorem substBoundN_intLeFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin m')) :
    (intLeFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      intLeFormula (m₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (n₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (m₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (n₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [intLeFormula_def, term_add_def]

@[simp] theorem relabel_intLeFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLeFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      intLeFormula (m₁.relabel (Sum.map f id)) (n₁.relabel (Sum.map f id))
        (m₂.relabel (Sum.map f id)) (n₂.relabel (Sum.map f id)) := by
  simp [intLeFormula_def, term_add_def, Term.relabel_eq_subst]

@[simp] theorem renameS_intLeFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLeFormula m₁ n₁ m₂ n₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      intLeFormula m₁ n₁ m₂ n₂ := by
  simp [intLeFormula_def]

@[simp] theorem isSigma00_intLeFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLeFormula (β := β) (s := s) m₁ n₁ m₂ n₂).IsSigma00 := by
  rw [intLeFormula_def]; simp

/-- `intLeFormula m₁ n₁ m₂ n₂` holds in any `L2.Structure` iff `L2.IntLe` holds of the realized
terms. -/
@[simp] theorem realize_intLeFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (m₁ n₁ m₂ n₂ : L2.Term (α ⊕ Fin n)) :
    (intLeFormula m₁ n₁ m₂ n₂).Realize M v xs V Xs ↔
      IntLe (m₁.realize (Sum.elim v xs)) (n₁.realize (Sum.elim v xs))
        (m₂.realize (Sum.elim v xs)) (n₂.realize (Sum.elim v xs)) := by
  simp [intLeFormula_def, intLe_def]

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

/-- In any model of `basicAxioms` and `Σ⁰₀` induction, `isCodedIntFormula t` holds iff the realized
term satisfies `L2.IsCodedInt`. -/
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

@[simp] theorem subst_intAddRelFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intAddRelFormula t₁ t₂ t₃ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      intAddRelFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₃.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [intAddRelFormula_def, term_add_def, Term.subst_liftAt]

@[simp] theorem substBoundN_intAddRelFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (t₁ t₂ t₃ : L2.Term (α ⊕ Fin m')) :
    (intAddRelFormula t₁ t₂ t₃ : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      intAddRelFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₃.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [intAddRelFormula_def, term_add_def, Term.liftAt_add_one 3, Term.liftAt_add_one 2,
    Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_intAddRelFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intAddRelFormula t₁ t₂ t₃ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      intAddRelFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id))
        (t₃.relabel (Sum.map f id)) := by
  simp only [intAddRelFormula_def, SecondOrder.BoundedFormula.relabel_inf,
    relabel_isCodedIntFormula, relabel_exPairFormula, relabel_intEqFormula, term_add_def,
    Term.relabel_eq_subst, Term.subst_functions_apply₂, Function.comp_apply]
  simp only [← Term.relabel_eq_subst]
  rw [Term.relabel_liftAt 2 n f t₂, Term.relabel_liftAt 4 n f t₃]
  simp only [Term.relabel, Sum.map_inr, id_eq]

@[simp] theorem renameS_intAddRelFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intAddRelFormula t₁ t₂ t₃ : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      intAddRelFormula t₁ t₂ t₃ := by
  simp [intAddRelFormula_def]

@[simp] theorem isSigma00_intAddRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intAddRelFormula (β := β) (s := s) t₁ t₂ t₃).IsSigma00 := by
  rw [intAddRelFormula_def]; simp

/-- In any model of `basicAxioms` and `Σ⁰₀` induction, `intAddRelFormula t₁ t₂ t₃` holds iff the
realized terms satisfy `L2.IntAddRel`. -/
@[simp] theorem realize_intAddRelFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intAddRelFormula t₁ t₂ t₃).Realize M v xs V Xs ↔
      IntAddRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs))
        (t₃.realize (Sum.elim v xs)) := by
  rw [intAddRelFormula_def, intAddRel_def]
  simp only [SecondOrder.BoundedFormula.realize_inf, realize_isCodedIntFormula hB hI,
    realize_exPairFormula hB hI, realize_intEqFormula, realize_add, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Term.liftAt_add_one 3,
    Term.liftAt_add_one 2, Term.liftAt_add_one 1, Term.realize_liftAt_one_snoc, and_assoc]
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

@[simp] theorem subst_intNegRelFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intNegRelFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      intNegRelFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [intNegRelFormula_def, Term.subst_liftAt]

@[simp] theorem substBoundN_intNegRelFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (t₁ t₂ : L2.Term (α ⊕ Fin m')) :
    (intNegRelFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      intNegRelFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [intNegRelFormula_def, Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_intNegRelFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intNegRelFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      intNegRelFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := by
  simp only [intNegRelFormula_def, SecondOrder.BoundedFormula.relabel_inf,
    relabel_isCodedIntFormula, relabel_exPairFormula, relabel_intEqFormula]
  rw [Term.relabel_liftAt 2 n f t₂]
  simp [Term.relabel_eq_subst]

@[simp] theorem renameS_intNegRelFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intNegRelFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      intNegRelFormula t₁ t₂ := by
  simp [intNegRelFormula_def]

@[simp] theorem isSigma00_intNegRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intNegRelFormula (β := β) (s := s) t₁ t₂).IsSigma00 := by
  rw [intNegRelFormula_def]; simp

/-- In any model of `basicAxioms` and `Σ⁰₀` induction, `intNegRelFormula t₁ t₂` holds iff the
realized terms satisfy `L2.IntNegRel`. -/
@[simp] theorem realize_intNegRelFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intNegRelFormula t₁ t₂).Realize M v xs V Xs ↔
      IntNegRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [intNegRelFormula_def, intNegRel_def]
  simp only [SecondOrder.BoundedFormula.realize_inf, realize_exPairFormula hB hI,
    realize_isCodedIntFormula hB hI, realize_intEqFormula, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.liftAt_add_one 1, Term.realize_liftAt_one_snoc, and_assoc]
  simp only [exists_and_left]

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

@[simp] theorem subst_intMulRelFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intMulRelFormula t₁ t₂ t₃ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      intMulRelFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₃.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [intMulRelFormula_def, term_add_def, term_mul_def, Term.subst_liftAt]

@[simp] theorem substBoundN_intMulRelFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (t₁ t₂ t₃ : L2.Term (α ⊕ Fin m')) :
    (intMulRelFormula t₁ t₂ t₃ : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      intMulRelFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₃.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [intMulRelFormula_def, term_add_def, term_mul_def, Term.liftAt_add_one 3,
    Term.liftAt_add_one 2, Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_intMulRelFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intMulRelFormula t₁ t₂ t₃ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      intMulRelFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id))
        (t₃.relabel (Sum.map f id)) := by
  simp only [intMulRelFormula_def, SecondOrder.BoundedFormula.relabel_inf,
    relabel_isCodedIntFormula, relabel_exPairFormula, relabel_intEqFormula, term_add_def,
    term_mul_def, Term.relabel_eq_subst, Term.subst_functions_apply₂, Function.comp_apply]
  simp only [← Term.relabel_eq_subst]
  rw [Term.relabel_liftAt 2 n f t₂, Term.relabel_liftAt 4 n f t₃]
  simp only [Term.relabel, Sum.map_inr, id_eq]

@[simp] theorem renameS_intMulRelFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intMulRelFormula t₁ t₂ t₃ : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      intMulRelFormula t₁ t₂ t₃ := by
  simp [intMulRelFormula_def]

@[simp] theorem isSigma00_intMulRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intMulRelFormula (β := β) (s := s) t₁ t₂ t₃).IsSigma00 := by
  rw [intMulRelFormula_def]; simp

/-- In any model of `basicAxioms` and `Σ⁰₀` induction, `intMulRelFormula t₁ t₂ t₃` holds iff the
realized terms satisfy `L2.IntMulRel`. -/
@[simp] theorem realize_intMulRelFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ t₃ : L2.Term (α ⊕ Fin n)) :
    (intMulRelFormula t₁ t₂ t₃).Realize M v xs V Xs ↔
      IntMulRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs))
        (t₃.realize (Sum.elim v xs)) := by
  rw [intMulRelFormula_def, intMulRel_def]
  simp only [SecondOrder.BoundedFormula.realize_inf, realize_isCodedIntFormula hB hI,
    realize_exPairFormula hB hI, realize_intEqFormula, realize_add, realize_mul,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.liftAt_add_one 3, Term.liftAt_add_one 2, Term.liftAt_add_one 1,
    Term.realize_liftAt_one_snoc, and_assoc]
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

@[simp] theorem subst_intLtRelFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intLtRelFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      intLtRelFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [intLtRelFormula_def, Term.subst_liftAt]

@[simp] theorem substBoundN_intLtRelFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (t₁ t₂ : L2.Term (α ⊕ Fin m')) :
    (intLtRelFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      intLtRelFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [intLtRelFormula_def, Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_intLtRelFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intLtRelFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      intLtRelFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := by
  simp only [intLtRelFormula_def, SecondOrder.BoundedFormula.relabel_inf,
    relabel_isCodedIntFormula, relabel_exPairFormula, relabel_intLtFormula]
  rw [Term.relabel_liftAt 2 n f t₂]
  simp [Term.relabel_eq_subst]

@[simp] theorem renameS_intLtRelFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intLtRelFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      intLtRelFormula t₁ t₂ := by
  simp [intLtRelFormula_def]

@[simp] theorem isSigma00_intLtRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intLtRelFormula (β := β) (s := s) t₁ t₂).IsSigma00 := by
  rw [intLtRelFormula_def]; simp

/-- In any model of `basicAxioms` and `Σ⁰₀` induction, `intLtRelFormula t₁ t₂` holds iff the
realized terms satisfy `L2.IntLtRel`. -/
@[simp] theorem realize_intLtRelFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (intLtRelFormula t₁ t₂).Realize M v xs V Xs ↔
      IntLtRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [intLtRelFormula_def, intLtRel_def]
  simp only [SecondOrder.BoundedFormula.realize_inf, realize_exPairFormula hB hI,
    realize_isCodedIntFormula hB hI, realize_intLtFormula, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.liftAt_add_one 1, Term.realize_liftAt_one_snoc, and_assoc]
  simp only [exists_and_left]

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
      ∃ z₁ z₂ z₃ : N, p = pair (pair z₁ z₂) z₃ ∧ IntAddRel z₁ z₂ z₃ :=
  exists_codedSet_pair_pair_rel hB hI hCA (intAddRelFormula (&0) (&1) (&2)) (by simp)
    Fin.elim0 Fin.elim0 fun z₁ z₂ z₃ => by
      simp [BareFormula.Realize, realize_intAddRelFormula hB hI, Fin.snoc]

/-- The graph of integer negation on canonical codes exists as a coded set. -/
theorem exists_codedSet_intNeg_graph :
    ∃ G : CodedSet M, ∀ p : N, p ∈ G ↔
      ∃ z₁ z₂ : N, p = pair z₁ z₂ ∧ IntNegRel z₁ z₂ :=
  exists_codedSet_pair_rel hB hI hCA (intNegRelFormula (&0) (&1)) (by simp)
    Fin.elim0 Fin.elim0 fun z₁ z₂ => by
      simp [BareFormula.Realize, realize_intNegRelFormula hB hI, Fin.snoc]

/-- The graph of integer multiplication on canonical codes exists as a coded set. -/
theorem exists_codedSet_intMul_graph :
    ∃ G : CodedSet M, ∀ p : N, p ∈ G ↔
      ∃ z₁ z₂ z₃ : N, p = pair (pair z₁ z₂) z₃ ∧ IntMulRel z₁ z₂ z₃ :=
  exists_codedSet_pair_pair_rel hB hI hCA (intMulRelFormula (&0) (&1) (&2)) (by simp)
    Fin.elim0 Fin.elim0 fun z₁ z₂ z₃ => by
      simp [BareFormula.Realize, realize_intMulRelFormula hB hI, Fin.snoc]

/-- The strict order relation on canonical coded integers exists as a coded set. -/
theorem exists_codedSet_intLt_graph :
    ∃ G : CodedSet M, ∀ p : N, p ∈ G ↔
      ∃ z₁ z₂ : N, p = pair z₁ z₂ ∧ IntLtRel z₁ z₂ :=
  exists_codedSet_pair_rel hB hI hCA (intLtRelFormula (&0) (&1)) (by simp)
    Fin.elim0 Fin.elim0 fun z₁ z₂ => by
      simp [BareFormula.Realize, realize_intLtRelFormula hB hI, Fin.snoc]

end CodedSets

end TauCeti.SecondOrderArithmetic.L2
