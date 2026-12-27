/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Arithmetic
import TauCeti.ModelTheory.Semantics

/-!
# Divisibility and relative primality in models of `RCA₀`

This file develops elementary divisibility theory in models of the basic arithmetic axioms and
`Σ⁰₀` induction, together with the fact that for each `k`, a positive `m` divisible by `1, …, k`
(every `t` with `0 < t ≤ k`) gives a pairwise relatively prime finite prefix `m(i + 1) + 1` indexed
by `i ≤ k` (all `i < j ≤ k`, in particular `i < k`), used for Gödel's `β`-encoding of finite sets
[S, II.2.3–II.2.4]:

* `L2.dvd` and its bounded `Σ⁰₀` formula `L2.dvdFormula`.
* `L2.RelPrime m₁ m₂` (`m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ ∀ n, m₂ ∣ m₁ · n → m₂ ∣ n`) and its bounded `Σ⁰₀`
  formula `L2.relPrimeFormula`.
* `L2.exists_bezout`, `L2.relPrime_iff_exists_bezout`, `L2.relPrime_comm`, and
  `L2.relPrime_iff_common_dvd`, proved via `Σ⁰₀` minimization.
* `L2.relPrime_mul_add_one_of_dvd_range`, `L2.exists_dvd_range` (using `Σ⁰₁` induction), and
  `L2.exists_pairwise_relPrime_mul_add_one` [S, II.2.4].

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§II.2.3–II.2.4.
-/

public section

universe u' u'' v' v'' w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-! ### Divisibility -/

/-- Divisibility `m ∣ n` in an `L2.Structure`: `∃ q, m · q = n`. -/
def dvd {N : Type w} [L2.Structure N] (m n : N) : Prop :=
  ∃ q : N, mul m q = n

theorem dvd_def {N : Type w} [L2.Structure N] (m n : N) :
    dvd m n ↔ ∃ q : N, mul m q = n :=
  (Iff.rfl)

/-- In a `CompatibleArith` semigroup, `L2.dvd` agrees with `Dvd.dvd`. -/
@[simp] theorem dvd_iff {M : Type w} [Zero M] [One M] [Add M] [Semigroup M] [LT M]
    [CompatibleArith M] (m n : M) : dvd m n ↔ m ∣ n := by
  simp only [dvd_def, mul_eq, Dvd.dvd, eq_comm]

/-- Bounded `Σ⁰₀` formula expressing `L2.dvd` on open terms. -/
def dvdFormula {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  exLtN (t₂ + 1) (.equal (t₁.liftAt 1 n * &(Fin.last n)) (t₂.liftAt 1 n))

theorem dvdFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (dvdFormula (β := β) (s := s) t₁ t₂) =
      exLtN (t₂ + 1) (.equal (t₁.liftAt 1 n * &(Fin.last n)) (t₂.liftAt 1 n)) :=
  (rfl)

/-- Free number-variable substitution commutes with `dvdFormula`. -/
@[simp] theorem subst_dvdFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (dvdFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      dvdFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [dvdFormula_def, term_one_def, term_add_def, term_mul_def, Term.subst_liftAt]

/-- Bound number-variable substitution commutes with `dvdFormula`. -/
@[simp] theorem substBoundN_dvdFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t₁ t₂ : L2.Term (α ⊕ Fin m)) :
    (dvdFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      dvdFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [dvdFormula_def, term_one_def, term_add_def, term_mul_def,
    Term.subst_liftAt_one_self_liftSubst]

/-- Relabelling free variables commutes with `dvdFormula`. -/
@[simp] theorem relabel_dvdFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (dvdFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      dvdFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := by
  simp [dvdFormula_def, term_one_def, term_add_def, term_mul_def, Term.liftAt_one_self,
    Term.relabel_eq_subst, Function.comp_def]

/-- Renaming bound set variables leaves `dvdFormula` unchanged. -/
@[simp] theorem renameS_dvdFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (dvdFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ = dvdFormula t₁ t₂ := by
  simp [dvdFormula_def]

/-- `dvdFormula` is a `Σ⁰₀` formula. -/
@[simp] theorem isSigma00_dvdFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (dvdFormula (β := β) (s := s) t₁ t₂).IsSigma00 := by
  rw [dvdFormula_def]
  simp

section Divisibility

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- A divisor of a nonzero element is bounded by it. -/
theorem le_of_dvd {d a : N} (ha : a ≠ zero) (h : dvd d a) : le d a := by
  obtain ⟨q, rfl⟩ := h
  exact le_mul_of_ne_zero_right hB hI fun hq => ha (hq ▸ mul_zero hB d)

/-- Bounded characterization of divisibility: `m ∣ n ↔ ∃ q < n + 1, m · q = n`. -/
theorem dvd_iff_exists_lt_mul {m n : N} :
    dvd m n ↔ ∃ q : N, lt q (add n one) ∧ mul m q = n := by
  refine ⟨?_, fun ⟨q, _, hq⟩ => ⟨q, hq⟩⟩
  rintro ⟨q, rfl⟩
  by_cases hn : mul m q = zero
  · exact ⟨zero, by rw [hn]; exact lt_add_one hB zero, by rw [mul_zero hB, hn]⟩
  · exact ⟨q, (lt_add_one_iff hB).mpr (le_of_dvd hB hI hn ⟨m, mul_comm hB hI q m⟩), rfl⟩

/-- `dvdFormula` realizes `L2.dvd` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
@[simp] theorem realize_dvdFormula {α : Type u'} {β : Type v'} {n s : ℕ} {v : α → N}
    {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (dvdFormula t₁ t₂).Realize M v xs V Xs ↔
      dvd (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [dvdFormula_def]
  simp [dvd_iff_exists_lt_mul hB hI]

/-- Divisibility is reflexive. -/
theorem dvd_refl (a : N) : dvd a a :=
  ⟨one, mul_one hB hI a⟩

/-- Divisibility is transitive. -/
theorem dvd_trans {a b c : N} (hab : dvd a b) (hbc : dvd b c) : dvd a c := by
  obtain ⟨q₁, rfl⟩ := hab
  obtain ⟨q₂, rfl⟩ := hbc
  exact ⟨mul q₁ q₂, (mul_assoc hB hI a q₁ q₂).symm⟩

/-- If `d ∣ a`, then `d ∣ a + b ↔ d ∣ b`. -/
theorem dvd_add_right {d a b : N} (ha : dvd d a) : dvd d (add a b) ↔ dvd d b := by
  refine ⟨fun hab => ?_, fun ⟨q₂, hq₂⟩ => ?_⟩
  · by_cases hd : d = zero
    · subst hd
      obtain ⟨q₁, hq₁⟩ := ha
      obtain ⟨q₂, hq₂⟩ := hab
      rw [zero_mul hB hI] at hq₁ hq₂
      rw [← hq₁, zero_add hB hI] at hq₂
      exact ⟨zero, by rw [zero_mul hB hI, hq₂]⟩
    · obtain ⟨q₁, hq₁⟩ := ha
      obtain ⟨q₂, hq₂⟩ := hab
      have hmul : le (mul d q₁) (mul d q₂) := by
        rw [hq₁, hq₂]; exact le_add_right hB hI a b
      have hqle : le q₁ q₂ := (not_lt hB hI).mp fun hlt =>
        lt_irrefl hB hI _ (lt_of_le_of_lt hB hI hmul
          (mul_lt_mul_of_pos_left hB hI hlt (zero_lt_of_ne_zero hB hI hd)))
      obtain ⟨k, hk⟩ := (le_iff_exists_add hB hI).mp hqle
      refine ⟨k, add_left_cancel hB hI (z := mul d q₁) ?_⟩
      rw [← mul_add hB hI, ← hk, hq₂, hq₁]
  · obtain ⟨q₁, hq₁⟩ := ha
    exact ⟨add q₁ q₂, by rw [mul_add hB hI, hq₁, hq₂]⟩

/-- The only divisor of `1` is `1`. -/
theorem dvd_one_iff {d : N} : dvd d one ↔ d = one := by
  refine ⟨fun h => ?_, by rintro rfl; exact dvd_refl hB hI one⟩
  have hd0 : d ≠ zero := by
    rintro rfl; obtain ⟨q, hq⟩ := h; rw [zero_mul hB hI] at hq; exact one_ne_zero hB hq.symm
  have h1d : le one d := by
    have := (add_one_le_iff hB hI).mpr (zero_lt_of_ne_zero hB hI hd0)
    rwa [zero_add hB hI] at this
  exact le_antisymm hB hI (le_of_dvd hB hI (one_ne_zero hB) h) h1d

end Divisibility

/-! ### Relative primality and Bézout's identity -/

/-- `m₁` is prime relative to `m₂`: both are nonzero and `m₂ ∣ m₁ · n → m₂ ∣ n` [S, II.2.3]. -/
def RelPrime {N : Type w} [L2.Structure N] (m₁ m₂ : N) : Prop :=
  m₁ ≠ zero ∧ m₂ ≠ zero ∧ ∀ n : N, dvd m₂ (mul m₁ n) → dvd m₂ n

theorem relPrime_def {N : Type w} [L2.Structure N] (m₁ m₂ : N) :
    RelPrime m₁ m₂ ↔ m₁ ≠ zero ∧ m₂ ≠ zero ∧ ∀ n : N, dvd m₂ (mul m₁ n) → dvd m₂ n :=
  (Iff.rfl)

/-- Bounded `Σ⁰₀` formula expressing `L2.RelPrime` via common divisors. -/
def relPrimeFormula {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ((∼(t₁ =' 0) : SecondOrder.BoundedFormula L2 α β n s) ⊓ ∼(t₂ =' 0)) ⊓
    allLtN (t₁ + 1)
      (dvdFormula (&(Fin.last n)) (t₁.liftAt 1 n) ⟹
        dvdFormula (&(Fin.last n)) (t₂.liftAt 1 n) ⟹
        (&(Fin.last n) =' 1))

theorem relPrimeFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (relPrimeFormula (β := β) (s := s) t₁ t₂) =
      ((∼(t₁ =' 0) : SecondOrder.BoundedFormula L2 α β n s) ⊓ ∼(t₂ =' 0)) ⊓
        allLtN (t₁ + 1)
          (dvdFormula (&(Fin.last n)) (t₁.liftAt 1 n) ⟹
            dvdFormula (&(Fin.last n)) (t₂.liftAt 1 n) ⟹
            (&(Fin.last n) =' 1)) :=
  (rfl)

/-- Free number-variable substitution commutes with `relPrimeFormula`. -/
@[simp] theorem subst_relPrimeFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (relPrimeFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      relPrimeFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [relPrimeFormula_def, term_zero_def, term_one_def, term_add_def, Term.subst_liftAt]

/-- Bound number-variable substitution commutes with `relPrimeFormula`. -/
@[simp] theorem substBoundN_relPrimeFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t₁ t₂ : L2.Term (α ⊕ Fin m)) :
    (relPrimeFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      relPrimeFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [relPrimeFormula_def, term_zero_def, term_one_def, term_add_def,
    Term.subst_liftAt_one_self_liftSubst]

/-- Relabelling free variables commutes with `relPrimeFormula`. -/
@[simp] theorem relabel_relPrimeFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (relPrimeFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      relPrimeFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := by
  simp [relPrimeFormula_def, term_zero_def, term_one_def, term_add_def, Term.liftAt_one_self,
    Term.relabel_eq_subst, Function.comp_def]

/-- Renaming bound set variables leaves `relPrimeFormula` unchanged. -/
@[simp] theorem renameS_relPrimeFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (relPrimeFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      relPrimeFormula t₁ t₂ := by
  simp [relPrimeFormula_def]

/-- `relPrimeFormula` is a `Σ⁰₀` formula. -/
@[simp] theorem isSigma00_relPrimeFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (relPrimeFormula (β := β) (s := s) t₁ t₂).IsSigma00 := by
  rw [relPrimeFormula_def]
  simp

section RelPrime

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- Bounded left-branch step for Bézout's identity: given `m₁ x = m₂ y + d` with
`0 < r < d ≤ min(m₁, m₂)` and `m₁ = d q + r`, produce `x' < m₂` and `y' < m₁` with
`m₂ y' = m₁ x' + r`. -/
private theorem bezout_step_left {m₁ m₂ d x y q r : N}
    (hd₁ : le d m₁) (hd₂ : le d m₂) (h : mul m₁ x = add (mul m₂ y) d)
    (hr0 : lt zero r) (hrd : lt r d) (hdiv : m₁ = add (mul d q) r) :
    ∃ x', lt x' m₂ ∧ ∃ y', lt y' m₁ ∧ mul m₂ y' = add (mul m₁ x') r := by
  have hrm₁ : lt r m₁ := lt_of_lt_of_le hB hI hrd hd₁
  have hm₂pos : lt zero m₂ := lt_trans hB hI hr0 (lt_of_lt_of_le hB hI hrd hd₂)
  have hq0 : q ≠ zero := fun hq => ne_of_lt hB hI hrm₁
    (by rw [hq, mul_zero hB, zero_add hB hI] at hdiv; exact hdiv.symm)
  have hx0 : x ≠ zero := fun hx =>
    not_lt_zero hB _ (lt_of_lt_of_le hB hI (lt_trans hB hI hr0 hrd)
      (by rw [← mul_zero hB m₁, ← hx, h]; exact le_add_left hB hI _ _))
  have hxq0 : mul x q ≠ zero := mul_ne_zero hB hI hx0 hq0
  obtain ⟨a, -, ha⟩ := exists_eq_add_one_of_ne_zero hB hI hxq0
  have heq : add (mul m₁ a) r = mul m₂ (mul y q) := add_right_cancel hB hI (z := mul d q) <| by
    have h1 : mul m₁ (add a one) = add (mul m₂ (mul y q)) (mul d q) := by
      rw [← ha, ← mul_assoc hB hI, h, add_mul hB hI, mul_assoc hB hI]
    rw [mul_add_one hB] at h1
    rw [add_assoc hB hI, add_comm hB hI r, ← hdiv, h1]
  obtain ⟨t, x', -, hx'm₂, ht⟩ := exists_eq_mul_add hB hI (ne_of_lt hB hI hm₂pos).symm a
  have hmul : add (add (mul m₂ (mul m₁ t)) (mul m₁ x')) r = mul m₂ (mul y q) := by
    rw [← heq, ht, mul_add hB hI]; congr 1; congr 1
    rw [← mul_assoc hB hI, ← mul_assoc hB hI, mul_comm hB hI m₁ m₂]
  have hle : le (mul m₁ t) (mul y q) := (not_lt hB hI).mp fun hlt =>
    lt_irrefl hB hI _ (lt_of_le_of_lt hB hI
      (by rw [← hmul, add_assoc hB hI]; exact le_add_right hB hI _ _)
      (mul_lt_mul_of_pos_left hB hI hlt hm₂pos))
  obtain ⟨y', hy'⟩ := (le_iff_exists_add hB hI).mp hle
  have hrel : mul m₂ y' = add (mul m₁ x') r :=
    (add_left_cancel hB hI (by rwa [hy', mul_add hB hI, add_assoc hB hI] at hmul)).symm
  have hy'm₁ : lt y' m₁ := (mul_lt_mul_iff_left hB hI hm₂pos).mp <| by
    rw [hrel, mul_comm hB hI m₂ m₁, ← add_zero hB (mul m₁ m₂)]
    exact mul_add_lt_mul_add hB hI hrm₁ hx'm₂
  exact ⟨x', hx'm₂, y', hy'm₁, hrel⟩

/-- Bounded right-branch step for Bézout's identity: given `m₂ y = m₁ x + d` with
`0 < r < d ≤ min(m₁, m₂)` and `m₁ = d q + r`, produce `x' < m₂` and `y' < m₁` with
`m₁ x' = m₂ y' + r`. -/
private theorem bezout_step_right {m₁ m₂ d x y q r : N}
    (hd₁ : le d m₁) (hd₂ : le d m₂) (h : mul m₂ y = add (mul m₁ x) d)
    (hr0 : lt zero r) (hrd : lt r d) (hdiv : m₁ = add (mul d q) r) :
    ∃ x', lt x' m₂ ∧ ∃ y', lt y' m₁ ∧ mul m₁ x' = add (mul m₂ y') r := by
  have hrm₁ : lt r m₁ := lt_of_lt_of_le hB hI hrd hd₁
  have hrm₂ : lt r m₂ := lt_of_lt_of_le hB hI hrd hd₂
  have hm₁pos : lt zero m₁ := lt_trans hB hI hr0 hrm₁
  have hm₂pos : lt zero m₂ := lt_trans hB hI hr0 hrm₂
  have heq : add (mul m₂ (mul y q)) r = mul m₁ (add (mul x q) one) := by
    calc add (mul m₂ (mul y q)) r
        = add (mul (add (mul m₁ x) d) q) r := by rw [← mul_assoc hB hI, h]
      _ = add (mul m₁ (mul x q)) (add (mul d q) r) := by
          rw [add_mul hB hI, mul_assoc hB hI, add_assoc hB hI]
      _ = mul m₁ (add (mul x q) one) := by rw [← hdiv, mul_add_one hB]
  obtain ⟨t, x', -, hx'm₂, ht⟩ :=
    exists_eq_mul_add hB hI (ne_of_lt hB hI hm₂pos).symm (add (mul x q) one)
  have hmul : add (mul m₂ (mul y q)) r = add (mul m₂ (mul m₁ t)) (mul m₁ x') := by
    rw [heq, ht, mul_add hB hI]; congr 1
    rw [← mul_assoc hB hI, ← mul_assoc hB hI, mul_comm hB hI m₁ m₂]
  have hle : le (mul m₁ t) (mul y q) := (not_lt hB hI).mp fun hlt =>
    ne_of_lt hB hI (mul_add_lt_mul_add hB hI hrm₂ hlt) hmul
  obtain ⟨y', hy'⟩ := (le_iff_exists_add hB hI).mp hle
  have hrel : mul m₁ x' = add (mul m₂ y') r :=
    (add_left_cancel hB hI (by rwa [hy', mul_add hB hI, add_assoc hB hI] at hmul)).symm
  have hy'm₁ : lt y' m₁ := (mul_lt_mul_iff_left hB hI hm₂pos).mp <| by
    rw [mul_comm hB hI m₂ m₁]
    exact lt_of_le_of_lt hB hI (hrel ▸ le_add_right hB hI _ r)
      (mul_lt_mul_of_pos_left hB hI hx'm₂ hm₁pos)
  exact ⟨x', hx'm₂, y', hy'm₁, hrel⟩

/-- If `d` is the least positive value of `|m₁ x - m₂ y|` with bounded `x ≤ m₂, y ≤ m₁`,
then `d ∣ m₁`. -/
private theorem dvd_of_bezout_minimal {m₁ m₂ d x y : N}
    (hd0 : lt zero d) (hd₁ : le d m₁) (hd₂ : le d m₂)
    (hxy : mul m₁ x = add (mul m₂ y) d ∨ mul m₂ y = add (mul m₁ x) d)
    (hmin : ∀ r, lt r d → ¬ (lt zero r ∧ ∃ x', lt x' (add m₂ one) ∧ ∃ y', lt y' (add m₁ one) ∧
      (mul m₁ x' = add (mul m₂ y') r ∨ mul m₂ y' = add (mul m₁ x') r))) :
    dvd d m₁ := by
  obtain ⟨q, r, -, hrd, hdiv⟩ := exists_eq_mul_add hB hI (ne_of_lt hB hI hd0).symm m₁
  by_cases hr0 : r = zero
  · exact ⟨q, by rw [hdiv, hr0, add_zero hB]⟩
  · have hrpos : lt zero r := zero_lt_of_ne_zero hB hI hr0
    rcases hxy with h | h
    · obtain ⟨x', hx', y', hy', h'⟩ := bezout_step_left hB hI hd₁ hd₂ h hrpos hrd hdiv
      exact absurd ⟨hrpos, x', (lt_add_one_iff hB).mpr (le_of_lt hx'),
        y', (lt_add_one_iff hB).mpr (le_of_lt hy'), .inr h'⟩ (hmin r hrd)
    · obtain ⟨x', hx', y', hy', h'⟩ := bezout_step_right hB hI hd₁ hd₂ h hrpos hrd hdiv
      exact absurd ⟨hrpos, x', (lt_add_one_iff hB).mpr (le_of_lt hx'),
        y', (lt_add_one_iff hB).mpr (le_of_lt hy'), .inl h'⟩ (hmin r hrd)

/-- Bézout's identity in a model of `basicAxioms` and `Σ⁰₀` induction: for `m₁ ≠ 0` or `m₂ ≠ 0`,
there exists a positive common divisor `d` of `m₁` and `m₂` satisfying
`m₁ x = m₂ y + d` or `m₂ y = m₁ x + d`. -/
theorem exists_bezout {m₁ m₂ : N} (h : m₁ ≠ zero ∨ m₂ ≠ zero) :
    ∃ d : N, lt zero d ∧ dvd d m₁ ∧ dvd d m₂ ∧
      ∃ x y : N, mul m₁ x = add (mul m₂ y) d ∨ mul m₂ y = add (mul m₁ x) d := by
  by_cases hm₁ : m₁ = zero
  · subst hm₁
    exact ⟨m₂, zero_lt_of_ne_zero hB hI (h.resolve_left (by simp)), ⟨zero, mul_zero hB m₂⟩,
      dvd_refl hB hI m₂, zero, one, .inr (by rw [mul_one hB hI, mul_zero hB, zero_add hB hI])⟩
  by_cases hm₂ : m₂ = zero
  · subst hm₂
    exact ⟨m₁, zero_lt_of_ne_zero hB hI hm₁, dvd_refl hB hI m₁, ⟨zero, mul_zero hB m₁⟩,
      one, zero, .inl (by rw [mul_one hB hI, mul_zero hB, zero_add hB hI])⟩
  let φ : BareFormula L2 3 0 :=
    ltFormula 0 (&2) ⊓
      exLtN (&1 + 1)
        (exLtN (&0 + 1)
          (((&0 * &3) =' ((&1 * &4) + &2)) ⊔ ((&1 * &4) =' ((&0 * &3) + &2))))
  let P : N → Prop := fun d =>
    lt zero d ∧ ∃ x, lt x (add m₂ one) ∧ ∃ y, lt y (add m₁ one) ∧
      (mul m₁ x = add (mul m₂ y) d ∨ mul m₂ y = add (mul m₁ x) d)
  have hP : ∀ d, φ.Realize M (Fin.snoc ![m₁, m₂] d) Fin.elim0 ↔ P d := fun d => by
    simp [φ, P]
  have hw₁ : P m₁ :=
    ⟨zero_lt_of_ne_zero hB hI hm₁, one,
      (lt_add_one_iff hB).mpr (by
        have := (add_one_le_iff hB hI).mpr (zero_lt_of_ne_zero hB hI hm₂)
        rwa [zero_add hB hI] at this),
      zero, (lt_add_one_iff hB).mpr (zero_le hB hI m₁),
      .inl (by rw [mul_one hB hI, mul_zero hB, zero_add hB hI])⟩
  have hw₂ : P m₂ :=
    ⟨zero_lt_of_ne_zero hB hI hm₂, zero, (lt_add_one_iff hB).mpr (zero_le hB hI m₂),
      one, (lt_add_one_iff hB).mpr (by
        have := (add_one_le_iff hB hI).mpr (zero_lt_of_ne_zero hB hI hm₁)
        rwa [zero_add hB hI] at this),
      .inr (by rw [mul_one hB hI, mul_zero hB, zero_add hB hI])⟩
  obtain ⟨d, ⟨hd0, x, _, y, _, hxy⟩, hmin⟩ :=
    exists_least_of_models_sigma0kInd_zero hB hI φ (by simp [φ]) ![m₁, m₂] Fin.elim0 hP ⟨m₁, hw₁⟩
  have hd₁ : le d m₁ := (not_lt hB hI).mp fun hlt => hmin m₁ hlt hw₁
  have hd₂ : le d m₂ := (not_lt hB hI).mp fun hlt => hmin m₂ hlt hw₂
  have hdvd₁ := dvd_of_bezout_minimal hB hI hd0 hd₁ hd₂ hxy hmin
  have hdvd₂ := dvd_of_bezout_minimal hB hI hd0 hd₂ hd₁ hxy.symm
    fun r hr ⟨hr0, y', hy', x', hx', h'⟩ =>
      hmin r hr ⟨hr0, x', hx', y', hy', h'.symm⟩
  exact ⟨d, hd0, hdvd₁, hdvd₂, x, y, hxy⟩

/-- If `m₁` and `m₂` are relatively prime and `d` divides both `m₁` and `m₂`, then `d = 1`. -/
theorem eq_one_of_relPrime_of_dvd {m₁ m₂ d : N} (h : RelPrime m₁ m₂)
    (hd₁ : dvd d m₁) (hd₂ : dvd d m₂) : d = one := by
  obtain ⟨k, hk⟩ := hd₁
  obtain ⟨q, hq⟩ := hd₂
  have hmq : dvd m₂ (mul m₁ q) :=
    (dvd_def _ _).mpr ⟨k, by
      calc mul m₂ k = mul (mul d q) k := by rw [hq]
        _ = mul d (mul q k) := mul_assoc hB hI d q k
        _ = mul d (mul k q) := by rw [mul_comm hB hI q k]
        _ = mul (mul d k) q := (mul_assoc hB hI d k q).symm
        _ = mul m₁ q := by rw [hk]⟩
  have hq_dvd : dvd (mul d q) q := by rw [hq]; exact h.2.2 q hmq
  have hq0 : q ≠ zero := by rintro rfl; exact h.2.1 (by rw [← hq, mul_zero hB])
  obtain ⟨r, hr⟩ := hq_dvd
  have hmul : mul (mul d r) q = mul one q := by
    rw [one_mul hB hI]
    rw [mul_assoc hB hI, mul_comm hB hI q r, ← mul_assoc hB hI] at hr
    exact hr
  exact (dvd_one_iff hB hI).mp ⟨r, mul_right_cancel₀ hB hI hq0 hmul⟩

/-- Characterization of relative primality by Bézout's identity. -/
theorem relPrime_iff_exists_bezout {m₁ m₂ : N} :
    RelPrime m₁ m₂ ↔
      m₁ ≠ zero ∧ m₂ ≠ zero ∧
        ∃ x y : N, mul m₁ x = add (mul m₂ y) one ∨ mul m₂ y = add (mul m₁ x) one := by
  refine ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun ⟨hm₁, hm₂, x, y, hxy⟩ => ⟨hm₁, hm₂, ?_⟩⟩
  · obtain ⟨d, -, hd₁, hd₂, x, y, hxy⟩ := exists_bezout hB hI (.inl h.1)
    exact ⟨x, y, eq_one_of_relPrime_of_dvd hB hI h hd₁ hd₂ ▸ hxy⟩
  · intro n hn
    have h₁ : dvd m₂ (mul (mul m₁ x) n) := by
      rw [mul_assoc hB hI, mul_comm hB hI x n, ← mul_assoc hB hI]
      exact dvd_trans hB hI hn ⟨x, rfl⟩
    have h₂ : dvd m₂ (mul (mul m₂ y) n) :=
      ⟨mul y n, (mul_assoc hB hI m₂ y n).symm⟩
    rcases hxy with hxy | hxy
    · rw [hxy, add_mul hB hI, one_mul hB hI] at h₁
      exact (dvd_add_right hB hI h₂).mp h₁
    · rw [hxy, add_mul hB hI, one_mul hB hI] at h₂
      exact (dvd_add_right hB hI h₁).mp h₂

/-- Relative primality is symmetric [S, II.2.3]. -/
theorem relPrime_comm {m₁ m₂ : N} : RelPrime m₁ m₂ ↔ RelPrime m₂ m₁ := by
  simp only [relPrime_iff_exists_bezout hB hI]
  exact ⟨fun ⟨h₁, h₂, x, y, hxy⟩ => ⟨h₂, h₁, y, x, hxy.symm⟩,
    fun ⟨h₂, h₁, y, x, hxy⟩ => ⟨h₁, h₂, x, y, hxy.symm⟩⟩

/-- Characterization of relative primality by common divisors: `m₁` and `m₂` are relatively prime
iff both are nonzero and their only common divisor is `1`. -/
theorem relPrime_iff_common_dvd {m₁ m₂ : N} :
    RelPrime m₁ m₂ ↔ m₁ ≠ zero ∧ m₂ ≠ zero ∧ ∀ d : N, dvd d m₁ → dvd d m₂ → d = one := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun _ hd₁ hd₂ => eq_one_of_relPrime_of_dvd hB hI h hd₁ hd₂⟩,
    fun ⟨hm₁, hm₂, h⟩ => ?_⟩
  obtain ⟨d, -, hd₁, hd₂, x, y, hxy⟩ := exists_bezout hB hI (.inl hm₁)
  exact (relPrime_iff_exists_bezout hB hI).mpr ⟨hm₁, hm₂, x, y, h d hd₁ hd₂ ▸ hxy⟩

/-- `relPrimeFormula` realizes `L2.RelPrime` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
@[simp] theorem realize_relPrimeFormula {α : Type u'} {β : Type v'} {n s : ℕ} {v : α → N}
    {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (relPrimeFormula t₁ t₂).Realize M v xs V Xs ↔
      RelPrime (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [relPrime_iff_common_dvd hB hI, relPrimeFormula_def]
  simp only [SecondOrder.BoundedFormula.realize_inf, SecondOrder.BoundedFormula.realize_not,
    SecondOrder.BoundedFormula.realize_equal, realize_allLtN,
    SecondOrder.BoundedFormula.realize_imp,
    realize_dvdFormula hB hI, Term.realize_liftAt_one_snoc, realize_zero, realize_one,
    realize_add, and_assoc]
  refine and_congr_right fun h₁ => and_congr_right fun _ => ?_
  refine forall_congr' fun d => ?_
  simp only [FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
  exact ⟨fun h hd₁ hd₂ => h ((lt_add_one_iff hB).mpr (le_of_dvd hB hI h₁ hd₁)) hd₁ hd₂,
    fun h _ hd₁ hd₂ => h hd₁ hd₂⟩

/-- `m` is relatively prime to `1` iff `m ≠ 0`. -/
theorem relPrime_one_right_iff {m : N} : RelPrime m one ↔ m ≠ zero :=
  ⟨fun h => h.1, fun hm => ⟨hm, one_ne_zero hB, fun n _ => ⟨n, one_mul hB hI n⟩⟩⟩

/-- Relative primality distributes over multiplication on the left. -/
theorem relPrime_mul_left_iff {a b c : N} :
    RelPrime (mul a b) c ↔ RelPrime a c ∧ RelPrime b c := by
  refine ⟨fun ⟨hab, hc, h⟩ => ?_, fun ⟨⟨ha, hc, hac⟩, ⟨hb, _, hbc⟩⟩ => ?_⟩
  · have ha : a ≠ zero := by rintro rfl; exact hab (zero_mul hB hI b)
    have hb : b ≠ zero := by rintro rfl; exact hab (mul_zero hB a)
    refine ⟨⟨ha, hc, fun n hn => h n ?_⟩, ⟨hb, hc, fun n hn => h n ?_⟩⟩
    · rw [mul_assoc hB hI, mul_comm hB hI b n, ← mul_assoc hB hI]
      exact dvd_trans hB hI hn ⟨b, rfl⟩
    · rw [mul_assoc hB hI]
      exact dvd_trans hB hI hn ⟨a, mul_comm hB hI (mul b n) a⟩
  · refine ⟨mul_ne_zero hB hI ha hb, hc, fun n hn => ?_⟩
    rw [mul_assoc hB hI] at hn
    exact hbc n (hac (mul b n) hn)

/-- Relative primality distributes over multiplication on the right. -/
theorem relPrime_mul_right_iff {a b c : N} :
    RelPrime a (mul b c) ↔ RelPrime a b ∧ RelPrime a c := by
  rw [relPrime_comm hB hI, relPrime_mul_left_iff hB hI,
    relPrime_comm hB hI (m₁ := b), relPrime_comm hB hI (m₁ := c)]

/-- If `a` and `b` are relatively prime and both divide `n`, then `a · b ∣ n`. -/
theorem mul_dvd_of_relPrime {a b n : N} (hab : RelPrime a b) (ha : dvd a n) (hb : dvd b n) :
    dvd (mul a b) n := by
  obtain ⟨q, rfl⟩ := ha
  obtain ⟨k, hk⟩ := hab.2.2 q hb
  exact ⟨k, by rw [mul_assoc hB hI, hk]⟩

end RelPrime

/-! ### Pairwise relatively prime sequences -/

section Sequence

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- If every `t` with `0 < t ≤ k` divides `m`, then the numbers `m · (i + 1) + 1` for `i ≤ k`
are pairwise relatively prime [S, II.2.4]. -/
theorem relPrime_mul_add_one_of_dvd_range (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k m i j : N} (hdiv : ∀ t : N, lt zero t → le t k → dvd t m)
    (hij : lt i j) (hjk : le j k) :
    RelPrime (add (mul m (add i one)) one) (add (mul m (add j one)) one) := by
  by_cases hm : m = zero
  · subst hm
    simp [zero_mul hB hI, zero_add hB hI, relPrime_one_right_iff hB hI, one_ne_zero hB]
  set a := add (mul m (add i one)) one
  set b := add (mul m (add j one)) one
  have ha0 : a ≠ zero := add_one_ne_zero hB _
  have hb0 : b ≠ zero := add_one_ne_zero hB _
  refine (relPrime_iff_common_dvd hB hI).mpr ⟨ha0, hb0, fun d hda hdb => ?_⟩
  obtain ⟨k', -, hj⟩ := exists_eq_add_of_lt hB hI hij
  set t := add k' one
  have ht0 : lt zero t := lt_of_le_of_lt hB hI (zero_le hB hI k') (lt_add_one hB k')
  have htk : le t k := by
    have hj' : j = add i t := by rw [hj, add_assoc hB hI]
    exact le_trans hB hI (hj' ▸ le_add_left hB hI i t) hjk
  have htm : dvd t m := hdiv t ht0 htk
  have hba : b = add a (mul m t) := by
    have hj' : add j one = add (add i one) t := by
      calc add j one = add (add (add i k') one) one := by rw [hj]
        _ = add (add i t) one := by rw [add_assoc hB hI i k' one]
        _ = add i (add t one) := add_assoc hB hI i t one
        _ = add i (add one t) := by rw [add_comm hB hI t one]
        _ = add (add i one) t := (add_assoc hB hI i one t).symm
    simp only [a, b, hj', mul_add hB hI]
    rw [add_assoc hB hI, add_comm hB hI (mul m t) one, ← add_assoc hB hI]
  rw [hba] at hdb
  have hdmt : dvd d (mul m t) := (dvd_add_right hB hI hda).mp hdb
  have hd0 : d ≠ zero := by
    rintro rfl; obtain ⟨q, hq⟩ := hda; rw [zero_mul hB hI] at hq; exact ha0 hq.symm
  have hmd : RelPrime m d := (relPrime_iff_common_dvd hB hI).mpr ⟨hm, hd0, fun c hcm hcd => by
    have hca : dvd c a := dvd_trans hB hI hcd hda
    have hcmi : dvd c (mul m (add i one)) := dvd_trans hB hI hcm ⟨add i one, rfl⟩
    exact (dvd_one_iff hB hI).mp ((dvd_add_right hB hI hcmi).mp hca)⟩
  have hdm : dvd d m := dvd_trans hB hI (hmd.2.2 t hdmt) htm
  exact eq_one_of_relPrime_of_dvd hB hI hmd hdm (dvd_refl hB hI d)

/-- In any model of `basicAxioms` and `Σ⁰₁` induction, for every `k` there exists `m > 0`
divisible by every `i` with `0 < i ≤ k` [S, II.2.4]. -/
theorem exists_dvd_range (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) (k : N) :
    ∃ m : N, lt zero m ∧ ∀ i : N, lt zero i → le i k → dvd i m := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 1 0 :=
    ∃ⁿ (ltFormula 0 (&(Fin.last 1)) ⊓
      allLtN (&(Fin.last 0).castSucc + 1)
        (ltFormula 0 (&(Fin.last 2)) ⟹ dvdFormula (&(Fin.last 2)) (&(Fin.last 1).castSucc)))
  have hφ : φ.IsSigma0 1 := .exN (.of_isSigma00 (by simp))
  refine induction_of_models_sigma0kInd hI φ hφ ![] Fin.elim0
    (P := fun x => ∃ m : N, lt zero m ∧ ∀ i : N, lt zero i → le i x → dvd i m) ?_ ?_ ?_ k
  · intro x
    simp only [BareFormula.Realize, φ, SecondOrder.BoundedFormula.realize_exN,
      SecondOrder.BoundedFormula.realize_inf, realize_ltFormula, realize_allLtN,
      SecondOrder.BoundedFormula.realize_imp, realize_dvdFormula hB hI0,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      realize_zero, realize_one, realize_add, lt_add_one_iff hB,
      Fin.snoc_last, Fin.snoc_castSucc]
    exact exists_congr fun m => and_congr_right fun _ => forall_congr' fun i =>
      ⟨fun h hi0 hix => h hix hi0, fun h hix hi0 => h hi0 hix⟩
  · exact ⟨one, zero_lt_one hB hI0, fun i hi0 hi =>
      absurd (lt_of_lt_of_le hB hI0 hi0 hi) (lt_irrefl hB hI0 zero)⟩
  · rintro x ⟨m, hm0, hm⟩
    refine ⟨mul m (add x one), ?_, fun i hi0 hi => ?_⟩
    · have := mul_lt_mul_of_pos_left hB hI0
        (lt_of_le_of_lt hB hI0 (zero_le hB hI0 x) (lt_add_one hB x)) hm0
      rwa [mul_zero hB] at this
    · rcases (le_def i (add x one)).mp hi with hlt | rfl
      · exact dvd_trans hB hI0 (hm i hi0 ((lt_add_one_iff hB).mp hlt)) ⟨add x one, rfl⟩
      · exact ⟨m, mul_comm hB hI0 _ m⟩

/-- In any model of `basicAxioms` and `Σ⁰₁` induction, for every `k` there exists `m > 0`
divisible by `1, …, k` such that `m · (i + 1) + 1` and `m · (j + 1) + 1` are relatively prime
for all `i < j ≤ k` [S, II.2.4]. -/
theorem exists_pairwise_relPrime_mul_add_one (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (k : N) :
    ∃ m : N, lt zero m ∧ (∀ t : N, lt zero t → le t k → dvd t m) ∧
      ∀ i j : N, lt i j → le j k →
        RelPrime (add (mul m (add i one)) one) (add (mul m (add j one)) one) := by
  obtain ⟨m, hm0, hdiv⟩ := exists_dvd_range hB hI k
  exact ⟨m, hm0, hdiv, fun _ _ hij hjk =>
    relPrime_mul_add_one_of_dvd_range hB (hI.mono (sigma0kInd_mono zero_le_one)) hdiv hij hjk⟩

end Sequence

end TauCeti.SecondOrderArithmetic.L2
