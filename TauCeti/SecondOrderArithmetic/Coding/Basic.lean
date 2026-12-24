/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Hierarchy
import TauCeti.ModelTheory.Semantics

/-!
# Pairing, Gödel `β`-encoding, finite sequences, and coded binary trees in `L₂`

This file defines the basic coding primitives over an arbitrary `L₂`-structure `N` and their
bounded (`Σ⁰₀`) defining formulas, together with the coded binary-tree and path predicates on
`TauCeti.SecondOrder.CodedSet`:

* `TauCeti.SecondOrderArithmetic.L2.pairTerm` and `L2.pair`: quadratic pairing
  `(i, j) = (i + j)² + i` [S, II.2.2].
* `L2.BetaMem`, `L2.IsCanonBeta`, `L2.SeqAt`, `L2.IsSeqCode`, `L2.IsBinarySeqCode`, and
  `L2.IsSeqPrefix`: canonical Gödel `β`-codes of finite sequences, binary sequences, and initial
  segments [S, II.2.5–II.2.6, I.10.1].
* `L2.betaMemFormula`, `L2.isCanonBetaFormula`, `L2.seqAtFormula`, `L2.isSeqCodeFormula`,
  `L2.isBinarySeqCodeFormula`, and `L2.isSeqPrefixFormula`: polymorphic `Σ⁰₀` formulas defining
  the above predicates in every `L₂`-model.
* `TauCeti.SecondOrder.CodedSet.IsNatSeq`, `IsNatPath`, `IsBinaryTree`, `IsInfiniteBinaryTree`,
  and `IsPath`: coded total sequences, binary trees, infinite binary trees, and infinite paths
  [S, I.6.5, I.10.1].

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.6.5, I.10.1, II.2.2, II.2.5–II.2.6.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§5.5.5, 5.6.13.
-/

public section

universe u' v' w

namespace TauCeti.SecondOrderArithmetic.L2

open FirstOrder.Language TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section Pairing

/-- Quadratic pairing term `(i + j) * (i + j) + i` in `L2.Term` [S, II.2.2]. -/
def pairTerm {α : Type*} (i j : L2.Term α) : L2.Term α :=
  (i + j) * (i + j) + i

theorem pairTerm_def {α : Type*} (i j : L2.Term α) : pairTerm i j = (i + j) * (i + j) + i :=
  (rfl)

/-- Quadratic pairing `(i, j) = (i + j)² + i` in an `L2.Structure` [S, II.2.2]. -/
def pair {N : Type w} [L2.Structure N] (i j : N) : N :=
  add (mul (add i j) (add i j)) i

theorem pair_def {N : Type w} [L2.Structure N] (i j : N) :
    pair i j = add (mul (add i j) (add i j)) i :=
  (rfl)

/-- In a `CompatibleArith` structure, `L2.pair i j` equals `(i + j) * (i + j) + i`. -/
theorem pair_eq {M : Type w} [Zero M] [One M] [Add M] [Mul M] [LT M] [CompatibleArith M]
    (i j : M) : pair i j = (i + j) * (i + j) + i := by
  simp [pair_def]

/-- The realization of `pairTerm i j` is `pair` of the realized subterms. -/
@[simp] theorem realize_pairTerm {M : Type w} [L2.Structure M] {α : Type*} (v : α → M)
    (i j : L2.Term α) :
    Term.realize (L := L2) v (pairTerm i j) = pair (i.realize v) (j.realize v) := by
  simp [pairTerm_def, pair_def]

end Pairing

section CodingPredicates

variable {N : Type w} [L2.Structure N]

/-- Membership predicate `i ∈ (k, m, n)` for Gödel's `β`-encoding:
`i < k ∧ ∃ q < n + 1, (m · (i + 1) + 1) · q = n` [S, II.2.5; DM, 5.5.5]. -/
def BetaMem (k m n i : N) : Prop :=
  lt i k ∧ ∃ q : N, lt q (add n one) ∧ mul (add (mul m (add i one)) one) q = n

theorem betaMem_iff (k m n i : N) :
    BetaMem k m n i ↔
      lt i k ∧ ∃ q : N, lt q (add n one) ∧ mul (add (mul m (add i one)) one) q = n :=
  (Iff.rfl)

/-- Every element `i` of a `β`-coded set `(k, m, n)` satisfies `L2.lt i k`. -/
theorem BetaMem.lt {k m n i : N} (h : BetaMem k m n i) : lt i k :=
  h.1

/-- `c = (k, (m, n))` is the canonical (`<`-least) `β`-code for its represented set inside `N`
(purely first-order and bounded, without ambient sets) [S, II.2.5]. -/
def IsCanonBeta (c k m n : N) : Prop :=
  c = pair k (pair m n) ∧
  ∀ c' : N, lt c' c →
    ∀ k' : N, lt k' (add c' one) →
    ∀ m' : N, lt m' (add c' one) →
    ∀ n' : N, lt n' (add c' one) →
      c' = pair k' (pair m' n') →
      ¬ ∀ i : N, lt i (add k k') → (BetaMem k' m' n' i ↔ BetaMem k m n i)

theorem isCanonBeta_iff (c k m n : N) :
    IsCanonBeta c k m n ↔
      c = pair k (pair m n) ∧
      ∀ c' : N, lt c' c →
        ∀ k' : N, lt k' (add c' one) →
        ∀ m' : N, lt m' (add c' one) →
        ∀ n' : N, lt n' (add c' one) →
          c' = pair k' (pair m' n') →
          ¬ ∀ i : N, lt i (add k k') → (BetaMem k' m' n' i ↔ BetaMem k m n i) :=
  (Iff.rfl)

/-- Entry `s(i) = j` of a canonically coded sequence `s` [S, II.2.6]. -/
def SeqAt (s i j : N) : Prop :=
  ∃ k : N, lt k (add s one) ∧
    ∃ m : N, lt m (add s one) ∧
    ∃ n : N, lt n (add s one) ∧
      IsCanonBeta s k m n ∧ BetaMem k m n (pair i j)

theorem seqAt_iff (s i j : N) :
    SeqAt s i j ↔
      ∃ k : N, lt k (add s one) ∧
        ∃ m : N, lt m (add s one) ∧
        ∃ n : N, lt n (add s one) ∧
          IsCanonBeta s k m n ∧ BetaMem k m n (pair i j) :=
  (Iff.rfl)

/-- `s` canonically codes a finite sequence of length `l` in `N` [S, II.2.6]. -/
def IsSeqCode (s l : N) : Prop :=
  ∃ k : N, lt k (add s one) ∧
    ∃ m : N, lt m (add s one) ∧
    ∃ n : N, lt n (add s one) ∧
      IsCanonBeta s k m n ∧
      (∀ p : N, lt p k → BetaMem k m n p →
        ∃ i : N, lt i l ∧ ∃ j : N, lt j k ∧ p = pair i j) ∧
      (∀ i : N, lt i l →
        ∃ j : N, lt j k ∧ BetaMem k m n (pair i j) ∧
          ∀ j' : N, lt j' k → BetaMem k m n (pair i j') → j' = j)

theorem isSeqCode_iff (s l : N) :
    IsSeqCode s l ↔
      ∃ k : N, lt k (add s one) ∧
        ∃ m : N, lt m (add s one) ∧
        ∃ n : N, lt n (add s one) ∧
          IsCanonBeta s k m n ∧
          (∀ p : N, lt p k → BetaMem k m n p →
            ∃ i : N, lt i l ∧ ∃ j : N, lt j k ∧ p = pair i j) ∧
          (∀ i : N, lt i l →
            ∃ j : N, lt j k ∧ BetaMem k m n (pair i j) ∧
              ∀ j' : N, lt j' k → BetaMem k m n (pair i j') → j' = j) :=
  (Iff.rfl)

/-- A coded sequence `s` of length `l` has an entry at every index `i` with `L2.lt i l`. -/
theorem IsSeqCode.exists_seqAt {s l i : N} (hs : IsSeqCode s l) (hi : lt i l) :
    ∃ j : N, SeqAt s i j := by
  obtain ⟨k, hk, m, hm, n, hn, hc, -, hfun⟩ := hs
  obtain ⟨j, -, hbm, -⟩ := hfun i hi
  exact ⟨j, k, hk, m, hm, n, hn, hc, hbm⟩

/-- Coded binary sequence of length `l`: every entry is `0` or `1` [S, I.10.1]. -/
def IsBinarySeqCode (s l : N) : Prop :=
  IsSeqCode s l ∧
    ∀ i : N, lt i l → ∀ j : N, lt j (add s one) → SeqAt s i j → j = zero ∨ j = one

theorem isBinarySeqCode_iff (s l : N) :
    IsBinarySeqCode s l ↔
      IsSeqCode s l ∧
        ∀ i : N, lt i l → ∀ j : N, lt j (add s one) → SeqAt s i j → j = zero ∨ j = one :=
  (Iff.rfl)

/-- `s` is an initial segment of `t` as coded sequences in `N` [S, II.2.6]. -/
def IsSeqPrefix (s t : N) : Prop :=
  ∃ l₁ : N, lt l₁ (add s one) ∧
    ∃ l₂ : N, lt l₂ (add t one) ∧
      IsSeqCode s l₁ ∧ IsSeqCode t l₂ ∧ le l₁ l₂ ∧
      ∀ i : N, lt i l₁ → ∀ j : N, lt j (add s (add t one)) → (SeqAt s i j ↔ SeqAt t i j)

theorem isSeqPrefix_iff (s t : N) :
    IsSeqPrefix s t ↔
      ∃ l₁ : N, lt l₁ (add s one) ∧
        ∃ l₂ : N, lt l₂ (add t one) ∧
          IsSeqCode s l₁ ∧ IsSeqCode t l₂ ∧ le l₁ l₂ ∧
          ∀ i : N, lt i l₁ → ∀ j : N, lt j (add s (add t one)) → (SeqAt s i j ↔ SeqAt t i j) :=
  (Iff.rfl)

end CodingPredicates

section Formulas

variable {α : Type u'} {β : Type v'}

private theorem realize_liftAt_two_snoc {N : Type w} [L2.Structure N] {n : ℕ}
    {t : L2.Term (α ⊕ Fin n)} {v : α → N} {xs : Fin n → N} {x₁ x₂ : N} :
    (t.liftAt 2 n).realize (Sum.elim v (Fin.snoc (Fin.snoc xs x₁) x₂)) =
      t.realize (Sum.elim v xs) := by
  rw [Term.realize_liftAt_self (k := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0)]
  rfl

private theorem realize_liftAt_three_snoc {N : Type w} [L2.Structure N] {n : ℕ}
    {t : L2.Term (α ⊕ Fin n)} {v : α → N} {xs : Fin n → N} {x₁ x₂ x₃ : N} :
    (t.liftAt 3 n).realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs x₁) x₂) x₃)) =
      t.realize (Sum.elim v xs) := by
  rw [Term.realize_liftAt_self (k := 3), Fin.snoc_comp_castAdd (m := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0)]
  rfl

private theorem realize_liftAt_four_snoc {N : Type w} [L2.Structure N] {n : ℕ}
    {t : L2.Term (α ⊕ Fin n)} {v : α → N} {xs : Fin n → N} {x₁ x₂ x₃ x₄ : N} :
    (t.liftAt 4 n).realize
        (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x₁) x₂) x₃) x₄)) =
      t.realize (Sum.elim v xs) := by
  rw [Term.realize_liftAt_self (k := 4), Fin.snoc_comp_castAdd (m := 3),
    Fin.snoc_comp_castAdd (m := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0)]
  rfl

private theorem realize_liftAt_five_snoc {N : Type w} [L2.Structure N] {n : ℕ}
    {t : L2.Term (α ⊕ Fin n)} {v : α → N} {xs : Fin n → N} {x₁ x₂ x₃ x₄ x₅ : N} :
    (t.liftAt 5 n).realize
        (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs x₁) x₂) x₃) x₄) x₅)) =
      t.realize (Sum.elim v xs) := by
  rw [Term.realize_liftAt_self (k := 5), Fin.snoc_comp_castAdd (m := 4),
    Fin.snoc_comp_castAdd (m := 3), Fin.snoc_comp_castAdd (m := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0)]
  rfl

/-- Bounded `Σ⁰₀` formula expressing `L2.BetaMem k m nr i`. -/
def betaMemFormula {n s : ℕ} (k m nr i : L2.Term (α ⊕ Fin n)) :
    BoundedFormula L2 α β n s :=
  ltFormula i k ⊓
    exLtN (nr + 1)
      ((((m.liftAt 1 n * (i.liftAt 1 n + 1)) + 1) * &(Fin.last n)) =' nr.liftAt 1 n)

/-- `betaMemFormula` is `Σ⁰₀`. -/
@[simp] theorem isSigma00_betaMemFormula {n s : ℕ} (k m nr i : L2.Term (α ⊕ Fin n)) :
    (betaMemFormula (β := β) k m nr i : BoundedFormula L2 α β n s).IsSigma00 := by
  simp [betaMemFormula]

/-- Semantic characterization of `betaMemFormula`. -/
@[simp] theorem realize_betaMemFormula {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (k m nr i : L2.Term (α ⊕ Fin n)) :
    (betaMemFormula (β := β) k m nr i : BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      BetaMem (k.realize (Sum.elim v xs)) (m.realize (Sum.elim v xs))
        (nr.realize (Sum.elim v xs)) (i.realize (Sum.elim v xs)) := by
  simp [betaMemFormula, betaMem_iff]

/-- Bounded `Σ⁰₀` formula expressing `L2.IsCanonBeta c k m nr`. -/
def isCanonBetaFormula {n s : ℕ} (c k m nr : L2.Term (α ⊕ Fin n)) :
    BoundedFormula L2 α β n s :=
  (c =' pairTerm k (pairTerm m nr)) ⊓
    allLtN c
      (allLtN (&(Fin.last n) + 1)
        (allLtN (&(Fin.last n).castSucc + 1)
          (allLtN (&(Fin.last n).castSucc.castSucc + 1)
            ((&(Fin.last n).castSucc.castSucc.castSucc ='
                pairTerm (&(Fin.last (n + 1)).castSucc.castSucc)
                  (pairTerm (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3))))) ⟹
              ∼(allLtN (k.liftAt 4 n + &(Fin.last (n + 1)).castSucc.castSucc)
                (betaMemFormula (&(Fin.last (n + 1)).castSucc.castSucc.castSucc)
                    (&(Fin.last (n + 2)).castSucc.castSucc) (&(Fin.last (n + 3)).castSucc)
                    (&(Fin.last (n + 4))) ⇔
                  betaMemFormula (k.liftAt 5 n) (m.liftAt 5 n) (nr.liftAt 5 n)
                    (&(Fin.last (n + 4)))))))))

/-- `isCanonBetaFormula` is `Σ⁰₀`. -/
@[simp] theorem isSigma00_isCanonBetaFormula {n s : ℕ} (c k m nr : L2.Term (α ⊕ Fin n)) :
    (isCanonBetaFormula (β := β) c k m nr : BoundedFormula L2 α β n s).IsSigma00 := by
  simp [isCanonBetaFormula]

/-- Semantic characterization of `isCanonBetaFormula`. -/
@[simp] theorem realize_isCanonBetaFormula {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (c k m nr : L2.Term (α ⊕ Fin n)) :
    (isCanonBetaFormula (β := β) c k m nr : BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      IsCanonBeta (c.realize (Sum.elim v xs)) (k.realize (Sum.elim v xs))
        (m.realize (Sum.elim v xs)) (nr.realize (Sum.elim v xs)) := by
  simp [isCanonBetaFormula, isCanonBeta_iff, realize_liftAt_four_snoc, realize_liftAt_five_snoc]

/-- Bounded `Σ⁰₀` formula expressing `L2.SeqAt sc i j`. -/
def seqAtFormula {n s : ℕ} (sc i j : L2.Term (α ⊕ Fin n)) :
    BoundedFormula L2 α β n s :=
  exLtN (sc + 1)
    (exLtN (sc.liftAt 1 n + 1)
      (exLtN (sc.liftAt 2 n + 1)
        (isCanonBetaFormula (sc.liftAt 3 n)
            (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2))) ⊓
          betaMemFormula (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
            (&(Fin.last (n + 2))) (pairTerm (i.liftAt 3 n) (j.liftAt 3 n)))))

/-- `seqAtFormula` is `Σ⁰₀`. -/
@[simp] theorem isSigma00_seqAtFormula {n s : ℕ} (sc i j : L2.Term (α ⊕ Fin n)) :
    (seqAtFormula (β := β) sc i j : BoundedFormula L2 α β n s).IsSigma00 := by
  simp [seqAtFormula]

/-- Semantic characterization of `seqAtFormula`. -/
@[simp] theorem realize_seqAtFormula {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (sc i j : L2.Term (α ⊕ Fin n)) :
    (seqAtFormula (β := β) sc i j : BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      SeqAt (sc.realize (Sum.elim v xs)) (i.realize (Sum.elim v xs))
        (j.realize (Sum.elim v xs)) := by
  simp [seqAtFormula, seqAt_iff, realize_liftAt_two_snoc, realize_liftAt_three_snoc]

/-- Bounded `Σ⁰₀` formula expressing `L2.IsSeqCode sc lc`. -/
def isSeqCodeFormula {n s : ℕ} (sc lc : L2.Term (α ⊕ Fin n)) :
    BoundedFormula L2 α β n s :=
  exLtN (sc + 1)
    (exLtN (sc.liftAt 1 n + 1)
      (exLtN (sc.liftAt 2 n + 1)
        (isCanonBetaFormula (sc.liftAt 3 n)
            (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2))) ⊓
          allLtN (&(Fin.last n).castSucc.castSucc)
            (betaMemFormula (&(Fin.last n).castSucc.castSucc.castSucc)
                (&(Fin.last (n + 1)).castSucc.castSucc) (&(Fin.last (n + 2)).castSucc)
                (&(Fin.last (n + 3))) ⟹
              exLtN (lc.liftAt 4 n)
                (exLtN (&(Fin.last n).castSucc.castSucc.castSucc.castSucc)
                  (&(Fin.last (n + 3)).castSucc.castSucc ='
                    pairTerm (&(Fin.last (n + 4)).castSucc) (&(Fin.last (n + 5)))))) ⊓
          allLtN (lc.liftAt 3 n)
            (exLtN (&(Fin.last n).castSucc.castSucc.castSucc)
              (betaMemFormula (&(Fin.last n).castSucc.castSucc.castSucc.castSucc)
                  (&(Fin.last (n + 1)).castSucc.castSucc.castSucc)
                  (&(Fin.last (n + 2)).castSucc.castSucc)
                  (pairTerm (&(Fin.last (n + 3)).castSucc) (&(Fin.last (n + 4)))) ⊓
                allLtN (&(Fin.last n).castSucc.castSucc.castSucc.castSucc)
                  (betaMemFormula (&(Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc)
                      (&(Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc)
                      (&(Fin.last (n + 2)).castSucc.castSucc.castSucc)
                      (pairTerm (&(Fin.last (n + 3)).castSucc.castSucc) (&(Fin.last (n + 5)))) ⟹
                    (&(Fin.last (n + 5)) =' &(Fin.last (n + 4)).castSucc)))))))

/-- `isSeqCodeFormula` is `Σ⁰₀`. -/
@[simp] theorem isSigma00_isSeqCodeFormula {n s : ℕ} (sc lc : L2.Term (α ⊕ Fin n)) :
    (isSeqCodeFormula (β := β) sc lc : BoundedFormula L2 α β n s).IsSigma00 := by
  simp [isSeqCodeFormula]

/-- Semantic characterization of `isSeqCodeFormula`. -/
@[simp] theorem realize_isSeqCodeFormula {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (sc lc : L2.Term (α ⊕ Fin n)) :
    (isSeqCodeFormula (β := β) sc lc : BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      IsSeqCode (sc.realize (Sum.elim v xs)) (lc.realize (Sum.elim v xs)) := by
  simp [isSeqCodeFormula, isSeqCode_iff, realize_liftAt_two_snoc, realize_liftAt_three_snoc,
    realize_liftAt_four_snoc, and_assoc]

/-- Bounded `Σ⁰₀` formula expressing `L2.IsBinarySeqCode sc lc`. -/
def isBinarySeqCodeFormula {n s : ℕ} (sc lc : L2.Term (α ⊕ Fin n)) :
    BoundedFormula L2 α β n s :=
  isSeqCodeFormula sc lc ⊓
    allLtN lc
      (allLtN (sc.liftAt 1 n + 1)
        (seqAtFormula (sc.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⟹
          ((&(Fin.last (n + 1)) =' 0) ⊔ (&(Fin.last (n + 1)) =' 1))))

/-- `isBinarySeqCodeFormula` is `Σ⁰₀`. -/
@[simp] theorem isSigma00_isBinarySeqCodeFormula {n s : ℕ} (sc lc : L2.Term (α ⊕ Fin n)) :
    (isBinarySeqCodeFormula (β := β) sc lc : BoundedFormula L2 α β n s).IsSigma00 := by
  simp [isBinarySeqCodeFormula]

/-- Semantic characterization of `isBinarySeqCodeFormula`. -/
@[simp] theorem realize_isBinarySeqCodeFormula {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (sc lc : L2.Term (α ⊕ Fin n)) :
    (isBinarySeqCodeFormula (β := β) sc lc : BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      IsBinarySeqCode (sc.realize (Sum.elim v xs)) (lc.realize (Sum.elim v xs)) := by
  simp [isBinarySeqCodeFormula, isBinarySeqCode_iff, realize_liftAt_two_snoc]

/-- Bounded `Σ⁰₀` formula expressing `L2.IsSeqPrefix sc tc`. -/
def isSeqPrefixFormula {n s : ℕ} (sc tc : L2.Term (α ⊕ Fin n)) :
    BoundedFormula L2 α β n s :=
  exLtN (sc + 1)
    (exLtN (tc.liftAt 1 n + 1)
      (isSeqCodeFormula (sc.liftAt 2 n) (&(Fin.last n).castSucc) ⊓
        isSeqCodeFormula (tc.liftAt 2 n) (&(Fin.last (n + 1))) ⊓
        leFormula (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⊓
        allLtN (&(Fin.last n).castSucc)
          (allLtN (sc.liftAt 3 n + (tc.liftAt 3 n + 1))
            (seqAtFormula (sc.liftAt 4 n)
                (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3))) ⇔
              seqAtFormula (tc.liftAt 4 n)
                (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3)))))))

/-- `isSeqPrefixFormula` is `Σ⁰₀`. -/
@[simp] theorem isSigma00_isSeqPrefixFormula {n s : ℕ} (sc tc : L2.Term (α ⊕ Fin n)) :
    (isSeqPrefixFormula (β := β) sc tc : BoundedFormula L2 α β n s).IsSigma00 := by
  simp [isSeqPrefixFormula]

/-- Semantic characterization of `isSeqPrefixFormula`. -/
@[simp] theorem realize_isSeqPrefixFormula {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (sc tc : L2.Term (α ⊕ Fin n)) :
    (isSeqPrefixFormula (β := β) sc tc : BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      IsSeqPrefix (sc.realize (Sum.elim v xs)) (tc.realize (Sum.elim v xs)) := by
  simp [isSeqPrefixFormula, isSeqPrefix_iff, realize_liftAt_two_snoc, realize_liftAt_three_snoc,
    realize_liftAt_four_snoc, and_assoc]

end Formulas

end TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrder.CodedSet

open TauCeti.SecondOrderArithmetic
open scoped TauCeti.SecondOrder

section Trees

variable {N : Type w} [L2.Structure N]

/-- Coded total function `g : N → N` inside `M`, represented by its graph of pairs `(i, j)`. -/
def IsNatSeq {M : Model N} (g : CodedSet M) : Prop :=
  (∀ p ∈ g, ∃ i j : N, p = L2.pair i j) ∧
  ∀ i : N, ∃! j : N, L2.pair i j ∈ g

theorem isNatSeq_iff {M : Model N} (g : CodedSet M) :
    g.IsNatSeq ↔
      (∀ p ∈ g, ∃ i j : N, p = L2.pair i j) ∧
      ∀ i : N, ∃! j : N, L2.pair i j ∈ g :=
  (Iff.rfl)

/-- `f : CodedSet M` codes an infinite path through a coded tree `T` in `M` [S, I.6.5]. -/
def IsNatPath {M : Model N} (f T : CodedSet M) : Prop :=
  f.IsNatSeq ∧
  ∀ k : N, ∃ s ∈ T, L2.IsSeqCode s k ∧ ∀ i j : N, L2.lt i k → (L2.pair i j ∈ f ↔ L2.SeqAt s i j)

theorem isNatPath_iff {M : Model N} (f T : CodedSet M) :
    f.IsNatPath T ↔
      f.IsNatSeq ∧
      ∀ k : N, ∃ s ∈ T, L2.IsSeqCode s k ∧
        ∀ i j : N, L2.lt i k → (L2.pair i j ∈ f ↔ L2.SeqAt s i j) :=
  (Iff.rfl)

/-- `T : CodedSet M` is a coded binary tree in `2^{<N}` [S, I.10.1]. -/
def IsBinaryTree {M : Model N} (T : CodedSet M) : Prop :=
  (∀ s ∈ T, ∃ l : N, L2.IsBinarySeqCode s l) ∧
  ∀ s t : N, t ∈ T → L2.IsSeqPrefix s t → s ∈ T

theorem isBinaryTree_iff {M : Model N} (T : CodedSet M) :
    T.IsBinaryTree ↔
      (∀ s ∈ T, ∃ l : N, L2.IsBinarySeqCode s l) ∧
      ∀ s t : N, t ∈ T → L2.IsSeqPrefix s t → s ∈ T :=
  (Iff.rfl)

/-- `T : CodedSet M` is a coded infinite binary tree in `M` [S, I.10.1]. -/
def IsInfiniteBinaryTree {M : Model N} (T : CodedSet M) : Prop :=
  T.IsBinaryTree ∧ ∀ k : N, ∃ s ∈ T, L2.IsBinarySeqCode s k

theorem isInfiniteBinaryTree_iff {M : Model N} (T : CodedSet M) :
    T.IsInfiniteBinaryTree ↔ T.IsBinaryTree ∧ ∀ k : N, ∃ s ∈ T, L2.IsBinarySeqCode s k :=
  (Iff.rfl)

/-- `f : CodedSet M` codes an infinite binary path through `T` in `M` [S, I.10.1]. -/
def IsPath {M : Model N} (f T : CodedSet M) : Prop :=
  f.IsNatPath T ∧ ∀ i j : N, L2.pair i j ∈ f → j = L2.zero ∨ j = L2.one

theorem isPath_iff {M : Model N} (f T : CodedSet M) :
    f.IsPath T ↔ f.IsNatPath T ∧ ∀ i j : N, L2.pair i j ∈ f → j = L2.zero ∨ j = L2.one :=
  (Iff.rfl)

end Trees

end TauCeti.SecondOrder.CodedSet
