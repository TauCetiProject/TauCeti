/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.WellFoundedTree

/-!
# Leftmost infinite branch of a binary descriptive tree

For an infinite binary tree `T : Descriptive.tree Bool`, the **leftmost infinite branch**
`Descriptive.Tree.leftmostBranch T : ℕ → Bool` is built greedily from its finite prefixes
`Descriptive.Tree.leftmostPrefix T : ℕ → List Bool`, choosing `false` at each step whenever the
residual subtree `Descriptive.Tree.subAt T (σ ++ [false])` is infinite, and `true` otherwise.

## Main definitions

* `Descriptive.Tree.leftmostPrefix`: the `n`-th prefix along the leftmost infinite branch of `T`.
* `Descriptive.Tree.leftmostBranch`: the leftmost infinite branch of `T`.

## Main results

* `Descriptive.Tree.infinite_subAt_concat_of_infinite`: an infinite residual binary subtree stays
  infinite on at least one of its two one-bit extensions.
* `Descriptive.Tree.isBranch_leftmostBranch`: every infinite binary tree contains `leftmostBranch T`
  as an infinite branch.
* `Descriptive.Tree.leftmostBranch_eq_false_of_isBranch`: at any position where `leftmostBranch T`
  first diverges from another infinite branch `g`, `leftmostBranch T` takes `false`.
* `Descriptive.Tree.leftmostPrefix_eq_natRec` and `Descriptive.Tree.leftmostBranch_eq_not_dec`:
  explicit primitive-recursive characterizations of `leftmostPrefix` and `leftmostBranch` from any
  Boolean decider for infiniteness of residual subtrees.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §2.8.17.
-/

public section

namespace Descriptive.Tree

open scoped Classical in
/-- The `n`-th prefix along the leftmost infinite branch of a binary tree `T`, greedily
preferring `false` whenever the residual subtree at `σ ++ [false]` is infinite. -/
noncomputable def leftmostPrefix (T : tree Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let σ := leftmostPrefix T n
    if (subAt T (σ ++ [false]) : Set (List Bool)).Infinite then σ ++ [false] else σ ++ [true]

open scoped Classical in
/-- The **leftmost infinite branch** of a binary tree `T`: the `n`-th bit is `false` when the
residual subtree at `leftmostPrefix T n ++ [false]` is infinite, and `true` otherwise
[DM, 2.8.17]. -/
noncomputable def leftmostBranch (T : tree Bool) (n : ℕ) : Bool :=
  if (subAt T (leftmostPrefix T n ++ [false]) : Set (List Bool)).Infinite then false else true

/-- At depth `0`, the leftmost prefix is `[]`. -/
@[simp]
theorem leftmostPrefix_zero (T : tree Bool) : leftmostPrefix T 0 = [] :=
  (rfl)

/-- Each leftmost prefix extends the previous one by the corresponding bit of `leftmostBranch T`. -/
theorem leftmostPrefix_succ (T : tree Bool) (n : ℕ) :
    leftmostPrefix T (n + 1) = leftmostPrefix T n ++ [leftmostBranch T n] := by
  simp only [leftmostPrefix, leftmostBranch]
  split_ifs <;> rfl

/-- `leftmostBranch T n = false` iff `subAt T (leftmostPrefix T n ++ [false])` is infinite. -/
theorem leftmostBranch_eq_false_iff (T : tree Bool) (n : ℕ) :
    leftmostBranch T n = false ↔
      (subAt T (leftmostPrefix T n ++ [false]) : Set (List Bool)).Infinite := by
  classical
  simp [leftmostBranch]

/-- `leftmostBranch T n = true` iff `subAt T (leftmostPrefix T n ++ [false])` is finite. -/
theorem leftmostBranch_eq_true_iff (T : tree Bool) (n : ℕ) :
    leftmostBranch T n = true ↔
      (subAt T (leftmostPrefix T n ++ [false]) : Set (List Bool)).Finite := by
  classical
  simp [leftmostBranch, Set.not_infinite]

/-- `leftmostPrefix T n` equals the `n`-th initial segment of `leftmostBranch T`. -/
theorem leftmostPrefix_eq_initialSegment (T : tree Bool) (n : ℕ) :
    leftmostPrefix T n = initialSegment (leftmostBranch T) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [leftmostPrefix_succ, ih, initialSegment_succ]

/-- If `subAt T σ` is infinite on a binary tree `T`, then at least one of `subAt T (σ ++ [false])`
and `subAt T (σ ++ [true])` is infinite. -/
theorem infinite_subAt_concat_of_infinite {T : tree Bool} {σ : List Bool}
    (hσ : (subAt T σ : Set (List Bool)).Infinite) :
    (subAt T (σ ++ [false]) : Set (List Bool)).Infinite ∨
      (subAt T (σ ++ [true]) : Set (List Bool)).Infinite := by
  by_contra! hfin
  have hsub : (subAt T σ : Set (List Bool)) ⊆
      {[]} ∪ (false :: ·) '' (subAt T (σ ++ [false]) : Set (List Bool)) ∪
        (true :: ·) '' (subAt T (σ ++ [true]) : Set (List Bool)) := by
    rintro (_ | ⟨b, τ⟩) hτ
    · exact Or.inl (Or.inl rfl)
    · cases b
      · refine Or.inl (Or.inr ⟨τ, ?_, rfl⟩)
        rw [SetLike.mem_coe, mem_subAt] at hτ ⊢
        simpa [List.append_assoc] using hτ
      · refine Or.inr ⟨τ, ?_, rfl⟩
        rw [SetLike.mem_coe, mem_subAt] at hτ ⊢
        simpa [List.append_assoc] using hτ
  exact hσ
    ((((Set.finite_singleton []).union (hfin.1.image _)).union (hfin.2.image _)).subset hsub)

/-- For an infinite binary tree `T`, every prefix `leftmostPrefix T n` has an infinite residual
subtree. -/
theorem infinite_subAt_leftmostPrefix {T : tree Bool} (hT : (T : Set (List Bool)).Infinite)
    (n : ℕ) : (subAt T (leftmostPrefix T n) : Set (List Bool)).Infinite := by
  induction n with
  | zero => simpa using hT
  | succ n ih =>
    rw [leftmostPrefix_succ]
    by_cases h : (subAt T (leftmostPrefix T n ++ [false]) : Set (List Bool)).Infinite
    · rw [(leftmostBranch_eq_false_iff T n).2 h]
      exact h
    · rw [(leftmostBranch_eq_true_iff T n).2 (Set.not_infinite.1 h)]
      exact (infinite_subAt_concat_of_infinite ih).resolve_left h

/-- Every infinite binary tree `T` admits `leftmostBranch T` as an infinite branch. -/
theorem isBranch_leftmostBranch {T : tree Bool} (hT : (T : Set (List Bool)).Infinite) :
    IsBranch T (leftmostBranch T) :=
  isBranch_iff.2 fun n => by
    obtain ⟨τ, hτ⟩ := (infinite_subAt_leftmostPrefix hT n).nonempty
    rw [← leftmostPrefix_eq_initialSegment]
    exact mem_of_append ((mem_subAt _ _ _).1 hτ)

/-- Every initial segment of an infinite branch `g` of `T` has an infinite residual subtree. -/
theorem infinite_subAt_initialSegment_of_isBranch {T : tree Bool} {g : ℕ → Bool}
    (hg : IsBranch T g) (n : ℕ) :
    (subAt T (initialSegment g n) : Set (List Bool)).Infinite := by
  let tail (k : ℕ) : List Bool := List.ofFn fun i : Fin k => g (n + i)
  have happ (k : ℕ) : initialSegment g n ++ tail k = initialSegment g (n + k) := by
    induction k with
    | zero => simp [tail]
    | succ k ih =>
      simp only [tail, List.ofFn_succ', Fin.val_castSucc, Fin.val_last, List.concat_eq_append,
        ← List.append_assoc, ih, ← Nat.add_assoc, initialSegment_succ]
  refine Set.infinite_of_injective_forall_mem (f := tail) (fun j k hjk => ?_) fun k => ?_
  · simpa [tail] using congrArg List.length hjk
  · rw [SetLike.mem_coe, mem_subAt, happ k]
    exact isBranch_iff.1 hg (n + k)

/-- At the first coordinate where `leftmostBranch T` could differ from another branch `g`, if
`g n = false` then `leftmostBranch T n = false`. -/
theorem leftmostBranch_eq_false_of_isBranch {T : tree Bool} {g : ℕ → Bool} (hg : IsBranch T g)
    {n : ℕ} (hpref : ∀ i < n, leftmostBranch T i = g i) (hgn : g n = false) :
    leftmostBranch T n = false := by
  rw [leftmostBranch_eq_false_iff, leftmostPrefix_eq_initialSegment,
    initialSegment_eq_initialSegment_iff.2 hpref, ← hgn, ← initialSegment_succ]
  exact infinite_subAt_initialSegment_of_isBranch hg (n + 1)

/-- Given a Boolean decider `dec` for infiniteness of residual subtrees of `T`, `leftmostPrefix T`
is computed by primitive recursion from `dec`. -/
theorem leftmostPrefix_eq_natRec {T : tree Bool} {dec : List Bool → Bool}
    (hdec : ∀ σ, dec σ = true ↔ (subAt T σ : Set (List Bool)).Infinite) (n : ℕ) :
    leftmostPrefix T n =
      Nat.rec [] (fun _ σ => cond (dec (σ ++ [false])) (σ ++ [false]) (σ ++ [true])) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [leftmostPrefix_succ]
    dsimp only
    rw [← ih]
    by_cases h : (subAt T (leftmostPrefix T n ++ [false]) : Set (List Bool)).Infinite
    · simp [(leftmostBranch_eq_false_iff T n).2 h, (hdec _).2 h]
    · have hfalse : dec (leftmostPrefix T n ++ [false]) = false :=
        Bool.eq_false_iff.2 fun ht => h ((hdec _).1 ht)
      simp [(leftmostBranch_eq_true_iff T n).2 (Set.not_infinite.1 h), hfalse]

/-- Given a Boolean decider `dec` for infiniteness of residual subtrees of `T`, `leftmostBranch T n`
equals `!dec (leftmostPrefix T n ++ [false])`. -/
theorem leftmostBranch_eq_not_dec {T : tree Bool} {dec : List Bool → Bool}
    (hdec : ∀ σ, dec σ = true ↔ (subAt T σ : Set (List Bool)).Infinite) (n : ℕ) :
    leftmostBranch T n = !dec (leftmostPrefix T n ++ [false]) := by
  by_cases h : (subAt T (leftmostPrefix T n ++ [false]) : Set (List Bool)).Infinite
  · simp [(leftmostBranch_eq_false_iff T n).2 h, (hdec _).2 h]
  · have hfalse : dec (leftmostPrefix T n ++ [false]) = false :=
      Bool.eq_false_iff.2 fun ht => h ((hdec _).1 ht)
    simp [(leftmostBranch_eq_true_iff T n).2 (Set.not_infinite.1 h), hfalse]

end Descriptive.Tree
