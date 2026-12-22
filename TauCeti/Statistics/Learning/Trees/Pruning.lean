/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Minimal cost-complexity pruning

A classification tree is grown large and then pruned back. Every node `t` of the tree carries its
resubstitution cost `R(t)`, the cost the tree would have on the training sample if `t` were made
a leaf. The cost of a tree is the sum of the costs of its leaves, and for a complexity parameter
`α` its cost-complexity is `R_α(T) = R(T) + α |T|`, where `|T|` is the number of leaves. Pruning
turns internal nodes into leaves, keeping the cost the node carries.

The main result is that of Breiman, Friedman, Olshen and Stone: for every `α` there is a unique
smallest pruned subtree `T(α)` minimizing `R_α`, smallest in the sense that it is a pruned subtree
of every other minimizer, and `T(α')` is a pruned subtree of `T(α)` when `α ≤ α'`. No condition
on the costs or on the sign of `α` is needed; Breiman et al. state the result for `α ≥ 0`.

The minimizer is computed by the recursion of Breiman et al.: the least cost-complexity
`minCostComplexity α T` of a pruned subtree of `node r l m` is `min (r + α) (m_l + m_m)`, where
`m_l` and `m_m` are those of the children, and the smallest minimizer prunes the node exactly
when `r + α ≤ m_l + m_m`.

## Main definitions

* `TauCeti.CostTree`: a finite binary tree whose every node carries a real cost.
* `TauCeti.CostTree.cost`, `TauCeti.CostTree.numLeaves`, `TauCeti.CostTree.costComplexity`:
  the cost `R(T)`, the number of leaves `|T|` and the cost-complexity `R(T) + α |T|`.
* `TauCeti.CostTree.IsPruning S T`: `S` is a pruned subtree of `T`.
* `TauCeti.CostTree.IsSmallestMinimizer α T S`: `S` minimizes `R_α` among the pruned subtrees of
  `T` and is a pruned subtree of every other minimizer.
* `TauCeti.CostTree.minCostComplexity α T`: the least cost-complexity of a pruned subtree of `T`.
* `TauCeti.CostTree.smallestMinimizer α T`: the smallest minimizing pruned subtree of `T`.

## Main results

* `TauCeti.CostTree.IsPruning.refl`, `TauCeti.CostTree.IsPruning.trans`,
  `TauCeti.CostTree.IsPruning.antisymm`: being a pruned subtree is a partial order.
* `TauCeti.CostTree.minCostComplexity_le_costComplexity`,
  `TauCeti.CostTree.costComplexity_smallestMinimizer`: `minCostComplexity α T` is the least
  cost-complexity of a pruned subtree of `T`, attained by `smallestMinimizer α T`.
* `TauCeti.CostTree.isSmallestMinimizer_smallestMinimizer`,
  `TauCeti.CostTree.isSmallestMinimizer_iff`: `smallestMinimizer α T` is the unique smallest
  minimizer.
* `TauCeti.CostTree.isPruning_smallestMinimizer_of_le`: `T(α')` is a pruned subtree of `T(α)`
  for `α ≤ α'`.
* `TauCeti.CostTree.existsUnique_isSmallestMinimizer`: minimal cost-complexity pruning
  (Breiman et al., Theorems 10.7 and 10.9).

## References

* L. Breiman, J. H. Friedman, R. A. Olshen and C. J. Stone, *Classification and Regression
  Trees*, Wadsworth, 1984, Chapter 10, Theorem 10.7, p. 285, and Theorem 10.9, p. 286.
-/

public section

namespace TauCeti

/-- A finite binary classification tree whose every node carries its resubstitution cost `R(t)`,
the cost of the node if it were made a leaf. -/
inductive CostTree : Type
  | leaf (r : ℝ) : CostTree
  | node (r : ℝ) (left right : CostTree) : CostTree

namespace CostTree

/-- The resubstitution cost `R(T)`, the sum of the costs of the leaves. -/
def cost : CostTree → ℝ
  | leaf r => r
  | node _ l r => cost l + cost r

/-- The number `|T|` of leaves. -/
def numLeaves : CostTree → ℕ
  | leaf _ => 1
  | node _ l r => numLeaves l + numLeaves r

/-- The cost-complexity `R_α(T) = R(T) + α |T|`. -/
def costComplexity (α : ℝ) (T : CostTree) : ℝ := cost T + α * numLeaves T

@[simp]
theorem cost_leaf (r : ℝ) : cost (leaf r) = r := by
  rw [cost]

@[simp]
theorem cost_node (r : ℝ) (l m : CostTree) : cost (node r l m) = cost l + cost m := by
  rw [cost]

@[simp]
theorem numLeaves_leaf (r : ℝ) : numLeaves (leaf r) = 1 := by
  rw [numLeaves]

@[simp]
theorem numLeaves_node (r : ℝ) (l m : CostTree) :
    numLeaves (node r l m) = numLeaves l + numLeaves m := by
  rw [numLeaves]

/-- Every tree has at least one leaf. -/
theorem numLeaves_pos (T : CostTree) : 0 < numLeaves T := by
  induction T with
  | leaf r => simp
  | node r l m hl _ => simp only [numLeaves_node]; omega

theorem costComplexity_def (α : ℝ) (T : CostTree) :
    costComplexity α T = cost T + α * numLeaves T := by
  rw [costComplexity]

@[simp]
theorem costComplexity_leaf (α r : ℝ) : costComplexity α (leaf r) = r + α := by
  simp [costComplexity_def]

@[simp]
theorem costComplexity_node (α r : ℝ) (l m : CostTree) :
    costComplexity α (node r l m) = costComplexity α l + costComplexity α m := by
  simp only [costComplexity_def, cost_node, numLeaves_node, Nat.cast_add, mul_add]
  linarith

@[simp]
theorem costComplexity_zero (T : CostTree) : costComplexity 0 T = cost T := by
  simp [costComplexity_def]

/-- Raising the complexity parameter from `α` to `α'` raises the cost-complexity by at least
`α' - α`, since every tree has a leaf. -/
theorem costComplexity_add_sub_le {α α' : ℝ} (h : α ≤ α') (T : CostTree) :
    costComplexity α T + (α' - α) ≤ costComplexity α' T := by
  have h1 : (1 : ℝ) ≤ numLeaves T := mod_cast numLeaves_pos T
  have : (α' - α) * 1 ≤ (α' - α) * numLeaves T := mul_le_mul_of_nonneg_left h1 (by linarith)
  simp only [costComplexity_def]
  linarith

/-- `IsPruning S T`: `S` is a pruned subtree of `T`, obtained by turning internal nodes of `T`
into leaves. -/
inductive IsPruning : CostTree → CostTree → Prop
  | leaf (r : ℝ) : IsPruning (leaf r) (leaf r)
  | prune (r : ℝ) (l l' : CostTree) : IsPruning (leaf r) (node r l l')
  | node (r : ℝ) {l l' m m' : CostTree} : IsPruning l' l → IsPruning m' m →
      IsPruning (node r l' m') (node r l m)

/-- Every tree is a pruned subtree of itself. -/
@[refl]
theorem IsPruning.refl (T : CostTree) : IsPruning T T := by
  induction T with
  | leaf r => exact .leaf r
  | node r l m hl hm => exact .node r hl hm

/-- The pruned subtrees of a leaf: the leaf itself. -/
@[simp]
theorem isPruning_leaf_iff {S : CostTree} {r : ℝ} : IsPruning S (leaf r) ↔ S = leaf r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl _⟩
  cases h
  rfl

/-- The pruned subtrees of a node: the node turned into a leaf, and the nodes over pruned
subtrees of the children. -/
theorem isPruning_node_iff {S l m : CostTree} {r : ℝ} :
    IsPruning S (node r l m) ↔
      S = leaf r ∨ ∃ l' m', IsPruning l' l ∧ IsPruning m' m ∧ S = node r l' m' := by
  constructor
  · rintro (_ | _ | ⟨_, hl, hm⟩)
    · exact .inl rfl
    · exact .inr ⟨_, _, hl, hm, rfl⟩
  · rintro (rfl | ⟨l', m', hl, hm, rfl⟩)
    · exact .prune r l m
    · exact .node r hl hm

/-- A pruned subtree of a pruned subtree is a pruned subtree. -/
theorem IsPruning.trans {S T U : CostTree} (hST : IsPruning S T) (hTU : IsPruning T U) :
    IsPruning S U := by
  induction hTU generalizing S with
  | leaf r => exact hST
  | prune r l l' =>
    rw [isPruning_leaf_iff.1 hST]
    exact .prune r l l'
  | node r _ _ ihl ihm =>
    rcases isPruning_node_iff.1 hST with rfl | ⟨l', m', hl, hm, rfl⟩
    · exact .prune r _ _
    · exact .node r (ihl hl) (ihm hm)

/-- Two trees that are pruned subtrees of each other are equal. -/
theorem IsPruning.antisymm {S T : CostTree} (hST : IsPruning S T) (hTS : IsPruning T S) :
    S = T := by
  induction hST with
  | leaf r => rfl
  | prune r l l' => cases hTS
  | node r _ _ ihl ihm =>
    cases hTS with
    | node _ hl hm => rw [ihl hl, ihm hm]

/-- `S` is the smallest minimizing pruned subtree of `T` for `R_α`: it minimizes `R_α` among the
pruned subtrees of `T` and is a pruned subtree of every other minimizer. -/
def IsSmallestMinimizer (α : ℝ) (T S : CostTree) : Prop :=
  IsPruning S T ∧ (∀ S', IsPruning S' T → costComplexity α S ≤ costComplexity α S') ∧
    ∀ S', IsPruning S' T → (∀ S'', IsPruning S'' T → costComplexity α S' ≤ costComplexity α S'') →
      IsPruning S S'

theorem isSmallestMinimizer_def (α : ℝ) (T S : CostTree) :
    IsSmallestMinimizer α T S ↔
      IsPruning S T ∧ (∀ S', IsPruning S' T → costComplexity α S ≤ costComplexity α S') ∧
        ∀ S', IsPruning S' T →
          (∀ S'', IsPruning S'' T → costComplexity α S' ≤ costComplexity α S'') →
            IsPruning S S' := Iff.rfl

/-- The least cost-complexity `R_α` of a pruned subtree of `T`, computed by the recursion
`min (r + α) (m_l + m_m)` at a node. -/
def minCostComplexity (α : ℝ) : CostTree → ℝ
  | leaf r => r + α
  | node r l m => min (r + α) (minCostComplexity α l + minCostComplexity α m)

@[simp]
theorem minCostComplexity_leaf (α r : ℝ) : minCostComplexity α (leaf r) = r + α := by
  rw [minCostComplexity]

@[simp]
theorem minCostComplexity_node (α r : ℝ) (l m : CostTree) :
    minCostComplexity α (node r l m) =
      min (r + α) (minCostComplexity α l + minCostComplexity α m) := by
  rw [minCostComplexity]

/-- The smallest pruned subtree of `T` minimizing `R_α`: a node is pruned exactly when its own
cost-complexity `r + α` is at most the least cost-complexity of a pruning below it. -/
noncomputable def smallestMinimizer (α : ℝ) : CostTree → CostTree
  | leaf r => leaf r
  | node r l m =>
    if r + α ≤ minCostComplexity α l + minCostComplexity α m then leaf r
    else node r (smallestMinimizer α l) (smallestMinimizer α m)

@[simp]
theorem smallestMinimizer_leaf (α r : ℝ) : smallestMinimizer α (leaf r) = leaf r := by
  rw [smallestMinimizer]

theorem smallestMinimizer_node_of_le {α r : ℝ} {l m : CostTree}
    (h : r + α ≤ minCostComplexity α l + minCostComplexity α m) :
    smallestMinimizer α (node r l m) = leaf r := by
  rw [smallestMinimizer, ite_eq_left h]

theorem smallestMinimizer_node_of_lt {α r : ℝ} {l m : CostTree}
    (h : minCostComplexity α l + minCostComplexity α m < r + α) :
    smallestMinimizer α (node r l m) =
      node r (smallestMinimizer α l) (smallestMinimizer α m) := by
  rw [smallestMinimizer, ite_eq_right h.not_ge]

/-- Every pruned subtree of `T` has cost-complexity at least `minCostComplexity α T`. -/
theorem minCostComplexity_le_costComplexity {α : ℝ} {S T : CostTree} (h : IsPruning S T) :
    minCostComplexity α T ≤ costComplexity α S := by
  induction h with
  | leaf r => simp
  | prune r l l' => simp
  | node r _ _ ihl ihm =>
    rw [minCostComplexity_node, costComplexity_node]
    exact min_le_of_right_le (add_le_add ihl ihm)

/-- `smallestMinimizer α T` is a pruned subtree of `T`. -/
theorem isPruning_smallestMinimizer (α : ℝ) (T : CostTree) :
    IsPruning (smallestMinimizer α T) T := by
  induction T with
  | leaf r => simp
  | node r l m hl hm =>
    rcases le_or_gt (r + α) (minCostComplexity α l + minCostComplexity α m) with h | h
    · rw [smallestMinimizer_node_of_le h]
      exact .prune r l m
    · rw [smallestMinimizer_node_of_lt h]
      exact .node r hl hm

/-- `smallestMinimizer α T` attains the least cost-complexity `minCostComplexity α T`. -/
theorem costComplexity_smallestMinimizer (α : ℝ) (T : CostTree) :
    costComplexity α (smallestMinimizer α T) = minCostComplexity α T := by
  induction T with
  | leaf r => simp
  | node r l m hl hm =>
    rcases le_or_gt (r + α) (minCostComplexity α l + minCostComplexity α m) with h | h
    · rw [smallestMinimizer_node_of_le h, minCostComplexity_node, min_eq_left h,
        costComplexity_leaf]
    · rw [smallestMinimizer_node_of_lt h, minCostComplexity_node, min_eq_right h.le,
        costComplexity_node, hl, hm]

/-- A pruned subtree of `T` minimizes `R_α` exactly when it attains `minCostComplexity α T`. -/
theorem forall_costComplexity_le_iff {α : ℝ} {S T : CostTree} (hS : IsPruning S T) :
    (∀ S', IsPruning S' T → costComplexity α S ≤ costComplexity α S') ↔
      costComplexity α S = minCostComplexity α T := by
  refine ⟨fun h ↦ ?_, fun h S' hS' ↦ h ▸ minCostComplexity_le_costComplexity hS'⟩
  refine le_antisymm ?_ (minCostComplexity_le_costComplexity hS)
  rw [← costComplexity_smallestMinimizer]
  exact h _ (isPruning_smallestMinimizer α T)

/-- `smallestMinimizer α T` is a pruned subtree of every pruned subtree of `T` that attains the
least cost-complexity. -/
theorem isPruning_smallestMinimizer_of_costComplexity_eq {α : ℝ} {S T : CostTree}
    (hS : IsPruning S T) (h : costComplexity α S = minCostComplexity α T) :
    IsPruning (smallestMinimizer α T) S := by
  induction hS with
  | leaf r => simp
  | prune r l m =>
    rw [costComplexity_leaf, minCostComplexity_node, eq_comm, min_eq_left_iff] at h
    rw [smallestMinimizer_node_of_le h]
  | @node r l l' m m' hl hm ihl ihm =>
    rcases le_or_gt (r + α) (minCostComplexity α l + minCostComplexity α m) with hr | hr
    · rw [smallestMinimizer_node_of_le hr]
      exact .prune r l' m'
    · rw [smallestMinimizer_node_of_lt hr]
      rw [costComplexity_node, minCostComplexity_node, min_eq_right hr.le] at h
      have hl' := minCostComplexity_le_costComplexity (α := α) hl
      have hm' := minCostComplexity_le_costComplexity (α := α) hm
      exact .node r (ihl (by linarith)) (ihm (by linarith))

/-- `smallestMinimizer α T` is a smallest minimizing pruned subtree of `T`. -/
theorem isSmallestMinimizer_smallestMinimizer (α : ℝ) (T : CostTree) :
    IsSmallestMinimizer α T (smallestMinimizer α T) :=
  ⟨isPruning_smallestMinimizer α T,
    (forall_costComplexity_le_iff (isPruning_smallestMinimizer α T)).2
      (costComplexity_smallestMinimizer α T),
    fun _ hS' h ↦ isPruning_smallestMinimizer_of_costComplexity_eq hS'
      ((forall_costComplexity_le_iff hS').1 h)⟩

/-- The smallest minimizing pruned subtree of `T` is `smallestMinimizer α T`. -/
theorem isSmallestMinimizer_iff {α : ℝ} {T S : CostTree} :
    IsSmallestMinimizer α T S ↔ S = smallestMinimizer α T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isSmallestMinimizer_smallestMinimizer α T⟩
  have h' := isSmallestMinimizer_smallestMinimizer α T
  exact (h.2.2 _ h'.1 h'.2.1).antisymm (h'.2.2 _ h.1 h.2.1)

/-- Raising the complexity parameter from `α` to `α'` raises the least cost-complexity by at
least `α' - α`. -/
theorem minCostComplexity_add_sub_le {α α' : ℝ} (h : α ≤ α') (T : CostTree) :
    minCostComplexity α T + (α' - α) ≤ minCostComplexity α' T := by
  rw [← costComplexity_smallestMinimizer α' T]
  exact (add_le_add_left (minCostComplexity_le_costComplexity
    (isPruning_smallestMinimizer α' T)) _).trans (costComplexity_add_sub_le h _)

/-- Nesting: for `α ≤ α'`, the smallest minimizer for `α'` is a pruned subtree of the smallest
minimizer for `α`. -/
theorem isPruning_smallestMinimizer_of_le {α α' : ℝ} (h : α ≤ α') (T : CostTree) :
    IsPruning (smallestMinimizer α' T) (smallestMinimizer α T) := by
  induction T with
  | leaf r => simp
  | node r l m hl hm =>
    rcases le_or_gt (r + α') (minCostComplexity α' l + minCostComplexity α' m) with h' | h'
    · rw [smallestMinimizer_node_of_le h']
      rcases le_or_gt (r + α) (minCostComplexity α l + minCostComplexity α m) with hr | hr
      · rw [smallestMinimizer_node_of_le hr]
      · rw [smallestMinimizer_node_of_lt hr]
        exact .prune r _ _
    · have hl' := minCostComplexity_add_sub_le h l
      have hm' := minCostComplexity_add_sub_le h m
      rw [smallestMinimizer_node_of_lt h', smallestMinimizer_node_of_lt (by linarith)]
      exact .node r hl hm

/-- **Minimal cost-complexity pruning** (Breiman et al., Theorems 10.7 and 10.9): for every `α`
the smallest minimizing pruned subtree exists and is unique, and it decreases (as a pruned
subtree) when `α` increases. -/
theorem existsUnique_isSmallestMinimizer (T : CostTree) :
    (∀ α : ℝ, ∃! S, IsSmallestMinimizer α T S) ∧
      ∀ α α' : ℝ, α ≤ α' → ∀ S S', IsSmallestMinimizer α T S →
        IsSmallestMinimizer α' T S' → IsPruning S' S := by
  refine ⟨fun α ↦ ⟨_, isSmallestMinimizer_smallestMinimizer α T,
    fun _ ↦ isSmallestMinimizer_iff.1⟩, fun α α' h S S' hS hS' ↦ ?_⟩
  rw [isSmallestMinimizer_iff.1 hS, isSmallestMinimizer_iff.1 hS']
  exact isPruning_smallestMinimizer_of_le h T

end CostTree

end TauCeti
