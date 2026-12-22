/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.SquareZeroPair
public import TauCeti.Algebra.Ring.LadderValley
public import TauCeti.Combinatorics.SimpleGraph.Finite
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Admissible
public import TauCeti.RepresentationTheory.Quiver.Preprojective.GraphOrientation
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Signless

/-!
# Path reduction in the type-`D` preprojective algebra

Number the nodes of `Dₙ` (`n ≥ 3`) as in `CartanMatrix.D`, and write `c = n - 3`. The two leaves
`0` and `1` are attached to the branch node `2`, and the nodes `2, 3, …, c + 2` form the long
arm. In the signless algebra `TauCeti.signlessPreprojectiveAlgebra` of the doubled graph write

* `x` and `y` for the backtracks `2 → 1 → 2` and `2 → 0 → 2`, and
* `q` for the backtrack `2 → 3 → 2` into the long arm.

The relation at a leaf says that the backtrack from the leaf vanishes, so `x * x = 0` and
`y * y = 0`, and the relation at the branch node says `x + y + q = 0`. Along the long arm, read
from the branch node, the relations are the ladder relations of
`TauCeti.Algebra.Ring.LadderValley` at every rung except the bottom one, and the ladder has only
`c` rungs; hence `q ^ (c + 1) = 0` (`TauCeti.pow_d_mul_u_eq_zero`). So `(x + y) ^ (c + 1) = 0`,
and every product of `c + 2` factors from `{x, y}` vanishes (`TauCeti.span_pair_pow_succ_eq_bot`).

A path is then rewritten, one arrow at a time, into one of the following normal forms: a valley
word on the long arm which does not reach the branch node; or a word of the shape
`(path out of 2) · w · (path into 2)`, where `w` lies in a power of the span of `{x, y}` and the
outer paths are the direct paths into and out of the branch node, with the entry allowed an
integer scalar, and have length at most `c + 1`. A long enough path has `w` in a power of degree
at least `c + 2`, so **every path of length at least `4 n` vanishes**. Below rank three the diagram
has no edges, and the same bound holds trivially. The bound `4 n` is not sharp; the sharp bound
`h - 1`, for the Coxeter number `h = 2 n - 2` of `Dₙ`, is not proved here.

The signless algebra of a bipartite graph is the preprojective algebra of each of its
orientations, by an explicit sign rescaling of the arrows. Thus the same bound holds in the
preprojective algebra `Π_k(Q)` of every orientation `Q` of `Dₙ`, over every commutative ring; the
relation ideal is admissible, and `Π_k(Q)` is finite-dimensional over every field.

## Main results

* `TauCeti.signlessPreprojectiveMk_D_ofPath_eq_zero_of_le`: paths of length at least `4 n` vanish
  in the signless algebra of `Dₙ`.
* `TauCeti.preprojectiveMk_D_ofPath_eq_zero_of_le`: the same in the preprojective algebra of every
  orientation of `Dₙ`.
* `TauCeti.isAdmissibleIdeal_preprojectiveIdeal_D`: the preprojective relation ideal of every
  orientation of `Dₙ` is admissible.
* `TauCeti.instFiniteDimensionalPreprojectiveAlgebraD` and
  `TauCeti.instFiniteDimensionalSignlessPreprojectiveAlgebraD`: the preprojective algebra of
  every orientation of `Dₙ`, and the signless algebra of `Dₙ`, are finite-dimensional.

## References

* W. Crawley-Boevey, *Quiver algebras, weighted projective lines, and the Deligne--Simpson
  problem*, Section 1, for the preprojective algebra and its local relations.
* S. Huerfano and M. Khovanov, *A category for the adjoint representation*, Section 6.1, for the
  signless relation and its comparison with the preprojective relation of a bipartite graph.
* C. M. Ringel, *The preprojective algebra of a quiver*, for the finite-Dynkin Frobenius property.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra DoubledQuiver

-- The finiteness structure of the orientation comparisons of
-- `TauCeti.RepresentationTheory.Quiver.Preprojective.GraphOrientation`.
attribute [local instance] SimpleGraph.neighborSetFintypeOfFinite

/-! ### Graphs with two leaves at the start of a long arm -/

section ForkGraph

variable (k : Type*) [CommRing k] {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ)

/-- The step away from the branch node `2` along the long arm, from rung `r` (the node `r + 2`) to
rung `r + 1`. It vanishes from rung `c` on. -/
private noncomputable def forkUp (r : ℕ) : signlessPreprojectiveAlgebra k (DoubledQuiver G) :=
  signlessArrow k G (r + 2) (r + 3)

/-- The step towards the branch node `2` along the long arm, from rung `r + 1` to rung `r`. -/
private noncomputable def forkDown (r : ℕ) : signlessPreprojectiveAlgebra k (DoubledQuiver G) :=
  signlessArrow k G (r + 3) (r + 2)

/-- The backtrack `2 → l → 2` from the branch node into the vertex `l`. -/
private noncomputable def forkTurn (l : ℕ) : signlessPreprojectiveAlgebra k (DoubledQuiver G) :=
  signlessArrow k G l 2 * signlessArrow k G 2 l

/-- The span of the two backtracks from the branch node into the leaves. -/
private noncomputable def forkSpan :
    Submodule ℤ (signlessPreprojectiveAlgebra k (DoubledQuiver G)) :=
  Submodule.span ℤ {forkTurn k G 1, forkTurn k G 0}

/-- The direct path from `i` into the branch node, followed by its source idempotent. -/
private noncomputable def forkEntry (i : ℕ)
    (E : signlessPreprojectiveAlgebra k (DoubledQuiver G)) :=
  if 2 ≤ i then ladderValley (forkUp k G) (forkDown k G) 0 (i - 2) 0 * E
  else signlessArrow k G i 2 * E

/-- An invariant bounding the length `L` of a path from the vertex `i₀` to the vertex `j` whose
source idempotent is `E`: the element `z` is one of

* an integer multiple of a valley word on the long arm, with rungs counted from the branch node,
  which stays at least one rung away from it;
* a climb from the branch node to `j` on the long arm, after an element `w` of
  `forkSpan k G ^ t` and an integer multiple `D` of the direct path into the branch node, where
  `L` is `2 * t` plus the length of the climb plus at most `c + 1`;
* the arrow from the branch node to the leaf `j`, after such `w` and `D`, where `L` is
  `2 * t + 1` plus at most `c + 1`;
* the empty path at a leaf. -/
private def ForkNormalForm (i₀ j L : ℕ) (E z : signlessPreprojectiveAlgebra k (DoubledQuiver G)) :
    Prop :=
  (∃ m s r : ℕ, ∃ ε : ℤ, 0 < m ∧ s + r = L ∧ m + s = i₀ - 2 ∧ m + r = j - 2 ∧
      z = ε • (ladderValley (forkUp k G) (forkDown k G) m s r * E)) ∨
  (∃ t s₀ : ℕ, ∃ w D, w ∈ forkSpan k G ^ t ∧ s₀ ≤ c + 1 ∧ 2 ≤ j ∧ L = s₀ + 2 * t + (j - 2) ∧
      z = ladderValley (forkUp k G) (forkDown k G) 0 0 (j - 2) * w * D ∧
      ∃ ε : ℤ, D = ε • forkEntry k G i₀ E) ∨
  (∃ t s₀ : ℕ, ∃ w D, w ∈ forkSpan k G ^ t ∧ s₀ ≤ c + 1 ∧ j < 2 ∧ L = s₀ + 2 * t + 1 ∧
      z = signlessArrow k G 2 j * w * D ∧ ∃ ε : ℤ, D = ε • forkEntry k G i₀ E) ∨
  (L = 0 ∧ j < 2 ∧ j = i₀ ∧ z = E)

variable {G} {c}
variable (hn : n = c + 3)
  (hG : ∀ i j : Fin n, G.Adj i j → (i : ℕ) + 1 = j ∧ 2 ≤ (i : ℕ) ∨ (j : ℕ) + 1 = i ∧ 2 ≤ (j : ℕ) ∨
    (i : ℕ) = 2 ∧ (j : ℕ) < 2 ∨ (j : ℕ) = 2 ∧ (i : ℕ) < 2)
include hn hG

omit hn in
/-- The relation at a vertex `v`, summed over a set `S` of vertices containing its neighbours. -/
private theorem sum_fork_relation (v : ℕ) (S : Finset ℕ)
    (hnbr : ∀ w < n, w ∉ S → ¬(v + 1 = w ∧ 2 ≤ v ∨ w + 1 = v ∧ 2 ≤ w ∨ v = 2 ∧ w < 2 ∨
      w = 2 ∧ v < 2)) :
    ∑ w ∈ S, signlessArrow k G w v * signlessArrow k G v w = 0 :=
  sum_signlessArrow_mul_signlessArrow_of_forall_adj_mem k G v S fun _ w hw hadj =>
    by_contra fun hwS => hnbr w hw hwS (hG _ _ hadj)

omit hn in
/-- An arrow vanishes between two vertices which are not adjacent. -/
private theorem signlessArrow_fork_eq_zero {i j : ℕ}
    (h : i < n → j < n → ¬(i + 1 = j ∧ 2 ≤ i ∨ j + 1 = i ∧ 2 ≤ j ∨ i = 2 ∧ j < 2 ∨
      j = 2 ∧ i < 2)) :
    signlessArrow k G i j = 0 :=
  signlessArrow_eq_zero k fun hi hj hij => h hi hj (hG _ _ hij)

/-- The long arm has no step away from the branch node beyond its far end. -/
private theorem forkUp_self_eq_zero : forkUp k G c = 0 :=
  signlessArrow_fork_eq_zero k hG (by omega)

omit hn in
/-- **The ladder relations of the long arm.** At every vertex of the long arm other than the
branch node, the backtrack away from the branch node cancels the backtrack towards it. -/
private theorem forkDown_mul_forkUp_add (w : ℕ) :
    forkDown k G (w + 1) * forkUp k G (w + 1) + forkUp k G w * forkDown k G w = 0 := by
  -- The rung `w + 1` is the vertex `w + 3`, with neighbours `w + 2` and `w + 4`.
  have h := sum_fork_relation k hG (w + 3) {w + 4, w + 2}
    (fun u _ hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; omega)
  rw [Finset.sum_pair (by omega)] at h
  simp only [forkUp, forkDown]
  rwa [show w + 1 + 3 = w + 4 by omega, show w + 1 + 2 = w + 3 by omega]

omit hn in
/-- **The relation at a leaf**: the backtrack from a leaf `l` vanishes. -/
private theorem signlessArrow_mul_signlessArrow_leaf {l : ℕ} (hl : l < 2) :
    signlessArrow k G 2 l * signlessArrow k G l 2 = 0 := by
  have h := sum_fork_relation k hG l {2}
    (fun u _ hu => by simp only [Finset.mem_singleton] at hu; omega)
  rwa [Finset.sum_singleton] at h

omit hn in
/-- **The relation at the branch node**: the backtrack into the long arm and the backtracks into
the two leaves sum to zero. -/
private theorem forkDown_mul_forkUp_add_forkTurn :
    forkDown k G 0 * forkUp k G 0 + (forkTurn k G 1 + forkTurn k G 0) = 0 := by
  have h := sum_fork_relation k hG 2 {3, 1, 0}
    (fun u _ hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; omega)
  rwa [Finset.sum_insert (by simp), Finset.sum_pair (by omega)] at h

omit hn in
/-- The backtracks into the leaves square to zero. -/
private theorem forkTurn_mul_self {l : ℕ} (hl : l < 2) :
    forkTurn k G l * forkTurn k G l = 0 := by
  rw [forkTurn, mul_assoc, ← mul_assoc (signlessArrow k G 2 l),
    signlessArrow_mul_signlessArrow_leaf k hG hl, zero_mul, mul_zero]

omit hn in
/-- The backtrack into the long arm is minus the sum of the backtracks into the leaves; in
particular it lies in their span. -/
private theorem forkDown_mul_forkUp_mem_forkSpan :
    forkDown k G 0 * forkUp k G 0 ∈ forkSpan k G := by
  rw [eq_neg_of_add_eq_zero_left (forkDown_mul_forkUp_add_forkTurn k hG)]
  exact neg_mem (add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))

omit hn in
/-- The two leaf backtracks sum to minus the backtrack into the long arm. -/
private theorem forkTurn_add_eq_neg_forkDown_mul_forkUp :
    forkTurn k G 1 + forkTurn k G 0 = -(forkDown k G 0 * forkUp k G 0) :=
  eq_neg_of_add_eq_zero_right (forkDown_mul_forkUp_add_forkTurn k hG)

/-- The sum of the two leaf backtracks has vanishing `(c + 1)`-st power. -/
private theorem forkTurn_add_pow_eq_zero :
    (forkTurn k G 1 + forkTurn k G 0) ^ (c + 1) = 0 := by
  -- The backtrack into the long arm is nilpotent, since the long arm has `c` rungs.
  have hq : (forkDown k G 0 * forkUp k G 0) ^ (c + 1) = 0 :=
    pow_d_mul_u_eq_zero (forkDown_mul_forkUp_add k hG) (forkUp_self_eq_zero k hn hG)
  rw [forkTurn_add_eq_neg_forkDown_mul_forkUp k hG, neg_pow, hq, mul_zero]

/-- The first long-arm arrow kills the `c`-th power of the sum of the leaf backtracks. -/
private theorem forkUp_mul_forkTurn_add_pow_eq_zero (hc : 0 < c) :
    forkUp k G 0 * (forkTurn k G 1 + forkTurn k G 0) ^ c = 0 := by
  have hrel (r : ℕ) := forkDown_mul_forkUp_add k hG r
  have hshift : (forkDown k G 1 * forkUp k G 1) ^ c = 0 := by
    have h := pow_d_mul_u_eq_zero
      (u := fun r => forkUp k G (r + 1)) (d := fun r => forkDown k G (r + 1))
      (fun r => hrel (r + 1)) (N := c - 1)
      (by simpa only [Nat.sub_add_cancel hc] using forkUp_self_eq_zero k hn hG)
    simpa only [zero_add, Nat.sub_add_cancel hc] using h
  have hu : forkUp k G 0 * (forkDown k G 0 * forkUp k G 0) ^ c = 0 := by
    rw [← mul_pow_mul, eq_neg_of_add_eq_zero_right (hrel 0), neg_pow, hshift,
      mul_zero, zero_mul]
  rw [forkTurn_add_eq_neg_forkDown_mul_forkUp k hG, neg_pow, ← mul_assoc,
    ((Commute.neg_one_right (forkUp k G 0)).pow_right c).eq, mul_assoc, hu, mul_zero]

/-- **Every product of `c + 2` backtracks into the leaves vanishes.** -/
private theorem forkSpan_pow_eq_bot {t : ℕ} (ht : c + 2 ≤ t) : forkSpan k G ^ t = ⊥ := by
  rw [← Submodule.zero_eq_bot]
  refine pow_eq_zero_of_le ht ?_
  rw [forkSpan, span_pair_pow_succ_eq_bot (forkTurn_mul_self k hG (by omega))
    (forkTurn_mul_self k hG (by omega)) (forkTurn_add_pow_eq_zero k hn hG), Submodule.zero_eq_bot]

/-! ### Normal forms of paths -/

omit hn hG in
/-- The empty word in the backtracks into the leaves. -/
private theorem one_mem_forkSpan_pow_zero : 1 ∈ forkSpan k G ^ 0 := by
  rw [pow_zero]
  exact Submodule.one_le.1 le_rfl

/-- One more arrow after a valley word on the long arm. -/
private theorem forkNormalForm_cons_valley {i₀ j j' L : ℕ}
    {E z : signlessPreprojectiveAlgebra k (DoubledQuiver G)} (hi₀ : i₀ < n)
    (hadj : j + 1 = j' ∧ 2 ≤ j ∨ j' + 1 = j ∧ 2 ≤ j' ∨ j = 2 ∧ j' < 2 ∨ j' = 2 ∧ j < 2)
    (h : ∃ m s r : ℕ, ∃ ε : ℤ, 0 < m ∧ s + r = L ∧ m + s = i₀ - 2 ∧ m + r = j - 2 ∧
      z = ε • (ladderValley (forkUp k G) (forkDown k G) m s r * E)) :
    ForkNormalForm k G c i₀ j' (L + 1) E (signlessArrow k G j j' * z) := by
  obtain ⟨m, s, r, ε, hm, hL, hs, hr, rfl⟩ := h
  rcases hadj with ⟨hj, hjc⟩ | ⟨hj, hj'⟩ | ⟨rfl, -⟩ | ⟨-, hj⟩
  · -- A step away from the branch node extends the climb.
    have harr : signlessArrow k G j j' = forkUp k G (m + r) := by
      rw [forkUp]
      congr 1 <;> omega
    refine .inl ⟨m, s, r + 1, ε, hm, by omega, hs, by omega, ?_⟩
    rw [harr, mul_smul_comm, ← mul_assoc, u_mul_ladderValley]
  · -- A step towards the branch node moves the bottom of the valley down by one rung.
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have harr : signlessArrow k G j j' = forkDown k G (m + r) := by
      rw [forkDown]
      congr 1 <;> omega
    have hz : signlessArrow k G j j' *
        (ε • (ladderValley (forkUp k G) (forkDown k G) (m + 1) s r * E)) =
        (ε * (-1) ^ r) • (ladderValley (forkUp k G) (forkDown k G) m (s + 1) r * E) := by
      rw [harr, mul_smul_comm, ← mul_assoc, d_mul_ladderValley (forkDown_mul_forkUp_add k hG),
        mul_assoc]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
    rw [hz]
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · -- The valley reaches the branch node: a climb out of it after a descent into it.
      have hj'r : j' - 2 = r := by omega
      refine .inr (.inl ⟨0, s + 1, 1, (ε * (-1) ^ r) • (ladderValley (forkUp k G)
        (forkDown k G) 0 (s + 1) 0 * E), one_mem_forkSpan_pow_zero k, by omega, hj', by omega,
        ?_, ?_⟩)
      · rw [hj'r, mul_one, mul_smul_comm, ← mul_assoc,
          ladderValley_zero_mul_ladderValley]
      · refine ⟨ε * (-1) ^ r, ?_⟩
        have hi : 2 ≤ i₀ := by omega
        have hs' : i₀ - 2 = s + 1 := by omega
        rw [forkEntry, ite_eq_left hi, hs']
    · exact .inl ⟨m, s + 1, r, ε * (-1) ^ r, hm', by omega, by omega, by omega, rfl⟩
  · omega
  · omega

omit hn in
/-- One more arrow after a word ending on the long arm, at or beyond the branch node. -/
private theorem forkNormalForm_cons_arm {i₀ j j' L : ℕ}
    {E z : signlessPreprojectiveAlgebra k (DoubledQuiver G)}
    (hadj : j + 1 = j' ∧ 2 ≤ j ∨ j' + 1 = j ∧ 2 ≤ j' ∨ j = 2 ∧ j' < 2 ∨ j' = 2 ∧ j < 2)
    (h : ∃ t s₀ : ℕ, ∃ w D, w ∈ forkSpan k G ^ t ∧ s₀ ≤ c + 1 ∧ 2 ≤ j ∧
      L = s₀ + 2 * t + (j - 2) ∧
      z = ladderValley (forkUp k G) (forkDown k G) 0 0 (j - 2) * w * D ∧
      ∃ ε : ℤ, D = ε • forkEntry k G i₀ E) :
    ForkNormalForm k G c i₀ j' (L + 1) E (signlessArrow k G j j' * z) := by
  obtain ⟨t, s₀, w, D, hw, hs₀, hjc, hL, rfl, hD⟩ := h
  rcases hadj with ⟨hj, -⟩ | ⟨hj, hj'⟩ | ⟨rfl, hj'⟩ | ⟨-, hj⟩
  · -- A step away from the branch node extends the climb.
    have harr : signlessArrow k G j j' = forkUp k G (j - 2) := by
      rw [forkUp]
      congr 1 <;> omega
    have hj'r : j' - 2 = j - 2 + 1 := by omega
    refine .inr (.inl ⟨t, s₀, w, D, hw, hs₀, by omega, by omega, ?_, hD⟩)
    rw [harr, ← mul_assoc, ← mul_assoc, hj'r, ← u_mul_ladderValley,
      zero_add]
  · -- A step towards the branch node turns the climb back: one more backtrack, into the arm.
    obtain ⟨r, hr⟩ : ∃ r, j - 2 = r + 1 := ⟨j - 3, by omega⟩
    have harr : signlessArrow k G j j' = forkDown k G r := by
      rw [forkDown]
      congr 1 <;> omega
    refine .inr (.inl ⟨t + 1, s₀, ((-1 : ℤ) ^ r) • (forkDown k G 0 * forkUp k G 0 * w), D,
      ?_, hs₀, hj', by omega, ?_, hD⟩)
    · rw [pow_succ']
      exact Submodule.smul_mem _ _
        (Submodule.mul_mem_mul (forkDown_mul_forkUp_mem_forkSpan k hG) hw)
    · have hj'r : j' - 2 = r := by omega
      rw [hr, harr, hj'r, ← mul_assoc, ← mul_assoc,
        d_mul_ladderValley_zero_zero (forkDown_mul_forkUp_add k hG), mul_smul_comm, zsmul_eq_mul]
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
  · -- A step from the branch node into a leaf.
    refine .inr (.inr (.inl ⟨t, s₀, w, D, hw, hs₀, hj', by omega, ?_, hD⟩))
    simp only [Nat.sub_self, ladderValley_zero_zero, one_mul, mul_assoc]
  · omega

omit hn hG in
/-- One more arrow after a word ending at a leaf, after a step into it from the branch node. -/
private theorem forkNormalForm_cons_leaf {i₀ j j' L : ℕ}
    {E z : signlessPreprojectiveAlgebra k (DoubledQuiver G)}
    (hadj : j + 1 = j' ∧ 2 ≤ j ∨ j' + 1 = j ∧ 2 ≤ j' ∨ j = 2 ∧ j' < 2 ∨ j' = 2 ∧ j < 2)
    (h : ∃ t s₀ : ℕ, ∃ w D, w ∈ forkSpan k G ^ t ∧ s₀ ≤ c + 1 ∧ j < 2 ∧
      L = s₀ + 2 * t + 1 ∧ z = signlessArrow k G 2 j * w * D ∧
      ∃ ε : ℤ, D = ε • forkEntry k G i₀ E) :
    ForkNormalForm k G c i₀ j' (L + 1) E (signlessArrow k G j j' * z) := by
  obtain ⟨t, s₀, w, D, hw, hs₀, hcj, hL, rfl, hD⟩ := h
  obtain rfl : j' = 2 := by omega
  -- The step back to the branch node completes a backtrack into the leaf.
  have hturn : forkTurn k G j ∈ forkSpan k G := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  refine .inr (.inl ⟨t + 1, s₀, forkTurn k G j * w, D, ?_, hs₀, le_rfl, by omega, ?_, hD⟩)
  · rw [pow_succ']
    exact Submodule.mul_mem_mul hturn hw
  · rw [Nat.sub_self, ladderValley_zero_zero, one_mul, forkTurn]
    simp only [mul_assoc]

/-- **One more arrow keeps a normal form.** -/
private theorem forkNormalForm_cons {i₀ j j' L : ℕ}
    {E z : signlessPreprojectiveAlgebra k (DoubledQuiver G)} (hi₀ : i₀ < n)
    (hadj : j + 1 = j' ∧ 2 ≤ j ∨ j' + 1 = j ∧ 2 ≤ j' ∨ j = 2 ∧ j' < 2 ∨ j' = 2 ∧ j < 2)
    (h : ForkNormalForm k G c i₀ j L E z) :
    ForkNormalForm k G c i₀ j' (L + 1) E (signlessArrow k G j j' * z) := by
  rcases h with h | h | h | ⟨rfl, hj, rfl, rfl⟩
  · exact forkNormalForm_cons_valley k hn hG hi₀ hadj h
  · exact forkNormalForm_cons_arm k hG hadj h
  · exact forkNormalForm_cons_leaf k hadj h
  · -- The first step from a leaf goes to the branch node.
    obtain rfl : j' = 2 := by omega
    refine .inr (.inl ⟨0, 1, 1, signlessArrow k G j 2 * z, one_mem_forkSpan_pow_zero k, by omega,
      le_rfl, by omega, ?_, ?_⟩)
    · rw [Nat.sub_self, ladderValley_zero_zero, one_mul, one_mul]
    · exact ⟨1, by rw [one_smul, forkEntry, ite_eq_right (by omega)]⟩

/-- **Every path has a normal form**, by induction on the path. -/
private theorem forkNormalForm_ofPath {a b : DoubledQuiver G} (p : Path a b) :
    ForkNormalForm k G c ((vertexEquiv G).symm a) ((vertexEquiv G).symm b) p.length
      (signlessPreprojectiveMk k _ (ofPath ⟨a, a, .nil⟩))
      (signlessPreprojectiveMk k _ (ofPath ⟨a, b, p⟩)) := by
  induction p with
  | nil =>
    -- The empty path is the empty path at a leaf, the empty word at the branch node, or a valley
    -- word of length zero on the long arm.
    rcases lt_trichotomy ((vertexEquiv G).symm a : ℕ) 2 with h | h | h
    · exact .inr (.inr (.inr ⟨rfl, h, rfl, rfl⟩))
    · refine .inr (.inl ⟨0, 0, 1, signlessPreprojectiveMk k _ (ofPath ⟨a, a, .nil⟩),
        one_mem_forkSpan_pow_zero k, by omega, h.ge,
        by rw [Path.length_nil]; omega, ?_, ?_⟩)
      · rw [h, Nat.sub_self, ladderValley_zero_zero, one_mul, one_mul]
      · refine ⟨1, ?_⟩
        rw [one_smul, forkEntry, ite_eq_left h.ge, h, Nat.sub_self,
          ladderValley_zero_zero, one_mul]
    · exact .inl ⟨(vertexEquiv G).symm a - 2, 0, 0, 1, by omega, rfl, rfl, rfl,
        by rw [ladderValley_zero_zero, one_mul, one_smul]⟩
  | @cons b b' q e ih =>
    rw [← ofArrow_mul_ofPath, map_mul, signlessPreprojectiveMk_ofArrow_eq_signlessArrow,
      Path.length_cons]
    exact forkNormalForm_cons k hn hG ((vertexEquiv G).symm a).isLt (hG _ _ e.down) ih

/-- **Every path of length at least `4 n` vanishes** in the signless algebra of a graph on
`Fin (c + 3)` made of a long arm `2, …, c + 2` and two leaves `0`, `1` attached to `2`. -/
private theorem signlessPreprojectiveMk_ofPath_eq_zero_of_fork
    (x : Quiver.TotalPath (DoubledQuiver G)) (hx : 4 * n ≤ x.2.2.length) :
    signlessPreprojectiveMk k _ (ofPath x) = 0 := by
  obtain ⟨a, b, p⟩ := x
  dsimp only at hx
  have ha := ((vertexEquiv G).symm a).isLt
  have hb := ((vertexEquiv G).symm b).isLt
  -- A valley word on the long arm, or the empty path, is too short; otherwise the word in the
  -- backtracks into the leaves is long enough to vanish.
  rcases forkNormalForm_ofPath k hn hG p with ⟨m, s, r, ε, hm, hL, hs, hr, -⟩ |
    ⟨t, s₀, w, D, hw, hs₀, -, hL, h, -⟩ | ⟨t, s₀, w, D, hw, hs₀, -, hL, h, -⟩ |
    ⟨hL, -, -, -⟩
  · omega
  · rw [forkSpan_pow_eq_bot k hn hG (by omega), Submodule.mem_bot] at hw
    rw [h, hw, mul_zero, zero_mul]
  · rw [forkSpan_pow_eq_bot k hn hG (by omega), Submodule.mem_bot] at hw
    rw [h, hw, mul_zero, zero_mul]
  · omega

end ForkGraph

/-! ### The `Dₙ` diagram -/

/-- The two-colouring of `Dₙ`: the parity along the long arm, with the leaf `0` coloured like the
leaf `1`. -/
private def dColoring (n : ℕ) : (diagramGraph (DynkinType.D n).cartanMatrix).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun i => decide (max (i : ℕ) 1 % 2 = 0)) fun {i j} h => by
    by_cases hn : 3 ≤ n
    · have := (diagramGraph_D_adj (n := n) hn i j).1 h
      simp only [ne_eq, decide_eq_decide]
      omega
    · exact absurd h (not_diagramGraph_D_adj (n := n) (by omega) i j)

section CommRing

variable (k : Type*) [CommRing k] {n : ℕ}

/-- **Every path of length at least `4 n` vanishes in the signless algebra of `Dₙ`.** -/
-- Not `@[simp]`: plain `simp` first rewrites the diagram's rank inside the left-hand side's
-- types, after which the lemma no longer matches; use it with `exact`.
theorem signlessPreprojectiveMk_D_ofPath_eq_zero_of_le
    (x : Quiver.TotalPath (DoubledQuiver (diagramGraph (DynkinType.D n).cartanMatrix)))
    (hx : 4 * n ≤ x.2.2.length) :
    signlessPreprojectiveMk k _ (ofPath x) = 0 := by
  by_cases hn : 3 ≤ n
  · exact signlessPreprojectiveMk_ofPath_eq_zero_of_fork k (n := n) (c := n - 3) (by omega)
      (fun i j => (diagramGraph_D_adj hn i j).1) x hx
  · -- Below rank three there are no arrows, and the only empty paths are over no vertices.
    obtain ⟨a, b, p⟩ := x
    cases p with
    | nil =>
      have : _ < n := ((vertexEquiv _).symm a).isLt
      simp only [Path.length_nil] at hx
      omega
    | cons q e => exact absurd e.down (not_diagramGraph_D_adj (n := n) (by omega) _ _)

variable (o : Orientation (diagramGraph (DynkinType.D n).cartanMatrix))

/-- **Every path of length at least `4 n` vanishes in the preprojective algebra of `Dₙ`**, for
every orientation of the `Dₙ` graph. -/
-- Not `@[simp]`: plain `simp` first rewrites the diagram's rank inside the left-hand side's
-- types, after which the lemma no longer matches; use it with `exact`.
theorem preprojectiveMk_D_ofPath_eq_zero_of_le
    (x : Quiver.TotalPath
      (Symmetrify (OrientedQuiver (diagramGraph (DynkinType.D n).cartanMatrix) o)))
    (hx : 4 * n ≤ x.2.2.length) :
    preprojectiveMk k (OrientedQuiver (diagramGraph (DynkinType.D n).cartanMatrix) o)
      (ofPath x) = 0 := by
  -- Every orientation of the bipartite `Dₙ` graph is compared with the signless algebra.
  have hc : ∀ ⦃i j : OrientedQuiver (diagramGraph (DynkinType.D n).cartanMatrix) o⦄, (i ⟶ j) →
      dColoring n ((OrientedQuiver.vertexEquiv _ o).symm i) ≠
        dColoring n ((OrientedQuiver.vertexEquiv _ o).symm j) :=
    fun _ _ a => (dColoring n).valid a.val
  apply preprojectiveMk_ofPath_eq_zero_of_signless o k hc x
  exact signlessPreprojectiveMk_D_ofPath_eq_zero_of_le k _
    (by rwa [Prefunctor.length_mapTotalPath])

/-- **The preprojective relation ideal of every orientation of `Dₙ` is admissible.** It lies in
the square of the arrow ideal, and it contains every path of length at least `4 n`. -/
theorem isAdmissibleIdeal_preprojectiveIdeal_D :
    IsAdmissibleIdeal
      (preprojectiveIdeal k
        (OrientedQuiver (diagramGraph (DynkinType.D n).cartanMatrix) o)).asIdeal :=
  isAdmissibleIdeal_iff.2 ⟨⟨4 * n, fun x hx => by
    rw [TwoSidedIdeal.mem_asIdeal, ← preprojectiveMk_eq_zero_iff]
    exact preprojectiveMk_D_ofPath_eq_zero_of_le k o x hx⟩,
    preprojectiveIdeal_le_arrowIdeal_sq k⟩

end CommRing

/-! ### Finite dimensionality -/

section Field

variable (k : Type*) [Field k] {n : ℕ}

/-- **The preprojective algebra of `Dₙ` is finite-dimensional**, for every orientation of the
`Dₙ` graph and over every field. -/
instance instFiniteDimensionalPreprojectiveAlgebraD
    (o : Orientation (diagramGraph (DynkinType.D n).cartanMatrix)) :
    FiniteDimensional k
      (preprojectiveAlgebra k (OrientedQuiver (diagramGraph (DynkinType.D n).cartanMatrix) o)) :=
  (isAdmissibleIdeal_preprojectiveIdeal_D k o).finiteDimensional_quotient

/-- **The signless algebra of `Dₙ` is finite-dimensional** over every field. -/
instance instFiniteDimensionalSignlessPreprojectiveAlgebraD :
    FiniteDimensional k
      (signlessPreprojectiveAlgebra k
        (DoubledQuiver (diagramGraph (DynkinType.D n).cartanMatrix))) :=
  ((dColoring n).sourceSinkSignlessPreprojectiveAlgebraEquiv k).symm.toLinearEquiv.finiteDimensional

end Field

end TauCeti
