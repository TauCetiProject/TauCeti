/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GridPath.Nodes
public import TauCeti.RepresentationTheory.Quiver.Multisegment.CutWeight
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Grid paths compute the weighted inclusion-chain maximum

Fix integers `0 ≤ a ≤ r`, a multisegment `m` and the adjacent cut at `a`. Atobe, Kondo and
Yasuda compute the weighted inclusion-chain maximum `chainWeight m a` by monotone paths through the
grid of endpoint pairs `(i, j)`: a path starts at the reversed pair `(a + 1, a)`, ends at `(1, r)`,
and each step lowers `i` or raises `j` by one. Its weight is the sum, over the pairs `(i, j)` it
visits, of the multiplicity of the interval `[i, j]` in `m` (`intervalWeight m i j`, zero when
`j < i`).

Such paths are the monotone grid paths `TauCeti.GridPath 0 (r - a) a 0`, read through the
dictionary sending the node `(x, y)` to the endpoint pair `(a + 1 - x, r - y)`: a step right lowers
the left endpoint and a step down raises the right endpoint. The weight of a path is
`gridPathWeight m r a p`.

The endpoint pairs `(i, j)` with `i ≤ j` visited by a path are distinct nested intervals containing
`a` or `a + 1`, so every path weighs at most `chainWeight m a`
(`gridPathWeight_le_chainWeight`). Conversely, when every occurrence of `m` lies in the window
`[1, r]` (`InWindow m r`), the intervals of a maximum inclusion chain in the cut form a chain of
nodes, which some path visits, so some path attains `chainWeight m a`
(`exists_gridPathWeight_eq_chainWeight`). This is an equality of maxima, not a bijection between
paths and chains: a path may pass through zero-weight pairs in many ways.

## Main definitions

* `TauCeti.Multisegment.InWindow`: every occurrence of `m` lies in `[1, r]`.
* `TauCeti.Multisegment.intervalWeight`: the multiplicity of `[i, j]` in `m`, and zero for `j < i`.
* `TauCeti.Multisegment.gridPathWeight`: the weight of a grid path at the cut `a` in `[1, r]`.
* `TauCeti.Multisegment.gridNode`: the node of the grid corresponding to an interval.
* `TauCeti.Multisegment.gridPathIntervals`: the intervals of the cut whose nodes a path visits.

## Main results

* `TauCeti.Multisegment.isInclusionChain_gridPathIntervals`: the intervals of the cut visited by a
  path form an inclusion chain.
* `TauCeti.Multisegment.exists_mem_gridPathIntervals_of_intervalWeight_ne_zero`: every node of
  nonzero weight on a path is the node of a visited interval of the cut.
* `TauCeti.Multisegment.gridPathWeight_eq_sum_gridPathIntervals`: the weight of a path is the sum
  of the multiplicities of the intervals of the cut it visits.
* `TauCeti.Multisegment.exists_image_gridNode_subset_nodes`: every inclusion chain of intervals in
  the window `[1, r]` meeting the cut is visited by some grid path.
* `TauCeti.Multisegment.gridPathWeight_le_chainWeight`: every grid path weighs at most the weighted
  inclusion-chain maximum.
* `TauCeti.Multisegment.exists_gridPathWeight_eq_chainWeight`: in the window `[1, r]`, some grid
  path attains it.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, proof of
  Proposition 3.7 and Figures 1–2.
-/

public section

namespace TauCeti

namespace Multisegment

/-! ### Windows and interval weights -/

/-- Every occurrence of `m` lies in the integer window `[1, r]`. -/
def InWindow (m : Multisegment) (r : ℕ) : Prop :=
  ∀ s ∈ m, 1 ≤ s.fst ∧ s.snd ≤ r

/-- Unfolds `InWindow`: every occurrence of `m` starts at least at `1` and ends at most at `r`. -/
theorem inWindow_iff {m : Multisegment} {r : ℕ} :
    InWindow m r ↔ ∀ s ∈ m, 1 ≤ s.fst ∧ s.snd ≤ r :=
  Iff.rfl

/-- The empty multisegment lies in every window. -/
@[simp]
theorem inWindow_zero (r : ℕ) : InWindow 0 r := by
  simp [InWindow]

/-- Every occurrence of a multisegment in the window `[1, r]` satisfies both endpoint bounds. -/
theorem InWindow.bounds {m : Multisegment} {r : ℕ} (hm : InWindow m r) {s : IntInterval}
    (hs : s ∈ m) : 1 ≤ s.fst ∧ s.snd ≤ r :=
  hm s hs

/-- The multiplicity in `m` of the interval `[i, j]` when `i ≤ j`, and `0` for a reversed pair of
endpoints. -/
def intervalWeight (m : Multisegment) (i j : ℤ) : ℕ :=
  if h : i ≤ j then m.count ⟨(i, j), h⟩ else 0

/-- A pair of endpoints `i ≤ j` has the multiplicity of `[i, j]` as weight. -/
theorem intervalWeight_of_le (m : Multisegment) {i j : ℤ} (h : i ≤ j) :
    intervalWeight m i j = m.count ⟨(i, j), h⟩ := by
  simp [intervalWeight, h]

/-- A reversed pair of endpoints has weight zero. -/
theorem intervalWeight_of_lt (m : Multisegment) {i j : ℤ} (h : j < i) :
    intervalWeight m i j = 0 := by
  simp [intervalWeight, not_le.2 h]

/-- A pair of endpoints `i ≤ j` has weight zero when the interval `[i, j]` does not occur. -/
theorem intervalWeight_eq_zero_of_notMem {m : Multisegment} {i j : ℤ} (h : i ≤ j)
    (hm : (⟨(i, j), h⟩ : IntInterval) ∉ m) : intervalWeight m i j = 0 := by
  rw [intervalWeight_of_le m h]
  exact Multiset.count_eq_zero_of_notMem hm

/-- The weight of the endpoints of an interval is its multiplicity. -/
@[simp]
theorem intervalWeight_fst_snd (m : Multisegment) (s : IntInterval) :
    intervalWeight m s.fst s.snd = m.count s :=
  intervalWeight_of_le m s.fst_le_snd

/-- In the empty multisegment every pair of endpoints has weight zero. -/
@[simp]
theorem intervalWeight_zero (i j : ℤ) : intervalWeight 0 i j = 0 := by
  by_cases h : i ≤ j
  · simp [intervalWeight_of_le _ h]
  · exact intervalWeight_of_lt _ (not_le.1 h)

/-! ### Grid paths at an adjacent cut -/

/-- The weight of a monotone grid path from `(0, r - a)` to `(a, 0)` for the cut at `a` in the
window `[1, r]`: the sum, over its nodes `(x, y)`, of `intervalWeight m (a + 1 - x) (r - y)`.

When `a ≤ r` the dictionary `(x, y) ↦ (a + 1 - x, r - y)` identifies these paths with the paths of
endpoint pairs from `(a + 1, a)` to `(1, r)` whose steps lower the left endpoint or raise the right
endpoint by one. -/
def gridPathWeight (m : Multisegment) (r a : ℕ) (p : GridPath 0 (r - a) a 0) : ℕ :=
  ∑ n ∈ p.nodes, intervalWeight m ((a : ℤ) + 1 - n.1) ((r : ℤ) - n.2)

/-- Unfolds `gridPathWeight`. -/
theorem gridPathWeight_def (m : Multisegment) (r a : ℕ) (p : GridPath 0 (r - a) a 0) :
    gridPathWeight m r a p =
      ∑ n ∈ p.nodes, intervalWeight m ((a : ℤ) + 1 - n.1) ((r : ℤ) - n.2) :=
  (rfl)

/-- Every grid path has weight zero for the empty multisegment. -/
@[simp]
theorem gridPathWeight_zero (r a : ℕ) (p : GridPath 0 (r - a) a 0) :
    gridPathWeight 0 r a p = 0 := by
  simp [gridPathWeight]

/-- A grid path at the cut `a ≤ r` visits exactly `r + 1` nodes. -/
theorem card_nodes_of_le {r a : ℕ} (har : a ≤ r) (p : GridPath 0 (r - a) a 0) :
    p.nodes.card = r + 1 := by
  have := p.card_nodes
  omega

/-- On a grid path at the cut `a ≤ r`, the start node, read as the pair `(a + 1, a)`, is the only
node whose endpoint pair is reversed. -/
theorem sub_lt_add_one_sub_iff_eq_start {r a : ℕ} (har : a ≤ r) {p : GridPath 0 (r - a) a 0}
    {n : ℕ × ℕ} (hn : n ∈ p.nodes) :
    (r : ℤ) - n.2 < (a : ℤ) + 1 - n.1 ↔ n = (0, r - a) := by
  have := GridPath.bounds_of_mem_nodes hn
  constructor
  · intro h
    exact Prod.ext (by omega) (by omega)
  · rintro rfl
    simp only
    omega

/-- The node of the grid at the cut `a` in the window `[1, r]` corresponding to an interval: the
inverse of the dictionary `(x, y) ↦ (a + 1 - x, r - y)` on intervals starting at most at `a + 1`
and ending at most at `r`. -/
def gridNode (r a : ℕ) (s : IntInterval) : ℕ × ℕ :=
  (((a : ℤ) + 1 - s.fst).toNat, ((r : ℤ) - s.snd).toNat)

/-- The first coordinate of the node of an interval. -/
@[simp]
theorem gridNode_fst (r a : ℕ) (s : IntInterval) :
    (gridNode r a s).1 = ((a : ℤ) + 1 - s.fst).toNat :=
  (rfl)

/-- The second coordinate of the node of an interval. -/
@[simp]
theorem gridNode_snd (r a : ℕ) (s : IntInterval) :
    (gridNode r a s).2 = ((r : ℤ) - s.snd).toNat :=
  (rfl)

/-- Reading back the endpoints of the node of an interval recovers its multiplicity. -/
theorem intervalWeight_gridNode (m : Multisegment) {r a : ℕ} {s : IntInterval}
    (h₁ : s.fst ≤ (a : ℤ) + 1) (h₂ : s.snd ≤ r) :
    intervalWeight m ((a : ℤ) + 1 - (gridNode r a s).1) ((r : ℤ) - (gridNode r a s).2) =
      m.count s := by
  have e₁ : (a : ℤ) + 1 - (gridNode r a s).1 = s.fst := by rw [gridNode_fst]; omega
  have e₂ : (r : ℤ) - (gridNode r a s).2 = s.snd := by rw [gridNode_snd]; omega
  rw [e₁, e₂, intervalWeight_fst_snd]

/-- Intervals starting at most at `a + 1` and ending at most at `r` are determined by their
nodes. -/
theorem eq_of_gridNode_eq {r a : ℕ} {s t : IntInterval} (hs₁ : s.fst ≤ (a : ℤ) + 1)
    (hs₂ : s.snd ≤ r) (ht₁ : t.fst ≤ (a : ℤ) + 1) (ht₂ : t.snd ≤ r)
    (h : gridNode r a s = gridNode r a t) : s = t := by
  simp only [Prod.ext_iff, gridNode_fst, gridNode_snd] at h
  exact NonemptyInterval.ext (Prod.ext (by omega) (by omega))

/-- Inclusion of intervals gives the path order on their nodes: the first coordinate increases
and the second decreases. -/
theorem gridNode_fst_le_and_snd_ge {r a : ℕ} {s t : IntInterval} (h : s ≤ t) :
    (gridNode r a s).1 ≤ (gridNode r a t).1 ∧ (gridNode r a t).2 ≤ (gridNode r a s).2 := by
  rw [NonemptyInterval.le_def] at h
  simp only [gridNode_fst, gridNode_snd]
  omega

/-- The intervals of the cut at `a`, ending at most at `r`, whose nodes a grid path visits. -/
def gridPathIntervals (m : Multisegment) (r a : ℕ) (p : GridPath 0 (r - a) a 0) :
    Finset IntInterval :=
  (cutPart m a).toFinset.filter fun s ↦ s.snd ≤ r ∧ gridNode r a s ∈ p.nodes

/-- An interval is visited by a path if and only if it lies in the cut at `a`, ends at most at
`r`, and its node lies on the path. -/
@[simp]
theorem mem_gridPathIntervals_iff {m : Multisegment} {r a : ℕ} {p : GridPath 0 (r - a) a 0}
    {s : IntInterval} :
    s ∈ gridPathIntervals m r a p ↔ s ∈ cutPart m a ∧ s.snd ≤ r ∧ gridNode r a s ∈ p.nodes := by
  rw [gridPathIntervals, Finset.mem_filter, Multiset.mem_toFinset]

/-- An interval of the cut visited by a path starts at most at `a + 1`, ends between `a` and `r`,
and its node lies on the path. -/
theorem bounds_of_mem_gridPathIntervals {m : Multisegment} {r a : ℕ}
    {p : GridPath 0 (r - a) a 0} {s : IntInterval} (hs : s ∈ gridPathIntervals m r a p) :
    s.fst ≤ (a : ℤ) + 1 ∧ (a : ℤ) ≤ s.snd ∧ s.snd ≤ r ∧ gridNode r a s ∈ p.nodes := by
  obtain ⟨hs, hr, hn⟩ := mem_gridPathIntervals_iff.1 hs
  have hcut := (mem_cutPart_iff.1 hs).2
  simp only [NonemptyInterval.mem_def] at hcut
  exact ⟨by omega, by omega, hr, hn⟩

/-- The nodes of a path are comparable, so the intervals it visits form an inclusion chain. -/
theorem isInclusionChain_gridPathIntervals (m : Multisegment) {r a : ℕ}
    (p : GridPath 0 (r - a) a 0) : IsInclusionChain (gridPathIntervals m r a p) := by
  intro s hs t ht hne
  have h₁ := bounds_of_mem_gridPathIntervals hs
  have h₂ := bounds_of_mem_gridPathIntervals ht
  have hne' : gridNode r a s ≠ gridNode r a t := fun h ↦
    hne (eq_of_gridNode_eq h₁.1 h₁.2.2.1 h₂.1 h₂.2.2.1 h)
  rcases p.isChain_nodes h₁.2.2.2 h₂.2.2.2 hne' with h | h <;>
    [left; right] <;>
    · beta_reduce
      rw [NonemptyInterval.le_def]
      simp only [gridNode_fst, gridNode_snd] at h
      omega

/-- A node of a path at the cut `a ≤ r` with nonzero weight is the node of an interval meeting
the cut. -/
private theorem le_and_mem_or_add_one_mem {m : Multisegment} {r a : ℕ} (har : a ≤ r)
    {p : GridPath 0 (r - a) a 0} {n : ℕ × ℕ} (hn : n ∈ p.nodes)
    (hw : intervalWeight m ((a : ℤ) + 1 - n.1) ((r : ℤ) - n.2) ≠ 0) :
    ∃ h : (a : ℤ) + 1 - n.1 ≤ (r : ℤ) - n.2,
      (a : ℤ) ∈ (⟨((a : ℤ) + 1 - n.1, (r : ℤ) - n.2), h⟩ : IntInterval) ∨
        (a : ℤ) + 1 ∈ (⟨((a : ℤ) + 1 - n.1, (r : ℤ) - n.2), h⟩ : IntInterval) := by
  have hb := GridPath.bounds_of_mem_nodes hn
  have hle : (a : ℤ) + 1 - n.1 ≤ (r : ℤ) - n.2 := by
    by_contra h
    exact hw (intervalWeight_of_lt m (not_le.1 h))
  exact ⟨hle, (IntInterval.mem_or_add_one_mem_iff _ _).2 ⟨by simp, by simp; omega⟩⟩

/-- A node of a path at the cut `a ≤ r` with nonzero weight is the node of an interval of the cut
visited by the path. -/
theorem exists_mem_gridPathIntervals_of_intervalWeight_ne_zero {m : Multisegment} {r a : ℕ}
    (har : a ≤ r) {p : GridPath 0 (r - a) a 0} {n : ℕ × ℕ} (hn : n ∈ p.nodes)
    (hw : intervalWeight m ((a : ℤ) + 1 - n.1) ((r : ℤ) - n.2) ≠ 0) :
    ∃ s ∈ gridPathIntervals m r a p, gridNode r a s = n := by
  obtain ⟨hle, hcut⟩ := le_and_mem_or_add_one_mem har hn hw
  rw [intervalWeight_of_le m hle] at hw
  have hnode : gridNode r a ⟨((a : ℤ) + 1 - n.1, (r : ℤ) - n.2), hle⟩ = n := by
    ext <;> simp only [gridNode_fst, gridNode_snd] <;> omega
  exact ⟨_, mem_gridPathIntervals_iff.2 ⟨mem_cutPart_iff.2
    ⟨Multiset.count_ne_zero.1 hw, hcut⟩, by simp, by rwa [hnode]⟩, hnode⟩

/-- The weight of a path at the cut `a ≤ r` is the weight of the intervals of the cut it visits:
the visited endpoint pairs of nonzero weight are exactly these intervals of nonzero
multiplicity. -/
theorem gridPathWeight_eq_sum_gridPathIntervals (m : Multisegment) {r a : ℕ} (har : a ≤ r)
    (p : GridPath 0 (r - a) a 0) :
    gridPathWeight m r a p = ∑ s ∈ gridPathIntervals m r a p, (cutPart m a).count s := by
  refine Finset.sum_bij_ne_zero
    (fun n hn hw ↦ ⟨((a : ℤ) + 1 - n.1, (r : ℤ) - n.2), (le_and_mem_or_add_one_mem har hn hw).1⟩)
    ?_ ?_ ?_ ?_
  · intro n hn hw
    obtain ⟨s, hs, rfl⟩ := exists_mem_gridPathIntervals_of_intervalWeight_ne_zero har hn hw
    have h := bounds_of_mem_gridPathIntervals hs
    convert hs using 1
    ext <;> simp only [gridNode_fst, gridNode_snd] <;> omega
  · intro n₁ _ _ n₂ _ _ h
    simp only [NonemptyInterval.mk.injEq, Prod.mk.injEq] at h
    ext <;> omega
  · intro s hs hw
    have h := bounds_of_mem_gridPathIntervals hs
    refine ⟨gridNode r a s, h.2.2.2, ?_, ?_⟩
    · rwa [count_cutPart_of_mem ((IntInterval.mem_or_add_one_mem_iff _ _).2 ⟨h.1, h.2.1⟩),
        ← intervalWeight_gridNode m h.1 h.2.2.1] at hw
    · ext <;> simp only [gridNode_fst, gridNode_snd] <;> omega
  · intro n hn hw
    obtain ⟨hle, hcut⟩ := le_and_mem_or_add_one_mem har hn hw
    rw [intervalWeight_of_le m hle, count_cutPart_of_mem hcut]

/-- Every grid path at the cut `a ≤ r` weighs at most the weighted inclusion-chain maximum
`chainWeight m a`. The hypothesis `a ≤ r` is needed: the paths of endpoint pairs from `(a + 1, a)`
to `(1, r)` exist only when `a ≤ r`. -/
theorem gridPathWeight_le_chainWeight (m : Multisegment) {r a : ℕ} (har : a ≤ r)
    (p : GridPath 0 (r - a) a 0) : gridPathWeight m r a p ≤ chainWeight m a := by
  rw [gridPathWeight_eq_sum_gridPathIntervals m har p]
  exact sum_count_le_chainWeight (isInclusionChain_gridPathIntervals m p)

/-- An inclusion chain of intervals in the window `[1, r]` meeting the cut at `a` is visited by
some grid path at that cut: the nodes of its intervals all lie on the path. -/
theorem exists_image_gridNode_subset_nodes {r a : ℕ} {A : Finset IntInterval}
    (hchain : IsInclusionChain A)
    (hA : ∀ s ∈ A, 1 ≤ s.fst ∧ s.snd ≤ r ∧ ((a : ℤ) ∈ s ∨ (a : ℤ) + 1 ∈ s)) :
    ∃ p : GridPath 0 (r - a) a 0, A.image (gridNode r a) ⊆ p.nodes := by
  classical
  refine GridPath.exists_subset_nodes ?_ ?_ (Nat.zero_le a) (Nat.zero_le _)
  · rw [Finset.coe_image]
    exact hchain.image_of_map_rel _ _ _ fun s t h ↦ gridNode_fst_le_and_snd_ge h
  · simp only [Finset.mem_image]
    rintro _ ⟨s, hs, rfl⟩
    have h := hA s hs
    simp only [NonemptyInterval.mem_def] at h
    simp only [gridNode_fst, gridNode_snd]
    omega

/-- In the window `[1, r]`, some grid path at the cut `a ≤ r` attains the weighted inclusion-chain
maximum `chainWeight m a`. -/
theorem exists_gridPathWeight_eq_chainWeight {m : Multisegment} {r a : ℕ} (har : a ≤ r)
    (hm : InWindow m r) :
    ∃ p : GridPath 0 (r - a) a 0, gridPathWeight m r a p = chainWeight m a := by
  classical
  obtain ⟨A, hAcut, hchain, hweight⟩ := exists_isInclusionChain_weight_eq m a
  -- Every interval of the cut in the window has a node in the rectangle of the paths.
  have hA : ∀ s ∈ A, 1 ≤ s.fst ∧ s.fst ≤ (a : ℤ) + 1 ∧ (a : ℤ) ≤ s.snd ∧ s.snd ≤ r := by
    intro s hs
    obtain ⟨hsm, hcut⟩ := mem_cutPart_iff.1 (Multiset.mem_toFinset.1 (hAcut hs))
    have hw := hm s hsm
    simp only [NonemptyInterval.mem_def] at hcut
    exact ⟨hw.1, by omega, by omega, hw.2⟩
  have hnode_inj : Set.InjOn (gridNode r a) A := fun s hs t ht ↦
    eq_of_gridNode_eq (hA s hs).2.1 (hA s hs).2.2.2 (hA t ht).2.1 (hA t ht).2.2.2
  obtain ⟨p, hp⟩ := exists_image_gridNode_subset_nodes hchain fun s hs ↦ by
    obtain ⟨hsm, hcut⟩ := mem_cutPart_iff.1 (Multiset.mem_toFinset.1 (hAcut hs))
    exact ⟨(hm.bounds hsm).1, (hm.bounds hsm).2, hcut⟩
  refine ⟨p, le_antisymm (gridPathWeight_le_chainWeight m har p) ?_⟩
  rw [← hweight, gridPathWeight_def]
  calc ∑ s ∈ A, (cutPart m a).count s
      = ∑ n ∈ A.image (gridNode r a), intervalWeight m ((a : ℤ) + 1 - n.1) ((r : ℤ) - n.2) := by
        rw [Finset.sum_image hnode_inj]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have h := hA s hs
        rw [count_cutPart_of_mem ((IntInterval.mem_or_add_one_mem_iff _ _).2 ⟨h.2.1, h.2.2.1⟩),
          intervalWeight_gridNode m h.2.1 h.2.2.2]
    _ ≤ ∑ n ∈ p.nodes, intervalWeight m ((a : ℤ) + 1 - n.1) ((r : ℤ) - n.2) :=
        Finset.sum_le_sum_of_subset hp

end Multisegment

end TauCeti
