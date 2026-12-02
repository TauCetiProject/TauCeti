/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GridPath.Vertices
public import TauCeti.RepresentationTheory.Quiver.Multisegment.CutWeight
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Grid paths compute weighted inclusion-chain maxima

At the adjacent cut `a`, a path runs from `(a + 1, a)` to `(1, r)`, taking unit steps left
or up. We reuse `TauCeti.GridPath` with the coordinates exchanged: its nodes are `(end, begin)`.
Its valid nodes are distinct nested intervals meeting the cut. Summing their multiplicities
therefore gives at most `chainWeight m a`, with no support hypothesis on `m`.

If every interval of `m` lies in `[1, r]` and `a ≤ r`, every inclusion chain in the cut can be
extended to such a path. A maximum chain gives an attaining path. Empty windows and the two
boundary cuts are included.

The path interpretation follows Atobe, Kondo and Yasuda, *Local newforms for the general linear
groups over a non-archimedean local field*, Proposition 3.7, pp.20–21. The terminal node is
`(1, r)`, as in the path definition and figures there.
-/

public section

namespace TauCeti.Multisegment

/-- All intervals of `m` lie in the inclusive window `[1, r]`. -/
def InWindow (m : Multisegment) (r : ℕ) : Prop :=
  ∀ s ∈ m, 1 ≤ s.fst ∧ s.snd ≤ r

/-- The window predicate is characterized by bounds on every interval occurrence. -/
theorem inWindow_iff {m : Multisegment} {r : ℕ} :
    InWindow m r ↔ ∀ s ∈ m, 1 ≤ s.fst ∧ s.snd ≤ r := (Iff.rfl)

/-- Every interval occurrence in a window satisfies both endpoint bounds. -/
theorem InWindow.bounds {m : Multisegment} {r : ℕ} (hm : InWindow m r)
    {s : IntInterval} (hs : s ∈ m) : 1 ≤ s.fst ∧ s.snd ≤ r :=
  inWindow_iff.mp hm s hs

/-- The multiplicity of `[i, j]`, with zero weight for reversed endpoint pairs. -/
def intervalWeight (m : Multisegment) (i j : ℤ) : ℕ :=
  if h : i ≤ j then m.count ⟨(i, j), h⟩ else 0

@[simp]
theorem intervalWeight_of_le (m : Multisegment) {i j : ℤ} (h : i ≤ j) :
    intervalWeight m i j = m.count ⟨(i, j), h⟩ := by
  simp [intervalWeight, h]

/-- An ordered endpoint pair has zero weight when its interval is absent. -/
theorem intervalWeight_eq_zero_of_notMem {m : Multisegment} {i j : ℤ} (h : i ≤ j)
    (hm : (⟨(i, j), h⟩ : IntInterval) ∉ m) : intervalWeight m i j = 0 := by
  rw [intervalWeight_of_le m h]
  exact Multiset.count_eq_zero_of_notMem hm

@[simp]
theorem intervalWeight_of_lt (m : Multisegment) {i j : ℤ} (h : j < i) :
    intervalWeight m i j = 0 := by
  simp [intervalWeight, not_le.mpr h]

@[simp]
theorem intervalWeight_zero (i j : ℤ) : intervalWeight 0 i j = 0 := by
  unfold intervalWeight
  split <;> simp

@[simp]
theorem inWindow_zero (r : ℕ) : InWindow 0 r := by
  simp [InWindow]

/-- Paths through the adjacent cut, represented with nodes `(end, begin)` in the existing
grid-path type. Thus `down` decreases the left interval endpoint and `right` increases the right
endpoint. -/
abbrev GridPath (r a : ℕ) := TauCeti.GridPath a (a + 1) r 1

namespace GridPath

variable {r a : ℕ}

/-- A cut path exists exactly for cuts `a ≤ r`. -/
theorem nonempty_iff : Nonempty (GridPath r a) ↔ a ≤ r := by
  simp [GridPath, TauCeti.GridPath.nonempty_iff]

/-- A cut path visits exactly `r + 1` distinct nodes. -/
theorem card_vertices (p : GridPath r a) : p.vertices.card = r + 1 := by
  have := TauCeti.GridPath.card_vertices p
  omega

/-- The starting node is the only visited node with reversed interval endpoints. -/
theorem fst_lt_snd_iff_eq_start (p : GridPath r a) {v : ℕ × ℕ} (hv : v ∈ p.vertices) :
    v.1 < v.2 ↔ v = (a, a + 1) := by
  have := p.bounds_of_mem_vertices hv
  constructor
  · intro h
    exact Prod.ext (by omega) (by omega)
  · rintro rfl
    exact Nat.lt_succ_self a

/-- The weight of a path is the sum of the full interval multiplicities at its nodes. -/
def weight (p : GridPath r a) (m : Multisegment) : ℕ :=
  ∑ v ∈ p.vertices, intervalWeight m v.2 v.1

/-- Path weight is the vertex sum of interval multiplicities. -/
theorem weight_def (p : GridPath r a) (m : Multisegment) :
    p.weight m = ∑ v ∈ p.vertices, intervalWeight m v.2 v.1 := (rfl)

@[simp]
theorem weight_zero (p : GridPath r a) : p.weight 0 = 0 := by
  simp [weight]

private def vertexInterval (v : {v : ℕ × ℕ // v.2 ≤ v.1}) : IntInterval :=
  ⟨((v.val.2 : ℤ), (v.val.1 : ℤ)), by dsimp; exact_mod_cast v.property⟩

private theorem vertexInterval_injective : Function.Injective vertexInterval := by
  intro v w h
  have hfst := congrArg (fun s : IntInterval => s.fst) h
  have hsnd := congrArg (fun s : IntInterval => s.snd) h
  simp only [vertexInterval] at hfst hsnd
  apply Subtype.ext
  exact Prod.ext (by omega) (by omega)

/-- The intervals represented by the valid nodes of the path. Invalid nodes are omitted. -/
def intervals (p : GridPath r a) : Finset IntInterval :=
  (p.vertices.subtype fun v => v.2 ≤ v.1).image vertexInterval

/-- Membership in the interval set records the two endpoints of an actual visited node. -/
@[simp]
theorem mem_intervals_iff (p : GridPath r a) (s : IntInterval) :
    s ∈ p.intervals ↔ ∃ v ∈ p.vertices, (v.2 : ℤ) = s.fst ∧ (v.1 : ℤ) = s.snd := by
  constructor
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨v.val, by simpa using hv, rfl, rfl⟩
  · rintro ⟨v, hv, hb, he⟩
    have hle : v.2 ≤ v.1 := by have := s.fst_le_snd; omega
    refine Finset.mem_image.mpr ⟨⟨v, hle⟩, by simpa using hv, ?_⟩
    exact NonemptyInterval.ext (Prod.ext hb he)

/-- Every interval visited by the path lies in the window and meets the adjacent cut. -/
theorem bounds_of_mem_intervals (p : GridPath r a) {s : IntInterval} (hs : s ∈ p.intervals) :
    1 ≤ s.fst ∧ s.snd ≤ r ∧ ((a : ℤ) ∈ s ∨ (a : ℤ) + 1 ∈ s) := by
  obtain ⟨v, hv, hb, he⟩ := (p.mem_intervals_iff s).mp hs
  have := p.bounds_of_mem_vertices hv
  have := s.fst_le_snd
  simp only [NonemptyInterval.mem_def]
  omega

/-- The valid nodes form an inclusion chain. -/
theorem isInclusionChain_intervals (p : GridPath r a) : IsInclusionChain p.intervals := by
  intro s hs t ht _
  obtain ⟨v, hv, hb, he⟩ := (p.mem_intervals_iff s).mp hs
  obtain ⟨w, hw, hb', he'⟩ := (p.mem_intervals_iff t).mp ht
  have := p.comparable_of_mem_vertices hv hw
  simp only [NonemptyInterval.le_def]
  omega

/-- Path weight is the sum of the multiplicities of its distinct valid intervals. -/
theorem weight_eq_sum_count (p : GridPath r a) (m : Multisegment) :
    p.weight m = ∑ s ∈ p.intervals, m.count s := by
  calc p.weight m
      = ∑ v ∈ p.vertices.subtype (fun v => v.2 ≤ v.1),
          intervalWeight m v.val.2 v.val.1 := by
        rw [weight, Finset.sum_subtype_eq_sum_filter
          (fun v : ℕ × ℕ => intervalWeight m v.2 v.1), Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : v.2 ≤ v.1
        · simp [h]
        · have hlt : (v.1 : ℤ) < v.2 := by omega
          simp [h, intervalWeight_of_lt m hlt]
    _ = ∑ v ∈ p.vertices.subtype (fun v => v.2 ≤ v.1), m.count (vertexInterval v) := by
        apply Finset.sum_congr rfl
        intro v _
        exact intervalWeight_of_le m (by exact_mod_cast v.property)
    _ = ∑ s ∈ p.intervals, m.count s := by
        rw [intervals, Finset.sum_image fun _ _ _ _ h => vertexInterval_injective h]

/-- Path weight can be computed using only the multiplicities retained at the cut. -/
theorem weight_eq_sum_count_cutPart (p : GridPath r a) (m : Multisegment) :
    p.weight m = ∑ s ∈ p.intervals, (cutPart m a).count s := by
  rw [p.weight_eq_sum_count]
  exact Finset.sum_congr rfl fun s hs =>
    (count_cutPart_of_mem (p.bounds_of_mem_intervals hs).2.2).symm

/-- The path weight is bounded by the weighted inclusion-chain maximum, even without a
support-window hypothesis. -/
theorem weight_bound (p : GridPath r a) (m : Multisegment) :
    p.weight m ≤ chainWeight m a := by
  rw [p.weight_eq_sum_count_cutPart]
  exact sum_count_le_chainWeight p.isInclusionChain_intervals

end GridPath

private theorem exists_path_through_chain (A : Finset IntInterval)
    (hA : IsInclusionChain A) {u v w z : ℕ} (hu : u ≤ w) (hv : z ≤ v)
    (hb : ∀ s ∈ A, (u : ℤ) ≤ s.snd ∧ s.fst ≤ v ∧ (z : ℤ) ≤ s.fst ∧
      s.snd ≤ w) :
    ∃ p : TauCeti.GridPath u v w z,
      ∀ s ∈ A, (s.snd.toNat, s.fst.toNat) ∈ p.vertices := by
  induction A using Finset.strongInductionOn generalizing u v w z with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨p⟩ := TauCeti.GridPath.nonempty_of_le hu hv
      exact ⟨p, by simp⟩
    · obtain ⟨s, hs, hmax⟩ := hA.exists_isGreatest A.finite_toSet hne
      have hsbound := hb s hs
      have := s.fst_le_snd
      have hsmall : IsInclusionChain (A.erase s) :=
        hA.mono (Finset.coe_subset.mpr (Finset.erase_subset s A))
      obtain ⟨p, hp⟩ := ih (A.erase s) (Finset.erase_ssubset hs) hsmall
        (u := u) (v := v) (w := s.snd.toNat) (z := s.fst.toNat)
        (by omega) (by omega) (by
          intro t ht
          have htA := Finset.mem_of_mem_erase ht
          have := hb t htA
          have := hmax htA
          rw [NonemptyInterval.le_def] at this
          exact ⟨by omega, by omega, by omega, by omega⟩)
      obtain ⟨q⟩ := TauCeti.GridPath.nonempty_of_le
        (a₀ := s.snd.toNat) (b₀ := s.fst.toNat) (a := w) (b := z)
        (by omega) (by omega)
      refine ⟨p.append q, fun t ht => ?_⟩
      rw [TauCeti.GridPath.vertices_append]
      by_cases hts : t = s
      · subst t
        exact Finset.mem_union_left _ p.end_mem_vertices
      · exact Finset.mem_union_left _ (hp t (Finset.mem_erase.mpr ⟨hts, ht⟩))

/-- An inclusion chain meeting the cut inside a finite window extends to a cut path visiting
all of its intervals. -/
theorem exists_gridPath_visiting_chain {A : Finset IntInterval} {r a : ℕ}
    (ha : a ≤ r) (hA : IsInclusionChain A)
    (hb : ∀ s ∈ A, 1 ≤ s.fst ∧ s.snd ≤ r ∧ ((a : ℤ) ∈ s ∨ (a : ℤ) + 1 ∈ s)) :
    ∃ p : GridPath r a, A ⊆ p.intervals := by
  obtain ⟨p, hp⟩ := exists_path_through_chain A hA ha (by omega : 1 ≤ a + 1) (by
    intro s hs
    have hbound := hb s hs
    have := s.fst_le_snd
    simp only [NonemptyInterval.mem_def] at hbound
    exact ⟨by omega, by omega, by omega, by omega⟩)
  refine ⟨p, fun s hs => (GridPath.mem_intervals_iff p s).mpr ?_⟩
  have := hb s hs
  have := s.fst_le_snd
  exact ⟨_, hp s hs, by omega, by omega⟩

/-- In a finite support window, a path attains the weighted inclusion-chain maximum. -/
theorem grid_path_chain_max {m : Multisegment} {r a : ℕ} (hm : InWindow m r) (ha : a ≤ r) :
    ∃ p : GridPath r a, p.weight m = chainWeight m a := by
  obtain ⟨A, hsub, hA, hsum⟩ := exists_isInclusionChain_weight_eq m a
  obtain ⟨p, hp⟩ := exists_gridPath_visiting_chain ha hA (by
    intro s hs
    obtain ⟨hsm, hcut⟩ := mem_cutPart_iff.mp (Multiset.mem_toFinset.mp (hsub hs))
    exact ⟨(hm.bounds hsm).1, (hm.bounds hsm).2, hcut⟩)
  refine ⟨p, le_antisymm (p.weight_bound m) ?_⟩
  calc chainWeight m a
      = ∑ s ∈ A, (cutPart m a).count s := hsum.symm
    _ ≤ ∑ s ∈ p.intervals, (cutPart m a).count s := Finset.sum_le_sum_of_subset hp
    _ = p.weight m := (p.weight_eq_sum_count_cutPart m).symm

end TauCeti.Multisegment
