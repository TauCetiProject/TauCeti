/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.MetricSeparated
public import TauCeti.Logic.ChainConnected

/-!
# Asymptotic dimension

A subset `s` of a pseudometric space has *dimension zero at scale `r`* if it is covered by a
uniformly bounded family of subsets that are pairwise more than `r` apart. A pseudometric space
has *asymptotic dimension at most `n`* if at every scale `r` it is the union of `n + 1` sets of
dimension zero at scale `r`: it can be painted with `n + 1` colours so that the patches of one
colour are uniformly bounded and more than `r` apart. Asymptotic dimension, introduced by
Gromov, is the large-scale analogue of covering dimension. It is invariant under coarse
equivalence, and so defined for finitely generated groups through their word metrics.

## Main definitions

* `Metric.HasDimZeroAtScale s r`: the set `s` is covered by a uniformly bounded family of
  pairwise `r`-disjoint sets.
* `Metric.AsdimLE X n`: at every scale, `X` is the union of `n + 1` sets of dimension zero at
  that scale.
* `Metric.asdim X : ℕ∞`: the least `n` with `Metric.AsdimLE X n`, and `⊤` if there is none.

## Main statements

* `Metric.hasDimZeroAtScale_iff_reflTransGen`: a set has dimension zero at scale `r` if and only
  if the points of it joined by a chain of steps of length at most `r` inside the set are at
  uniformly bounded distance.
* `Metric.forall_hasDimZeroAtScale_iff`: finitely many sets of dimension zero at scale `r` are
  covered by `r`-disjoint families with a common bound on the diameters.
* `Metric.HasDimZeroAtScale.biUnion_closedBall`: the closed `δ`-neighbourhood of a set of
  dimension zero at scale `r + 2 * δ` has dimension zero at scale `r`.
* `Metric.asdim_le_iff`: `asdim X ≤ n` if and only if `AsdimLE X n`.
* `Metric.asdim_eq_zero_of_boundedSpace`: a bounded space has asymptotic dimension `0`.
* `Metric.asdim_eq_zero_iff_boundedSpace`: a space whose points are all joined by chains of steps
  of length at most some fixed `r` has asymptotic dimension `0` if and only if it is bounded.
* `Metric.hasDimZeroAtScale_univ_int_iff`: the integers have dimension zero at scale `r` exactly
  when `r < 1`.
* `Metric.asdim_int`: the integers have asymptotic dimension `1`.

## Conventions

Scales and bounds are in `ℝ≥0`. Two sets are `r`-disjoint when any two of their points are at
distance strictly greater than `r`. The empty space has asymptotic dimension `0`, not `-1`.

## References

* M. Gromov, *Asymptotic invariants of infinite groups*, Geometric Group Theory, Vol. 2,
  London Math. Soc. Lecture Note Ser. 182 (1993).
* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017).
* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296.
-/

public section

open Set Relation Bornology
open scoped NNReal ENNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {s t : Set X} {r r' : ℝ≥0} {m n : ℕ}

/-! ### Dimension zero at a scale -/

/-- A set `s` has *dimension zero at scale `r`* if it is covered by a family of subsets of
uniformly bounded diameter whose distinct members are `r`-disjoint: any two points of distinct
members are at distance more than `r`. -/
def HasDimZeroAtScale (s : Set X) (r : ℝ≥0) : Prop :=
  ∃ (D : ℝ≥0) (𝒰 : Set (Set X)), s ⊆ ⋃₀ 𝒰 ∧
    (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
    𝒰.Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y

/-- Unfolds `Metric.HasDimZeroAtScale`. -/
theorem hasDimZeroAtScale_iff :
    HasDimZeroAtScale s r ↔ ∃ (D : ℝ≥0) (𝒰 : Set (Set X)), s ⊆ ⋃₀ 𝒰 ∧
      (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      𝒰.Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y :=
  Iff.rfl

/-- Dimension zero at a scale passes to subsets. -/
theorem HasDimZeroAtScale.subset (hst : s ⊆ t) (ht : HasDimZeroAtScale t r) :
    HasDimZeroAtScale s r := by
  obtain ⟨D, 𝒰, hcov, hD, hdisj⟩ := ht
  exact ⟨D, 𝒰, hst.trans hcov, hD, hdisj⟩

/-- Dimension zero at a scale passes to smaller scales. -/
theorem HasDimZeroAtScale.anti (hr : r' ≤ r) (hs : HasDimZeroAtScale s r) :
    HasDimZeroAtScale s r' := by
  obtain ⟨D, 𝒰, hcov, hD, hdisj⟩ := hs
  exact ⟨D, 𝒰, hcov, hD, hdisj.mono' fun U V h x hx y hy ↦
    (NNReal.coe_le_coe.2 hr).trans_lt (h x hx y hy)⟩

/-- Dimension zero at a fixed scale is antitone in the set. -/
theorem antitone_hasDimZeroAtScale_set (r : ℝ≥0) :
    Antitone fun s : Set X ↦ HasDimZeroAtScale s r :=
  fun _ _ hst ht ↦ ht.subset hst

/-- Dimension zero of a fixed set is antitone in the scale. -/
theorem antitone_hasDimZeroAtScale (s : Set X) : Antitone (HasDimZeroAtScale s) :=
  fun _ _ hr hs ↦ hs.anti hr

/-- A bounded set has dimension zero at every scale: it is covered by itself. -/
theorem _root_.Bornology.IsBounded.hasDimZeroAtScale (hs : IsBounded s) (r : ℝ≥0) :
    HasDimZeroAtScale s r := by
  obtain ⟨C, hC⟩ := isBounded_iff.1 hs
  refine ⟨C.toNNReal, {s}, by simp, ?_, pairwise_singleton _ _⟩
  rintro U rfl x hx y hy
  exact (hC hx hy).trans (Real.le_coe_toNNReal C)

/-- The empty set has dimension zero at every scale. -/
@[simp]
theorem hasDimZeroAtScale_empty (r : ℝ≥0) : HasDimZeroAtScale (∅ : Set X) r :=
  isBounded_empty.hasDimZeroAtScale r

/-- Finitely many sets, possibly in different spaces, have dimension zero at scale `r` if and only
if they are covered by families of pairwise `r`-disjoint sets with one common bound on the
distances within a member. -/
theorem forall_hasDimZeroAtScale_iff {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {s : ∀ i, Set (X i)} :
    (∀ i, HasDimZeroAtScale (s i) r) ↔ ∃ (D : ℝ≥0) (𝒰 : ∀ i, Set (Set (X i))),
      (∀ i, s i ⊆ ⋃₀ 𝒰 i) ∧
      (∀ i, ∀ U ∈ 𝒰 i, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      ∀ i, (𝒰 i).Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) < dist x y := by
  refine ⟨fun h ↦ ?_, fun ⟨D, 𝒰, hcov, hD, hdisj⟩ i ↦ ⟨D, 𝒰 i, hcov i, hD i, hdisj i⟩⟩
  choose D 𝒰 hcov hD hdisj using h
  obtain ⟨C, hC⟩ := (finite_range D).bddAbove
  exact ⟨C, 𝒰, hcov, fun i U hU x hx y hy ↦
    (hD i U hU x hx y hy).trans (NNReal.coe_le_coe.2 (hC (mem_range_self i))), hdisj⟩

/-- If `s` has dimension zero at scale `r + 2 * δ`, then its closed `δ`-neighbourhood
`⋃ x ∈ s, closedBall x δ` has dimension zero at scale `r`. -/
theorem HasDimZeroAtScale.biUnion_closedBall {δ : ℝ≥0} (hs : HasDimZeroAtScale s (r + 2 * δ)) :
    HasDimZeroAtScale (⋃ x ∈ s, closedBall x δ) r := by
  obtain ⟨D, 𝒰, hcov, hD, hdisj⟩ := hs
  refine ⟨D + 2 * δ, (fun U ↦ ⋃ x ∈ U, closedBall x δ) '' 𝒰, ?_, ?_, ?_⟩
  · refine iUnion₂_subset fun x hx ↦ ?_
    obtain ⟨U, hU, hxU⟩ := hcov hx
    exact subset_sUnion_of_subset _ _ (subset_biUnion_of_mem (u := fun x ↦ closedBall x δ) hxU)
      (mem_image_of_mem _ hU)
  · rintro _ ⟨U, hU, rfl⟩ x hx y hy
    simp only [mem_iUnion₂, mem_closedBall, exists_prop] at hx hy
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    push_cast
    linarith [hD U hU a ha b hb, dist_triangle4_right x y a b]
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne x hx y hy
    simp only [mem_iUnion₂, mem_closedBall, exists_prop] at hx hy
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    have hab := hdisj hU hV (fun h ↦ hne (by rw [h])) a ha b hb
    push_cast at hab
    linarith [dist_triangle4_left x y a b]

/-- An `r`-separated set has dimension zero at scale `r`: it is covered by its singletons. -/
theorem IsSeparated.hasDimZeroAtScale (hs : IsSeparated r s) : HasDimZeroAtScale s r := by
  refine ⟨0, (fun x ↦ {x}) '' s, fun x hx ↦ mem_sUnion.2 ⟨{x}, mem_image_of_mem _ hx, rfl⟩,
    ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩ y rfl z rfl
    simp
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne a rfl b rfl
    have : (r : ℝ≥0∞) < edist a b := hs hx hy fun h ↦ hne (by rw [h])
    rwa [edist_dist, ENNReal.coe_lt_ofReal] at this

/-- **Chains.** A set `s` has dimension zero at scale `r` if and only if there is a bound `D`
on the distance between any two points of `s` that are joined by a finite sequence of points of
`s` with consecutive distances at most `r`. -/
theorem hasDimZeroAtScale_iff_reflTransGen :
    HasDimZeroAtScale s r ↔ ∃ D : ℝ≥0, ∀ x ∈ s, ∀ y ∈ s,
      ReflTransGen (fun a b ↦ a ∈ s ∧ b ∈ s ∧ dist a b ≤ r) x y → dist x y ≤ D := by
  constructor
  · -- A chain at scale `r` cannot leave a member of an `r`-disjoint cover.
    rintro ⟨D, 𝒰, hcov, hD, hdisj⟩
    refine ⟨D, fun x hx y hy hxy ↦ ?_⟩
    clear hy
    obtain ⟨U, hU, hxU⟩ := hcov hx
    refine hD U hU x hxU y ?_
    induction hxy with
    | refl => exact hxU
    | tail _ hbc ih =>
      obtain ⟨-, hc, hbc⟩ := hbc
      obtain ⟨V, hV, hcV⟩ := hcov hc
      obtain rfl : V = U := by
        by_contra hne
        exact hbc.not_gt (hdisj hU hV (Ne.symm hne) _ ih _ hcV)
      exact hcV
  · -- The classes of points joined by chains form a bounded `r`-disjoint cover.
    rintro ⟨D, hD⟩
    set R : X → X → Prop := fun a b ↦ a ∈ s ∧ b ∈ s ∧ dist a b ≤ r
    have : Std.Symm R := ⟨fun a b ⟨ha, hb, h⟩ ↦ ⟨hb, ha, by rwa [dist_comm]⟩⟩
    have hsymm {a b : X} (h : ReflTransGen R a b) : ReflTransGen R b a := Std.Symm.symm _ _ h
    refine ⟨D, (fun x ↦ {y | ReflTransGen R x y}) '' s,
      fun x hx ↦ mem_sUnion.2 ⟨_, mem_image_of_mem _ hx, ReflTransGen.refl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ y hy z hz
      exact hD y (hy.mem_of_mem hx) z (hz.mem_of_mem hx)
        ((hsymm hy).trans hz)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne y hy z hz
      by_contra! hyz
      have hx'x : ReflTransGen R x' x := hz.trans <| hsymm <|
        hy.tail ⟨hy.mem_of_mem hx, hz.mem_of_mem hx', hyz⟩
      refine hne (Set.ext fun w ↦ ⟨fun hw ↦ hx'x.trans hw, fun hw ↦ ?_⟩)
      exact (hsymm hx'x).trans hw

/-- Every set has dimension zero at scale `0`: points joined by a chain of steps of length `0`
are at distance `0`. -/
@[simp]
theorem hasDimZeroAtScale_zero (s : Set X) : HasDimZeroAtScale s 0 := by
  refine hasDimZeroAtScale_iff_reflTransGen.2 ⟨0, fun x _ y hy hxy ↦ ?_⟩
  clear hy
  induction hxy with
  | refl => simp
  | tail _ hbc ih =>
    exact (dist_triangle _ _ _).trans (by simpa using add_nonpos ih hbc.2.2)

/-! ### Asymptotic dimension -/

/-- A pseudometric space has *asymptotic dimension at most `n`* if for every scale `r` it is the
union of `n + 1` sets, each of dimension zero at scale `r`. -/
def AsdimLE (X : Type*) [PseudoMetricSpace X] (n : ℕ) : Prop :=
  ∀ r : ℝ≥0, ∃ s : Fin (n + 1) → Set X, ⋃ i, s i = univ ∧ ∀ i, HasDimZeroAtScale (s i) r

/-- Unfolds `Metric.AsdimLE`. -/
theorem asdimLE_iff : AsdimLE X n ↔
    ∀ r : ℝ≥0, ∃ s : Fin (n + 1) → Set X, ⋃ i, s i = univ ∧ ∀ i, HasDimZeroAtScale (s i) r :=
  Iff.rfl

/-- Asymptotic dimension at most `m` implies asymptotic dimension at most `n ≥ m`: pad the
colouring with empty sets. -/
theorem AsdimLE.mono (hmn : m ≤ n) (h : AsdimLE X m) : AsdimLE X n := by
  intro r
  obtain ⟨s, hs, hr⟩ := h r
  refine ⟨fun i ↦ if hi : (i : ℕ) < m + 1 then s ⟨i, hi⟩ else ∅,
    eq_univ_of_forall fun x ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hs ▸ mem_univ x)
    exact mem_iUnion.2 ⟨Fin.castLE (by omega) j, by simpa [j.isLt] using hj⟩
  · dsimp only
    split_ifs
    · exact hr _
    · exact hasDimZeroAtScale_empty r

/-- `Metric.AsdimLE X n` is monotone in `n`. -/
theorem monotone_asdimLE : Monotone (AsdimLE X) :=
  fun _ _ hmn h ↦ h.mono hmn

/-- Asymptotic dimension at most `0` means dimension zero of the whole space at every scale. -/
theorem asdimLE_zero_iff : AsdimLE X 0 ↔ ∀ r : ℝ≥0, HasDimZeroAtScale (univ : Set X) r := by
  refine forall_congr' fun r ↦ ⟨?_, fun h ↦ ⟨fun _ ↦ univ, iUnion_const _, fun _ ↦ h⟩⟩
  rintro ⟨s, hs, h⟩
  have : (⋃ i, s i) = s 0 := by
    ext
    simp [Fin.exists_fin_one]
  exact hs ▸ this ▸ h 0

/-- The *asymptotic dimension* of a pseudometric space: the least `n` such that
`Metric.AsdimLE X n`, and `⊤` if there is no such `n`. -/
noncomputable def asdim (X : Type*) [PseudoMetricSpace X] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : AsdimLE X n), (n : ℕ∞)

/-- Unfolds `Metric.asdim` as an infimum. -/
theorem asdim_def : asdim X = ⨅ (n : ℕ) (_ : AsdimLE X n), (n : ℕ∞) :=
  (rfl)

/-- The asymptotic dimension is at most `n` if and only if `Metric.AsdimLE X n`. -/
@[simp]
theorem asdim_le_iff : asdim X ≤ n ↔ AsdimLE X n := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf₂_le n h⟩
  by_contra hn
  have : ((n + 1 : ℕ) : ℕ∞) ≤ asdim X := le_iInf₂ fun m hm ↦ Nat.cast_le.2 <| by
    by_contra! hmn
    exact hn (hm.mono (by omega))
  exact absurd (Nat.cast_le.1 (this.trans h)) (by omega)

alias ⟨_, AsdimLE.asdim_le⟩ := asdim_le_iff

/-- The asymptotic dimension exceeds `n` exactly when it is not at most `n`. -/
theorem lt_asdim_iff : (n : ℕ∞) < asdim X ↔ ¬AsdimLE X n := by
  rw [← asdim_le_iff, not_le]

/-- The asymptotic dimension is `0` exactly when `Metric.AsdimLE X 0`. -/
@[simp]
theorem asdim_eq_zero_iff : asdim X = 0 ↔ AsdimLE X 0 := by
  rw [← asdim_le_iff, Nat.cast_zero, nonpos_iff_eq_zero]

/-- The asymptotic dimension is `n` exactly when it is at most `n` and at most no `m < n`. -/
theorem asdim_eq_coe_iff : asdim X = n ↔ AsdimLE X n ∧ ∀ m < n, ¬AsdimLE X m := by
  rw [le_antisymm_iff, asdim_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m hm hXm ↦ ?_, fun h ↦ ?_⟩
  · exact absurd (h.trans hXm.asdim_le) (by exact_mod_cast hm.not_ge)
  · cases n with
    | zero => simp
    | succ k =>
      rw [Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top k)]
      exact lt_asdim_iff.2 (h k k.lt_succ_self)

/-- The asymptotic dimension is finite exactly when `Metric.AsdimLE X n` for some `n`. -/
theorem asdim_lt_top_iff : asdim X < ⊤ ↔ ∃ n, AsdimLE X n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn.asdim_le.trans_lt (ENat.natCast_lt_top n)⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
  exact ⟨n, asdim_le_iff.1 hn.ge⟩

/-- The asymptotic dimension is infinite exactly when `Metric.AsdimLE X n` fails for every `n`. -/
theorem asdim_eq_top_iff : asdim X = ⊤ ↔ ∀ n, ¬AsdimLE X n := by
  rw [← not_lt_top_iff, asdim_lt_top_iff, not_exists]

/-! ### Examples -/

/-- A bounded space has asymptotic dimension `0`. -/
@[simp]
theorem asdim_eq_zero_of_boundedSpace [BoundedSpace X] : asdim X = 0 :=
  asdim_eq_zero_iff.2 <| asdimLE_zero_iff.2 (isBounded_univ.2 ‹_›).hasDimZeroAtScale

/-- If any two points of a space are joined by a finite sequence of points with consecutive
distances at most `r`, for one fixed `r`, then the space has asymptotic dimension `0` if and only if
it is bounded. -/
theorem asdim_eq_zero_iff_boundedSpace
    (h : ∀ x y : X, ReflTransGen (fun a b ↦ dist a b ≤ r) x y) :
    asdim X = 0 ↔ BoundedSpace X := by
  refine ⟨fun h₀ ↦ ?_, fun _ ↦ asdim_eq_zero_of_boundedSpace⟩
  obtain ⟨D, hD⟩ :=
    hasDimZeroAtScale_iff_reflTransGen.1 (asdimLE_zero_iff.1 (asdim_eq_zero_iff.1 h₀) r)
  exact boundedSpace_iff.2 ⟨D, fun x y ↦ hD x (mem_univ x) y (mem_univ y) <|
    ReflTransGen.mono (fun a b hab ↦ ⟨mem_univ a, mem_univ b, hab⟩) x y (h x y)⟩

/-- The integers have dimension zero at scale `r` exactly when `r < 1`: below `1` the singletons
are `r`-disjoint, and from `1` on every integer is joined to `0` by a chain of unit steps. -/
@[simp]
theorem hasDimZeroAtScale_univ_int_iff : HasDimZeroAtScale (univ : Set ℤ) r ↔ r < 1 := by
  constructor
  · intro h
    by_contra! hr
    obtain ⟨D, hD⟩ := hasDimZeroAtScale_iff_reflTransGen.1 h
    -- Every natural number is joined to `0` by a chain of unit steps.
    have hchain : ∀ k : ℕ, ReflTransGen (fun a b : ℤ ↦ a ∈ univ ∧ b ∈ univ ∧ dist a b ≤ r)
        0 k := by
      intro k
      induction k with
      | zero => exact ReflTransGen.refl
      | succ k ih =>
        refine ih.tail ⟨mem_univ _, mem_univ _, ?_⟩
        simpa [Int.dist_eq'] using hr
    obtain ⟨k, hk⟩ := exists_nat_gt (D : ℝ)
    have : (k : ℝ) ≤ D := by
      simpa [Int.dist_eq'] using hD 0 (mem_univ _) k (mem_univ _) (hchain k)
    exact absurd (hk.trans_le this) (lt_irrefl _)
  · intro hr
    refine IsSeparated.hasDimZeroAtScale fun m _ n _ hmn ↦ ?_
    dsimp only
    rw [edist_dist, ENNReal.coe_lt_ofReal]
    exact (NNReal.coe_lt_one.2 hr).trans_le (Int.pairwise_one_le_dist hmn)

/-- The integers do not have asymptotic dimension `0`. -/
@[simp]
theorem not_asdimLE_int_zero : ¬AsdimLE ℤ 0 := fun h ↦
  (lt_irrefl (1 : ℝ≥0)) (hasDimZeroAtScale_univ_int_iff.1 (asdimLE_zero_iff.1 h 1))

/-- For `r < R`, the integers `m` such that `p (m / R)` have dimension zero at scale `r`, when
`p` never holds at two consecutive integers: a chain at scale `r` stays in one block of `R`
consecutive integers. -/
private theorem hasDimZeroAtScale_int_setOf_ediv {R : ℕ} (hR : (r : ℝ) < R) {p : ℤ → Prop}
    (hp : ∀ q, p q → ¬p (q + 1)) : HasDimZeroAtScale {m : ℤ | p (m / R)} r := by
  have hR0 : (0 : ℤ) < R := by exact_mod_cast r.coe_nonneg.trans_lt hR
  have hblock (m : ℤ) : (R : ℤ) * (m / R) ≤ m ∧ m < R * (m / R) + R :=
    ⟨Int.mul_ediv_self_le hR0.ne', Int.lt_mul_ediv_self_add hR0⟩
  refine hasDimZeroAtScale_iff_reflTransGen.2 ⟨R, fun x _ y hy hxy ↦ ?_⟩
  clear hy
  have hxy : y / R = x / R := by
    induction hxy with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨hb, hc, hbc⟩ := hbc
      rw [Int.dist_eq'] at hbc
      have hbc : |b - c| < R := by exact_mod_cast hbc.trans_lt hR
      obtain ⟨hbc₁, hbc₂⟩ := abs_lt.1 hbc
      obtain ⟨hb₁, hb₂⟩ := hblock b
      obtain ⟨hc₁, hc₂⟩ := hblock c
      have h₁ : c / R - b / R < 2 := lt_of_mul_lt_mul_left (by linarith) hR0.le
      have h₂ : b / R - c / R < 2 := lt_of_mul_lt_mul_left (by linarith) hR0.le
      have hpb : p (b / R) := hb
      have hpc : p (c / R) := hc
      rw [← ih]
      generalize b / R = q at *
      generalize c / R = q' at *
      rcases (by omega : q' = q ∨ q' = q + 1 ∨ q = q' + 1) with rfl | rfl | rfl
      · rfl
      · exact absurd hpc (hp q hpb)
      · exact absurd hpb (hp q' hpc)
  obtain ⟨hx₁, hx₂⟩ := hblock x
  obtain ⟨hy₁, hy₂⟩ := hblock y
  rw [hxy] at hy₁ hy₂
  rw [Int.dist_eq', NNReal.coe_natCast]
  exact_mod_cast (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩).le

/-- The integers have asymptotic dimension at most `1`: at scale `r`, colour `m` by the parity
of `m / R` for an integer `R > r`. -/
@[simp]
theorem asdimLE_int_one : AsdimLE ℤ 1 := by
  intro r
  obtain ⟨R, hR⟩ := exists_nat_gt (r : ℝ)
  refine ⟨![{m | Even (m / R)}, {m | Odd (m / R)}], ?_, ?_⟩
  · refine eq_univ_of_forall fun m ↦ mem_iUnion.2 ?_
    rcases Int.even_or_odd (m / R) with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact hasDimZeroAtScale_int_setOf_ediv hR fun q hq ↦ by simpa [Int.even_add_one] using hq
    · exact hasDimZeroAtScale_int_setOf_ediv hR fun q hq ↦ by
        rw [odd_add_one]
        exact Int.not_even_iff_odd.2 hq

/-- The integers have asymptotic dimension `1`. -/
@[simp]
theorem asdim_int : asdim ℤ = 1 := by
  have := asdim_eq_coe_iff.2 ⟨asdimLE_int_one, fun m hm ↦ by
    obtain rfl : m = 0 := by omega
    exact not_asdimLE_int_zero⟩
  exact_mod_cast this

end Metric
