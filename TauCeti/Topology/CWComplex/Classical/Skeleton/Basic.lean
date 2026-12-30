/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Path
public import TauCeti.Topology.UnitInterval

/-!
# Skeletal objects of relative CW complexes

The stages of a relative CW complex's skeletal filtration, bundled as topological spaces.
Characteristic-map lemmas describe their continuity on the closed unit ball (bundled as
`TauCeti.cellMap`, and for a `1`-cell as the path `TauCeti.cellPath` between its end points in the
`0`-skeleton, or `TauCeti.cellPathIn` with values in the complex), how open cells sit outside the
lower skeleton, how their coordinates are unique, and how cells account for points in consecutive
skeleta, so that a map sends `skeletonLT C (n + 1)` into a set exactly when it does so on
`skeletonLT C n` and on the closed `n`-cells (`TauCeti.mapsTo_skeletonLT_succ_iff`). The cells of
dimension below `n + 1` are the `n`-cells and those of dimension below `n`
(`TauCeti.cellLtSuccEquiv`). Every point of the complex lies in some skeleton above any given
level, which gives induction principles over the skeleta (`TauCeti.forall_mem_skeletonLT_of_map`,
`TauCeti.forall_mem_complex_of_map`). A finite-dimensional complex is equal to its skeleta from
some stage on (`TauCeti.exists_skeletonLT_eq_complex`). With a single `0`-cell, the `0`-skeleton is
the base together with that point (`TauCeti.skeletonLT_one_eq_insert`); the centre of a `0`-cell is
a point of the `0`-skeleton (`TauCeti.zeroCellCenter`). A subset of the `0`-skeleton is closed
exactly when its trace on the base is
(`TauCeti.isClosed_iff_isClosed_inter_base_of_subset_skeletonLT_one`), so a map from a preconnected
space into the `0`-skeleton cannot leave such a subset whose complement there is also closed
(`TauCeti.forall_mem_of_subset_skeletonLT_one`). The preimages of the skeleta under a map into the
ambient space form an increasing filtration (`TauCeti.preimageSkeleton`), carried along any map over
a map of bases that preserves the skeleta (`TauCeti.mapsTo_preimageSkeleton_of_mapsTo_skeletonLT`).
A map preserving the relative bases and raising skeleta by at most `s` shifts the filtration by `s`
(`TauCeti.mapsTo_preimageSkeleton_add`).

The mathematical source is Hatcher, *Algebraic Topology*, Section 2.2.
-/

public section

open Metric Set Topology Topology.RelCWComplex

universe w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X]
  {D : Set X} {C : Set X} [RelCWComplex C D]

/-- The characteristic map of an `n`-cell is continuous on the closed unit ball, as a map out of
the subtype. -/
lemma continuous_map_closedBall {n : ℕ} (j : cell C n) :
    Continuous fun y : closedBall (0 : Fin n → ℝ) 1 ↦ map n j y :=
  (continuousOn n j).comp_continuous continuous_subtypeVal fun y ↦ y.property

/-- The characteristic map of an `n`-cell, as a continuous map from the closed unit ball of
`Fin n → ℝ` into the complex. -/
def cellMap {n : ℕ} (j : cell C n) : C(closedBall (0 : Fin n → ℝ) 1, C) :=
  ⟨fun y ↦ ⟨map n j y, closedCell_subset_complex n j ⟨y, y.property, rfl⟩⟩,
    (continuous_map_closedBall j).subtype_mk _⟩

/-- The value of `TauCeti.cellMap` as a point of the complex. -/
lemma cellMap_apply {n : ℕ} (j : cell C n) (y : closedBall (0 : Fin n → ℝ) 1) :
    cellMap j y = ⟨map n j y, closedCell_subset_complex n j ⟨y, y.property, rfl⟩⟩ :=
  (rfl)

/-- The value of `TauCeti.cellMap` in the ambient space is the characteristic map. -/
@[simp]
lemma coe_cellMap_apply {n : ℕ} (j : cell C n) (y : closedBall (0 : Fin n → ℝ) 1) :
    (cellMap j y : X) = map n j y :=
  (rfl)

/-- The frontier of an `m`-cell misses every open `n`-cell with `m ≤ n`: it lies in the base and in
open cells of dimension below `m`. -/
lemma disjoint_cellFrontier_openCell {m n : ℕ} (hmn : m ≤ n) {i : cell C m} {j : cell C n} :
    Disjoint (cellFrontier m i) (openCell n j) := by
  obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell m i
  refine Disjoint.mono_left hI (disjoint_union_left.2 ⟨(disjointBase n j).symm, ?_⟩)
  simp_rw [disjoint_iUnion₂_left]
  exact fun k hk l _ ↦ disjoint_openCell_of_ne fun h ↦ (hk.trans_le hmn).ne (Sigma.mk.inj_iff.1 h).1

/-- A point of the closed unit ball and a point of the open unit ball with the same image under
characteristic maps of `n`-cells come from the same cell and are equal. -/
lemma map_eq_map_iff {n : ℕ} {i j : cell C n} {y z : Fin n → ℝ} (hy : ‖y‖ ≤ 1)
    (hz : ‖z‖ < 1) : map n i y = map n j z ↔ i = j ∧ y = z := by
  refine ⟨fun h ↦ ?_, fun ⟨hij, hyz⟩ ↦ hij ▸ hyz ▸ rfl⟩
  have hzj : map n j z ∈ openCell n j := ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
  rcases hy.lt_or_eq with hy | hy
  · obtain rfl : i = j := by
      by_contra hne
      exact (disjoint_openCell_of_ne (by simpa using hne)).ne_of_mem
        ⟨y, mem_ball_zero_iff.2 hy, rfl⟩ hzj h
    refine ⟨rfl, (map n i).injOn ?_ ?_ h⟩ <;> rw [source_eq] <;> simpa
  -- On the unit sphere `χᵢ` lands in the cell frontier, which misses the open cell of `j`.
  exact ((disjoint_cellFrontier_openCell le_rfl).notMem_of_mem_left
    ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩ (h ▸ hzj)).elim

/-- On the closed unit ball, the characteristic map of an `n`-cell takes the value at the centre
only at the centre. -/
lemma map_eq_map_zero_iff {n : ℕ} (j : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ ≤ 1) :
    map n j y = map n j 0 ↔ y = 0 :=
  (map_eq_map_iff hy (by simp)).trans (and_iff_right rfl)

variable (C) in
/-- The path along a `1`-cell `j`: its characteristic map read on `[-1, 1]`, from the end point
`χⱼ(-1)` to the end point `χⱼ(1)`. -/
def cellPath (j : cell C 1) : Path (map 1 j (fun _ ↦ -1)) (map 1 j (fun _ ↦ 1)) where
  toFun t := map 1 j (fun _ ↦ 2 * (t : ℝ) - 1)
  continuous_toFun := by
    refine (continuousOn 1 j).comp_continuous (by fun_prop) fun t ↦ ?_
    rw [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs]
    exact unitInterval.abs_two_mul_sub_one_le_one t
  source' := by simp
  target' := by norm_num

@[simp]
lemma cellPath_apply (j : cell C 1) (t : unitInterval) :
    cellPath C j t = map 1 j (fun _ ↦ 2 * (t : ℝ) - 1) :=
  (rfl)

variable (C) in
/-- The points `χⱼ(c)`, `|c| ≤ 1`, of the closed `1`-cell `j` lie in `C`; among them are its end
points `χⱼ(∓1)`. -/
lemma map_const_mem_complex (j : cell C 1) (c : ℝ) (hc : |c| ≤ 1) :
    map 1 j (fun _ ↦ c) ∈ C :=
  closedCell_subset_complex 1 j ⟨_, by
    rwa [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs], rfl⟩

variable (C) in
/-- **The path of a `1`-cell in `C`**: the characteristic map of `j` read on `[-1, 1]`, from the end
point `χⱼ(-1)` to the end point `χⱼ(1)`. Its image in `X` is `TauCeti.cellPath C j`. -/
def cellPathIn (j : cell C 1) :
    Path (⟨map 1 j fun _ ↦ -1, map_const_mem_complex C j (-1) (by norm_num)⟩ : C)
      ⟨map 1 j fun _ ↦ 1, map_const_mem_complex C j 1 (by norm_num)⟩ where
  toFun t := ⟨map 1 j fun _ ↦ 2 * (t : ℝ) - 1,
    map_const_mem_complex C j _ (unitInterval.abs_two_mul_sub_one_le_one t)⟩
  continuous_toFun := (cellPath C j).continuous.subtype_mk _
  source' := Subtype.ext (by norm_num)
  target' := Subtype.ext (by norm_num)

@[simp]
lemma coe_cellPathIn_apply (j : cell C 1) (t : unitInterval) :
    (cellPathIn C j t : X) = cellPath C j t :=
  (rfl)

variable (C) in
/-- The cells of dimension below `n + 1` are the `n`-cells and the cells of dimension below `n`. -/
@[expose] def cellLtSuccEquiv (n : ℕ) :
    cell C n ⊕ {c : Σ m, cell C m // c.fst < n} ≃ {c : Σ m, cell C m // c.fst < n + 1} where
  toFun := Sum.elim (fun j ↦ ⟨⟨n, j⟩, Nat.lt_succ_self n⟩)
    fun c ↦ ⟨c.val, c.property.trans (Nat.lt_succ_self n)⟩
  invFun c := if h : c.val.fst < n then .inr ⟨c.val, h⟩ else
    .inl (cast (congrArg (cell C) (by have := c.property; lia)) c.val.snd)
  left_inv x := by
    rcases x with j | c
    · simp only [Sum.elim_inl, Nat.lt_irrefl, ↓reduceDIte]
      exact congrArg Sum.inl (cast_eq _ _)
    · simp [c.property]
  right_inv := by
    rintro ⟨⟨m, j⟩, hm⟩
    by_cases h : m < n
    · simp [h]
    · obtain rfl : m = n := by lia
      simp

@[simp]
lemma cellLtSuccEquiv_apply_inl (n : ℕ) (j : cell C n) :
    cellLtSuccEquiv C n (.inl j) = ⟨⟨n, j⟩, Nat.lt_succ_self n⟩ :=
  (rfl)

@[simp]
lemma cellLtSuccEquiv_apply_inr (n : ℕ) (c : {c : Σ m, cell C m // c.fst < n}) :
    cellLtSuccEquiv C n (.inr c) = ⟨c.val, c.property.trans (Nat.lt_succ_self n)⟩ :=
  (rfl)

@[simp]
lemma cellLtSuccEquiv_symm_apply_mk_self (n : ℕ) (j : cell C n) (h : n < n + 1) :
    (cellLtSuccEquiv C n).symm ⟨⟨n, j⟩, h⟩ = .inl j :=
  (Equiv.symm_apply_eq _).2 rfl

@[simp]
lemma cellLtSuccEquiv_symm_apply_of_lt (n : ℕ) (c : Σ m, cell C m) (h : c.fst < n + 1)
    (hc : c.fst < n) : (cellLtSuccEquiv C n).symm ⟨c, h⟩ = .inr ⟨c, hc⟩ :=
  (Equiv.symm_apply_eq _).2 rfl

variable [T2Space X] (C)

/-- The `n`-th stage of the skeletal filtration, as an object of `TopCat`. -/
abbrev skeletonObj (n : ℕ) : TopCat.{w} := TopCat.of (skeletonLT C (n : ℕ∞) : Set X)

/-- If there are no cells of dimension at least `n`, the stage `skeletonLT C n` is the
whole relative CW complex, including its base. -/
lemma skeletonLT_eq_complex_of_isEmpty_cell (n : ℕ)
    (hn : ∀ m, n ≤ m → IsEmpty (cell C m)) :
    (skeletonLT C (n : ℕ∞) : Set X) = C := by
  refine Set.Subset.antisymm (skeletonLT C _).subset_complex ?_
  conv_lhs => rw [← union_iUnion_openCell_eq_complex (C := C)]
  refine Set.union_subset (skeletonLT C _).base_subset ?_
  refine Set.iUnion_subset fun m ↦ Set.iUnion_subset fun j ↦ ?_
  have hm : m < n := by
    by_contra h
    exact (hn m (Nat.le_of_not_gt h)).false j
  exact (openCell_subset_skeletonLT m j).trans
    (skeletonLT_mono (by exact_mod_cast hm))

/-- A finite-dimensional relative CW complex is equal to its skeleta `skeletonLT C n` for all large
`n`. -/
lemma exists_skeletonLT_eq_complex [RelCWComplex.FiniteDimensional C] :
    ∃ N : ℕ, ∀ n ≥ N, (skeletonLT C (n : ℕ∞) : Set X) = C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := D))
  exact ⟨N, fun n hn ↦ skeletonLT_eq_complex_of_isEmpty_cell C n fun m hm ↦ hN m (hn.trans hm)⟩

/-- If there are no cells of dimension less than `n`, the stage `skeletonLT C n` is the base. -/
lemma skeletonLT_eq_base_of_isEmpty_cell (n : ℕ) (hn : ∀ m < n, IsEmpty (cell C m)) :
    (skeletonLT C (n : ℕ∞) : Set X) = D := by
  rw [← iUnion_openCell_eq_skeletonLT, union_eq_left]
  refine iUnion₂_subset fun m hm ↦ ?_
  have := hn m (by exact_mod_cast hm)
  simp

/-- If there is a single `0`-cell, the stage `skeletonLT C 1` is the base together with the point
of that cell. -/
lemma skeletonLT_one_eq_insert [Unique (cell C 0)] :
    (skeletonLT C 1 : Set X) = insert (map (C := C) 0 default 0) D := by
  rw [← iUnion_openCell_eq_skeletonLT, insert_eq, union_comm]
  congr 1
  ext y
  simp [openCell_zero_eq_singleton, Unique.exists_iff, eq_comm]

/-- If there is a single `0`-cell and no cells in the dimensions `1, …, n`, the stage
`skeletonLT C (n + 1)` is the base together with the point of that cell. -/
lemma skeletonLT_eq_insert_of_isEmpty_cell [Unique (cell C 0)] (n : ℕ)
    (hn : ∀ m, 0 < m → m ≤ n → IsEmpty (cell C m)) :
    (skeletonLT C ((n : ℕ∞) + 1) : Set X) = insert (map (C := C) 0 default 0) D := by
  induction n with
  | zero => simpa using skeletonLT_one_eq_insert C
  | succ n ih =>
    have := hn (n + 1) n.succ_pos le_rfl
    -- There are no `(n + 1)`-cells, so `skeletonLT C (n + 2)` is `skeletonLT C (n + 1)`.
    rw [← ih fun m hm hmn ↦ hn m hm (by omega),
      ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := C) (n + 1), iUnion_of_empty,
      union_empty, Nat.cast_succ]

variable {C}

/-- The characteristic map of an `n`-cell sends the open unit ball into its open cell, which is
disjoint from `skeletonLT C n`. -/
lemma map_notMem_skeletonLT {n : ℕ} (j : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ < 1) :
    map n j y ∉ (skeletonLT C (n : ℕ∞) : Set X) := fun h ↦
  (disjoint_skeletonLT_openCell le_rfl).notMem_of_mem_left h ⟨y, mem_ball_zero_iff.2 hy, rfl⟩

/-- The characteristic map of an `n`-cell sends the unit sphere into `skeletonLT C n`. -/
lemma map_mem_skeletonLT_of_norm_eq_one {n : ℕ} (j : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ = 1) :
    map n j y ∈ (skeletonLT C (n : ℕ∞) : Set X) :=
  cellFrontier_subset_skeletonLT n j ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩

/-- The characteristic map of a closed `n`-cell lands in the `(n + 1)`-skeleton. -/
lemma map_mem_skeletonLT_succ {n : ℕ} (j : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ ≤ 1) :
    map n j y ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
  rw [Nat.cast_succ]
  exact closedCell_subset_skeletonLT n j ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩

/-- A point lies in `skeletonLT C (n + 1)` exactly when it lies in `skeletonLT C n` or is the image
of a point of the open unit ball under the characteristic map of an `n`-cell. -/
lemma mem_skeletonLT_succ_iff {n : ℕ} {x : X} :
    x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) ↔ x ∈ (skeletonLT C (n : ℕ∞) : Set X) ∨
      ∃ (j : cell C n) (y : Fin n → ℝ), ‖y‖ < 1 ∧ map n j y = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [Nat.cast_succ, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
    obtain hx | hx := hx
    · exact .inl hx
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hx
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with hy | hy
    · exact .inr ⟨j, y, hy, rfl⟩
    · exact .inl (map_mem_skeletonLT_of_norm_eq_one j hy)
  · rintro (hx | ⟨j, y, hy, rfl⟩)
    · exact skeletonLT_mono (by exact_mod_cast n.le_succ) hx
    · exact map_mem_skeletonLT_succ j hy.le

variable (C) in
/-- The centre of a `0`-cell, as a point of the `0`-skeleton. -/
-- The body is exposed so that the fibres over the centre, read in `X`, are those over `χₖ(0)`.
@[expose] def zeroCellCenter (k : cell C 0) : skeletonObj C 1 :=
  ⟨map 0 k 0, map_mem_skeletonLT_succ k (norm_zero.trans_le zero_le_one)⟩

@[simp]
lemma coe_zeroCellCenter (k : cell C 0) : (zeroCellCenter C k : X) = map 0 k 0 :=
  (rfl)

/-- The centre of an `n`-cell does not lie in `skeletonLT C n`. -/
lemma map_zero_notMem_skeletonLT {n : ℕ} (j : cell C n) :
    map n j 0 ∉ (skeletonLT C (n : ℕ∞) : Set X) :=
  map_notMem_skeletonLT j (by simp)

/-- If `C` lies in `skeletonLT C (n + 1)`, every cell of `C` has dimension at most `n`: the centre
of a cell of higher dimension lies outside it. -/
lemma le_of_subset_skeletonLT {n : ℕ}
    (hC : C ⊆ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) {k : ℕ} (j : cell C k) : k ≤ n := by
  by_contra! h
  exact map_zero_notMem_skeletonLT j (skeletonLT_mono (by exact_mod_cast h)
    (hC (closedCell_subset_complex k j ⟨0, mem_closedBall_self zero_le_one, rfl⟩)))

variable (C) in
/-- The end points `χⱼ(-1)` and `χⱼ(1)` of a `1`-cell `j` lie in the `0`-skeleton. -/
lemma map_mem_skeletonLT_one (j : cell C 1) {c : ℝ} (hc : |c| = 1) :
    map 1 j (fun _ ↦ c) ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set X) :=
  map_mem_skeletonLT_of_norm_eq_one j (by rw [pi_norm_const, Real.norm_eq_abs, hc])

/-- A map out of a relative CW complex sends `skeletonLT C (n + 1)` into a set `T` exactly when
it sends `skeletonLT C n` into `T` and sends every closed `n`-cell, read through its
characteristic map, into `T`. -/
lemma mapsTo_skeletonLT_succ_iff {Y : Type*} {n : ℕ} {g : C → Y} {T : Set Y} :
    MapsTo g {x : C | (x : X) ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞)} T ↔
      MapsTo g {x : C | (x : X) ∈ skeletonLT C n} T ∧ ∀ (j : cell C n) y, g (cellMap j y) ∈ T := by
  refine ⟨fun h ↦ ⟨h.mono_left fun x hx ↦ skeletonLT_mono (by exact_mod_cast n.le_succ) hx,
    fun j y ↦ h (map_mem_skeletonLT_succ j (mem_closedBall_zero_iff.1 y.property))⟩,
    fun ⟨h, hcell⟩ x hx ↦ ?_⟩
  obtain hx' | ⟨j, y, hy, hxy⟩ := (mem_skeletonLT_succ_iff (x := (x : X))).1 hx
  · exact h hx'
  · convert hcell j ⟨y, mem_closedBall_zero_iff.2 hy.le⟩
    exact Subtype.ext hxy.symm

/-- Every point of a relative CW complex lies in some skeleton above any given level. -/
lemma exists_mem_skeletonLT_add (k : ℕ) {x : X} (hx : x ∈ C) :
    ∃ j : ℕ, x ∈ (skeletonLT C ((k + j : ℕ) : ℕ∞) : Set X) := by
  rw [← iUnion_skeletonLT_eq_complex (C := C), mem_iUnion] at hx
  obtain ⟨j, hj⟩ := hx
  exact ⟨j, skeletonLT_mono (by exact_mod_cast Nat.le_add_left j k) hj⟩

/-- **Induction on the skeleta.** A property of points holds on `skeletonLT C n` as soon as it
holds on the base and, at every point `map m j y` of an open `m`-cell with `m < n`, it follows
from its truth on `skeletonLT C m`. -/
lemma forall_mem_skeletonLT_of_map {P : X → Prop} {n : ℕ∞} (hD : ∀ x ∈ D, P x)
    (hcell : ∀ m : ℕ, (m : ℕ∞) < n → ∀ (j : cell C m) (y : Fin m → ℝ), ‖y‖ < 1 →
      (∀ x ∈ (skeletonLT C (m : ℕ∞) : Set X), P x) → P (map m j y)) :
    ∀ x ∈ (skeletonLT C n : Set X), P x := by
  have hnat (k : ℕ) (hk : (k : ℕ∞) ≤ n) : ∀ x ∈ (skeletonLT C (k : ℕ∞) : Set X), P x := by
    induction k with
    | zero => simpa [skeletonLT_zero_eq_base] using hD
    | succ k ih =>
      have hk' : (k : ℕ∞) < n := lt_of_lt_of_le (mod_cast k.lt_succ_self) hk
      intro x hx
      obtain hx | ⟨j, y, hy, rfl⟩ := mem_skeletonLT_succ_iff.1 hx
      · exact ih hk'.le x hx
      · exact hcell k hk' j y hy (ih hk'.le)
  induction n using ENat.recTopCoe with
  | top =>
    intro x hx
    obtain ⟨k, hk⟩ := exists_mem_skeletonLT_add 0 (skeletonLT_top (C := C) ▸ hx)
    exact hnat (0 + k) le_top x hk
  | coe n => exact hnat n le_rfl

/-- **Induction on the skeleta**, for all points of the complex: a property holds on `C` as soon
as it holds on the base and, at every point `map n j y` of an open `n`-cell, it follows from its
truth on `skeletonLT C n`. -/
lemma forall_mem_complex_of_map {P : X → Prop} (hD : ∀ x ∈ D, P x)
    (hcell : ∀ n (j : cell C n) (y : Fin n → ℝ), ‖y‖ < 1 →
      (∀ x ∈ (skeletonLT C (n : ℕ∞) : Set X), P x) → P (map n j y)) :
    ∀ x ∈ C, P x := by
  simpa only [skeletonLT_top] using
    forall_mem_skeletonLT_of_map (n := ⊤) hD fun m _ ↦ hcell m

/-- **Closed subsets of the `0`-skeleton.** A subset `A` of the `0`-skeleton `skeletonLT C 1`,
which consists of the base `D` and the `0`-cells, is closed exactly when `A ∩ D` is closed. -/
lemma isClosed_iff_isClosed_inter_base_of_subset_skeletonLT_one {A : Set X}
    (hA : A ⊆ skeletonLT C 1) : IsClosed A ↔ IsClosed (A ∩ D) :=
  ⟨fun h ↦ h.inter (isClosedBase C), fun hAD ↦
    -- `A` misses every open cell of positive dimension.
    isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
      (hA.trans (skeletonLT C 1).subset_complex) hAD fun n hn _ ↦
      .inl ((disjoint_skeletonLT_openCell (by norm_cast)).mono_left hA)⟩

/-- **Maps into the `0`-skeleton.** A continuous map from a preconnected space into the
`0`-skeleton stays in any part `B` of the `0`-skeleton which, like its complement there, meets the
base in a closed set, as soon as it meets `B` at one point. -/
lemma forall_mem_of_subset_skeletonLT_one {B : Set X} (hB : B ⊆ skeletonLT C 1)
    (hBD : IsClosed (B ∩ D))
    (hBD' : IsClosed (((skeletonLT C 1 : Set X) \ B) ∩ D)) {Y : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] (γ : C(Y, X)) (hγ : ∀ y, γ y ∈ skeletonLT C 1) {y₀ : Y}
    (h₀ : γ y₀ ∈ B) : ∀ y, γ y ∈ B := by
  have hclosed :=
    ((isClosed_iff_isClosed_inter_base_of_subset_skeletonLT_one hB).2 hBD).preimage γ.continuous
  have hopen : IsOpen (γ ⁻¹' B) := by
    have h := ((isClosed_iff_isClosed_inter_base_of_subset_skeletonLT_one sdiff_subset).2
      hBD').preimage γ.continuous
    rw [← isClosed_compl_iff]
    convert h using 1
    ext s
    exact ⟨fun hs ↦ ⟨hγ s, hs⟩, fun hs ↦ hs.2⟩
  have huniv := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left
    (nonempty_of_mem (mem_preimage.mpr h₀)).ne_empty
  exact fun y ↦ (huniv ▸ mem_univ y : y ∈ γ ⁻¹' B)

variable {E : Type*}

variable (C) in
/-- The preimage under `f : E → X` of the `q`-skeleton of a relative CW complex `C` in `X`, the
`q`th stage of the skeletal filtration of `E`. The `q`-skeleton is `skeletonLT C (q + 1)`, the union
of the base and of the cells of dimension at most `q`; for `q < 0` it is the base. -/
def preimageSkeleton (f : E → X) (q : ℤ) : Set E :=
  f ⁻¹' skeletonLT C ((q + 1).toNat : ℕ∞)

/-- The defining equation of the skeletal filtration: `preimageSkeleton C f q` is the preimage
under `f` of `skeletonLT C (q + 1)`. -/
lemma preimageSkeleton_def (f : E → X) (q : ℤ) :
    preimageSkeleton C f q = f ⁻¹' skeletonLT C ((q + 1).toNat : ℕ∞) := by
  rw [preimageSkeleton]

@[simp]
lemma mem_preimageSkeleton_iff (f : E → X) (q : ℤ) (x : E) :
    x ∈ preimageSkeleton C f q ↔ f x ∈ skeletonLT C ((q + 1).toNat : ℕ∞) := Iff.rfl

/-- A point of a product lies over a skeleton precisely when its first coordinate does. -/
lemma mem_preimageSkeleton_fst_iff (F : Type*) (b : ℤ) (x : X × F) :
    x ∈ preimageSkeleton C Prod.fst b ↔ x.1 ∈ preimageSkeleton C id b :=
  (mem_preimageSkeleton_iff _ _ _).trans (mem_preimageSkeleton_iff (C := C) id b _).symm

/-- For `q = k - 1`, the stage `q` of the skeletal filtration is the preimage of
`skeletonLT C k`. -/
lemma preimageSkeleton_eq_preimage_skeletonLT (f : E → X) (k : ℕ) (q : ℤ) (hq : q = k - 1) :
    preimageSkeleton C f q = f ⁻¹' skeletonLT C (k : ℕ∞) := by
  rw [preimageSkeleton_def, show (q + 1).toNat = k by lia]

/-- For `q = k - 1`, the stage `q + 1` of the skeletal filtration is the preimage of
`skeletonLT C (k + 1)`. -/
lemma preimageSkeleton_add_one_eq_preimage_skeletonLT (f : E → X) (k : ℕ) (q : ℤ)
    (hq : q = k - 1) :
    preimageSkeleton C f (q + 1) = f ⁻¹' skeletonLT C ((k + 1 : ℕ) : ℕ∞) :=
  preimageSkeleton_eq_preimage_skeletonLT f (k + 1) (q + 1) (by lia)

/-- The preimages of the skeleta form an increasing filtration. -/
lemma monotone_preimageSkeleton (f : E → X) : Monotone (preimageSkeleton C f) :=
  fun _ _ h ↦ Set.preimage_mono (skeletonLT_mono (by exact_mod_cast Int.toNat_le_toNat (by lia)))

variable (C) in
/-- The skeleta of a relative CW complex, indexed by the integers as in `TauCeti.preimageSkeleton`,
form an increasing family. -/
lemma monotone_skeletonLT_toNat :
    Monotone fun q : ℤ ↦ (skeletonLT C ((q + 1).toNat : ℕ∞) : Set X) := fun _ _ h ↦ by
  simpa only [preimageSkeleton_def, Set.preimage_id] using monotone_preimageSkeleton (C := C) id h

/-- A map over `X` carries each stage of the skeletal filtration into the corresponding stage. -/
lemma mapsTo_preimageSkeleton {E' : Type*} {f : E → X} {f' : E' → X} (g : E → E')
    (hg : ∀ x, f' (g x) = f x) (q : ℤ) :
    Set.MapsTo g (preimageSkeleton C f q) (preimageSkeleton C f' q) := fun x hx ↦ by
  rwa [mem_preimageSkeleton_iff, hg]

/-- Below degree `0` the skeletal filtration is the preimage of the base. -/
@[simp]
lemma preimageSkeleton_of_neg (f : E → X) {q : ℤ} (hq : q < 0) :
    preimageSkeleton C f q = f ⁻¹' D := by
  rw [preimageSkeleton_def, Int.toNat_of_nonpos (by lia), Nat.cast_zero, skeletonLT_zero_eq_base]

/-- For an absolute CW complex the skeletal filtration is empty below degree `0`. -/
lemma preimageSkeleton_eq_empty {C : Set X} [CWComplex C] (f : E → X) {q : ℤ} (hq : q < 0) :
    preimageSkeleton C f q = ∅ := by
  rw [preimageSkeleton_of_neg f hq, Set.preimage_empty]

/-- The stage `n ≥ 0` of the skeletal filtration is the preimage of the `n`-skeleton. -/
@[simp]
lemma preimageSkeleton_natCast (f : E → X) (n : ℕ) :
    preimageSkeleton C f n = f ⁻¹' skeleton C n := by
  simp [preimageSkeleton, skeleton]

/-- The stage `n - 1` of the skeletal filtration is the preimage of the `(n - 1)`-skeleton
`skeletonLT C n`. -/
@[simp]
lemma preimageSkeleton_natCast_sub_one (f : E → X) (n : ℕ) :
    preimageSkeleton C f ((n : ℤ) - 1) = f ⁻¹' skeletonLT C n := by
  rw [preimageSkeleton_def, show ((n : ℤ) - 1 + 1).toNat = n by lia]

/-- When the `n`-skeleton `skeletonLT C (n + 1)` of `C` is all of `X`, the stage `n` of the skeletal
filtration, indexed as `(n - 1) + 1`, is all of `E`. -/
lemma preimageSkeleton_natCast_sub_one_add_one_eq_univ (f : E → X) {n : ℕ}
    (hC : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) = univ) :
    preimageSkeleton C f ((n : ℤ) - 1 + 1) = univ := by
  rw [preimageSkeleton_def, show ((n : ℤ) - 1 + 1 + 1).toNat = n + 1 by lia, hC, preimage_univ]

/-- The stage `0` of the skeletal filtration is the preimage of the `0`-skeleton. -/
@[simp]
lemma preimageSkeleton_zero (f : E → X) : preimageSkeleton C f 0 = f ⁻¹' skeleton C 0 := by
  simpa using preimageSkeleton_natCast f 0

/-- The stage `1` of the skeletal filtration is the preimage of the `1`-skeleton. -/
@[simp]
lemma preimageSkeleton_one (f : E → X) : preimageSkeleton C f 1 = f ⁻¹' skeleton C 1 := by
  simpa using preimageSkeleton_natCast f 1

/-- A numeral stage of the skeletal filtration is the preimage of the corresponding skeleton. -/
@[simp]
lemma preimageSkeleton_ofNat (f : E → X) (n : ℕ) [n.AtLeastTwo] :
    preimageSkeleton C f ofNat(n) = f ⁻¹' skeleton C ofNat(n) :=
  preimageSkeleton_natCast f n

/-- **A map over a cellular map preserves the skeletal filtrations.** If `p' ∘ f = g ∘ p` and `g`
carries each skeleton of `C` into the skeleton of `C'` of the same dimension, then `f` carries the
preimage under `p` of the `q`-skeleton of `C` into the preimage under `p'` of the `q`-skeleton of
`C'`. -/
lemma mapsTo_preimageSkeleton_of_mapsTo_skeletonLT {E' X' : Type*} [TopologicalSpace X']
    [T2Space X'] {C' D' : Set X'} [RelCWComplex C' D'] {p : E → X} {p' : E' → X'} {f : E → E'}
    {g : X → X'}
    (hfg : p' ∘ f = g ∘ p) (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) (q : ℤ) :
    MapsTo f (preimageSkeleton C p q) (preimageSkeleton C' p' q) := fun x hx ↦ by
  rw [mem_preimageSkeleton_iff, ← Function.comp_apply (f := p'), hfg]
  exact hg _ hx

/-- **A map raising the skeleta by `s` shifts the skeletal filtrations by `s`.** If `p' ∘ f` carries
the part of `E` over `skeletonLT C n` into `skeletonLT C' (n + s)` for every `n`, and the part over
the base of `C` into the base of `C'`, then `f` carries the stage `q` of the skeletal filtration of
`E` into the stage `q + s` of that of `E'`, for every integer `q`. -/
lemma mapsTo_preimageSkeleton_add {E' X' : Type*} [TopologicalSpace X'] [T2Space X']
    {C' D' : Set X'} [RelCWComplex C' D'] {p : E → X} {p' : E' → X'} {f : E → E'} {s : ℕ}
    (hD : ∀ e, p e ∈ D → p' (f e) ∈ D')
    (hf : ∀ (n : ℕ) e, p e ∈ skeletonLT C n → p' (f e) ∈ skeletonLT C' ((n + s : ℕ) : ℕ∞))
    (q : ℤ) : MapsTo f (preimageSkeleton C p q) (preimageSkeleton C' p' (q + s)) := fun e he ↦ by
  rw [mem_preimageSkeleton_iff]
  rcases le_or_gt 0 (q + 1) with hq | hq
  · rw [mem_preimageSkeleton_iff] at he
    have h := hf (q + 1).toNat e he
    rwa [show (q + 1).toNat + s = (q + s + 1).toNat by lia] at h
  · -- Below dimension `0` the skeleton of `C` is its base.
    rw [preimageSkeleton_of_neg p (show q < 0 by lia), Set.mem_preimage] at he
    exact Subcomplex.base_subset _ (hD e he)

end TauCeti
