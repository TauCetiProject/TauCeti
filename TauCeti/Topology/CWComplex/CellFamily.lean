/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.Ball.Radial.Push
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.UnitInterval

/-!
# Spaces built from families of cells are locally contractible

A CW complex is built by attaching discrete sets of cells. Here the `n`-cells form a family
`N n × Dⁿ` parametrised by a topological space `N n`, with characteristic map
`Φ n : N n × Dⁿ → Z`. For a CW complex every `N n` is discrete. For the realization of a simplicial
space whose degenerate simplices split off, `N n` is the space of nondegenerate `n`-simplices. The
conditions on the maps `Φ n` are collected in `TauCeti.IsCellFamily`: every point of `Z` lies in
exactly one open cell, the boundary of a cell lies in the cells of smaller dimension, and topologies
are determined by the characteristic maps.

The main result is that `Z` is strongly locally contractible as soon as every `N n` is
(`TauCeti.IsCellFamily.stronglyLocallyContractibleSpace`). We also show that the characteristic
maps embed the families of open cells (`TauCeti.IsCellFamily.isEmbedding_openCells`).

## Outline of the proof

Let `z = Φ m (x, y)` lie in an open `m`-cell, and let `W` be an open neighbourhood of `z`. Choose a
contractible neighbourhood `C` of `x` and a ball `D` around `y` such that `B = Φ m (C × D)` lies in
`W`. Extend `B` over the cells of dimension `n > m`, one dimension at a time: a point of an `n`-cell
belongs to the extension when it lies in the outer half of its cell, its radial segment to the
boundary lies in `W`, and the end of this segment belongs to the extension already constructed. The
union over all `n` is a neighbourhood of `z` in `W`; openness of the condition on segments follows
from compactness of the segment.

Pushing the `n`-cells radially to their boundary during the time interval
`[2⁻¹ ^ (n + 1), 2⁻¹ ^ n]`, for all `n > m`, deforms this neighbourhood onto `B`, which is
contractible since it is homeomorphic to `C × D`. The time intervals accumulate at `0`, but on each
cell only finitely many of them matter. The deformation is shown to be continuous by induction on
the dimension: sets defined by open conditions on the path of a point have open preimages in the
cells of smaller dimension, hence on the boundary of the next cell.

No separation axiom, paracompactness or local finiteness is needed.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Appendix, Proposition A.4
  (the case of CW complexes, where each `N n` is discrete).
-/

public section

open Metric Set Topology unitInterval

namespace TauCeti

variable {Z : Type*} [TopologicalSpace Z] {N : ℕ → Type*} [∀ n, TopologicalSpace (N n)]

/-- The maps `Φ n : N n × Dⁿ → Z` are the characteristic maps of families of cells building `Z`,
the `n`-cells being parametrised by the space `N n`. The ball `Dⁿ` is the closed unit ball of
`Fin n → ℝ`, as for CW complexes in Mathlib. -/
structure IsCellFamily (Φ : ∀ n, C(N n × closedBall (0 : Fin n → ℝ) 1, Z)) : Prop where
  /-- Every point lies in an open cell. -/
  exists_cell (z : Z) : ∃ (n : ℕ) (x : N n) (y : closedBall (0 : Fin n → ℝ) 1),
    ‖(y : Fin n → ℝ)‖ < 1 ∧ Φ n (x, y) = z
  /-- A point lies in only one open cell, and has only one preimage there. -/
  cell_unique {n n' : ℕ} {x : N n} {x' : N n'} {y : closedBall (0 : Fin n → ℝ) 1}
    {y' : closedBall (0 : Fin n' → ℝ) 1} (hy : ‖(y : Fin n → ℝ)‖ < 1)
    (hy' : ‖(y' : Fin n' → ℝ)‖ < 1) (h : Φ n (x, y) = Φ n' (x', y')) :
    (⟨n, x, y⟩ : Σ n, N n × closedBall (0 : Fin n → ℝ) 1) = ⟨n', x', y'⟩
  /-- The boundary of a cell lies in the open cells of smaller dimension. -/
  exists_lt_of_norm_eq_one {n : ℕ} (x : N n) {y : closedBall (0 : Fin n → ℝ) 1}
    (hy : ‖(y : Fin n → ℝ)‖ = 1) :
    ∃ k < n, ∃ (x' : N k) (y' : closedBall (0 : Fin k → ℝ) 1),
      ‖(y' : Fin k → ℝ)‖ < 1 ∧ Φ k (x', y') = Φ n (x, y)
  /-- The topology of `Z` is the finest one making the characteristic maps continuous. -/
  isOpen_of_forall_preimage {S : Set Z} (hS : ∀ n, IsOpen (Φ n ⁻¹' S)) : IsOpen S
  /-- The attaching maps of the `n`-cells are continuous for the topology determined by the cells of
  smaller dimension. -/
  isOpen_preimage_sphere {n : ℕ} {S : Set Z} (hS : ∀ k < n, IsOpen (Φ k ⁻¹' S)) :
    IsOpen {p : N n × sphere (0 : Fin n → ℝ) 1 |
      Φ n (p.1, ⟨p.2, sphere_subset_closedBall p.2.property⟩) ∈ S}

namespace IsCellFamily

/-! ### Pushing a cell outwards -/

section Push

variable {n : ℕ}

/-- The radial push of the closed unit ball, as a map of the ball to itself. -/
private noncomputable def push (s : I) (y : closedBall (0 : Fin n → ℝ) 1) :
    closedBall (0 : Fin n → ℝ) 1 :=
  ⟨radialPush 2⁻¹ s y, mem_closedBall_zero_iff.2
    (norm_radialPush_le_one s (mem_closedBall_zero_iff.1 y.property))⟩

private theorem continuous_push :
    Continuous fun p : I × closedBall (0 : Fin n → ℝ) 1 ↦ push p.1 p.2 :=
  ((continuous_radialPush (by norm_num)).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

private theorem push_zero (y : closedBall (0 : Fin n → ℝ) 1) : push 0 y = y :=
  Subtype.ext (radialPush_zero _ _)

private theorem push_of_norm_eq_one (s : I) {y : closedBall (0 : Fin n → ℝ) 1}
    (hy : ‖(y : Fin n → ℝ)‖ = 1) : push s y = y :=
  Subtype.ext (radialPush_of_norm_eq_one (by norm_num) (by norm_num) s hy)

private theorem norm_push_one {y : closedBall (0 : Fin n → ℝ) 1}
    (hy : 2⁻¹ < ‖(y : Fin n → ℝ)‖) : ‖(push 1 y : Fin n → ℝ)‖ = 1 :=
  norm_radialPush_one (by norm_num) hy.le

private theorem half_lt_norm_push (s : I) {y : closedBall (0 : Fin n → ℝ) 1}
    (hy : 2⁻¹ < ‖(y : Fin n → ℝ)‖) : 2⁻¹ < ‖(push s y : Fin n → ℝ)‖ :=
  hy.trans_le (norm_le_norm_radialPush (by norm_num) (by norm_num) s
    (mem_closedBall_zero_iff.1 y.property))

/-- Two successive pushes of a point of the outer shell are one push. -/
private theorem push_push (s s' : I) {y : closedBall (0 : Fin n → ℝ) 1}
    (hy : 2⁻¹ < ‖(y : Fin n → ℝ)‖) : push s' (push s y) = push (σ (σ s' * σ s)) y := by
  have hp : 2⁻¹ ≤ ‖radialPush 2⁻¹ s (y : Fin n → ℝ)‖ := (half_lt_norm_push s hy).le
  have h : radialPush 2⁻¹ s' (radialPush 2⁻¹ s (y : Fin n → ℝ)) =
      radialPush 2⁻¹ (σ (σ s' * σ s)) (y : Fin n → ℝ) := by
    rw [radialPush_of_le_norm (by norm_num) hp, add_smul, mul_smul,
      inv_norm_smul_radialPush (by norm_num), radialPush_of_le_norm (by norm_num) hy.le,
      radialPush_of_le_norm (by norm_num) hy.le, smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [coe_symm_eq, Set.Icc.coe_mul]
    ring
  exact Subtype.ext h

private theorem push_one_push (s : I) {y : closedBall (0 : Fin n → ℝ) 1}
    (hy : 2⁻¹ < ‖(y : Fin n → ℝ)‖) : push 1 (push s y) = push 1 y := by
  simpa using push_push s 1 hy

end Push

/-! ### The dimension of a point -/

variable {Φ : ∀ n, C(N n × closedBall (0 : Fin n → ℝ) 1, Z)}

/-- The dimension of the cell whose interior contains `z`. -/
private noncomputable def dim (hΦ : IsCellFamily Φ) (z : Z) : ℕ := (hΦ.exists_cell z).choose

variable (hΦ : IsCellFamily Φ)
include hΦ

private theorem dim_eq {n : ℕ} (x : N n) {y : closedBall (0 : Fin n → ℝ) 1}
    (hy : ‖(y : Fin n → ℝ)‖ < 1) : hΦ.dim (Φ n (x, y)) = n := by
  obtain ⟨x', y', hy', h⟩ := (hΦ.exists_cell (Φ n (x, y))).choose_spec
  exact congrArg Sigma.fst (hΦ.cell_unique hy' hy h)

private theorem dim_lt {n : ℕ} (x : N n) {y : closedBall (0 : Fin n → ℝ) 1}
    (hy : ‖(y : Fin n → ℝ)‖ = 1) : hΦ.dim (Φ n (x, y)) < n := by
  obtain ⟨k, hk, x', y', hy', h⟩ := hΦ.exists_lt_of_norm_eq_one x hy
  rw [← h, hΦ.dim_eq x' hy']
  exact hk

private theorem dim_le {n : ℕ} (x : N n) (y : closedBall (0 : Fin n → ℝ) 1) :
    hΦ.dim (Φ n (x, y)) ≤ n :=
  (mem_closedBall_zero_iff.1 y.property).lt_or_eq.elim (fun h ↦ (hΦ.dim_eq x h).le)
    fun h ↦ (hΦ.dim_lt x h).le

/-- A subset of `Z` is open exactly when its preimages under all characteristic maps are. -/
protected theorem isOpen_iff {S : Set Z} : IsOpen S ↔ ∀ n, IsOpen (Φ n ⁻¹' S) :=
  ⟨fun hS n ↦ hS.preimage (Φ n).continuous, hΦ.isOpen_of_forall_preimage⟩

/-- The preimage of a set along the outer push of an `n`-cell is open, if its preimages in the
cells of smaller dimension are. -/
private theorem isOpen_preimage_push_one {n : ℕ} {S : Set Z}
    (hS : ∀ k < n, IsOpen (Φ k ⁻¹' S)) :
    IsOpen {p : N n × closedBall (0 : Fin n → ℝ) 1 |
      2⁻¹ < ‖(p.2 : Fin n → ℝ)‖ ∧ Φ n (p.1, push 1 p.2) ∈ S} := by
  have hsh : IsOpen {p : N n × closedBall (0 : Fin n → ℝ) 1 | 2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} :=
    isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd).norm
  have hc : Continuous fun p : {p : N n × closedBall (0 : Fin n → ℝ) 1 |
      2⁻¹ < ‖(p.2 : Fin n → ℝ)‖} ↦ ((p.val.1, ⟨(push 1 p.val.2 : Fin n → ℝ),
        mem_sphere_zero_iff_norm.2 (norm_push_one p.property)⟩) : N n × sphere (0 : Fin n → ℝ) 1) :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_subtypeVal.comp (continuous_push.comp (continuous_const.prodMk
        (continuous_snd.comp continuous_subtypeVal)))).subtype_mk _)
  convert hsh.isOpenMap_subtypeVal _ ((hΦ.isOpen_preimage_sphere hS).preimage hc) using 1
  ext p
  exact ⟨fun h ↦ ⟨⟨p, h.1⟩, h.2, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact ⟨q.property, hq⟩⟩

omit hΦ in
/-- Membership in an open neighbourhood built outwards from a set `B` of points of `m`-dimensional
cells: a point of a cell of larger dimension belongs to it when it lies in the outer half of its
cell, its radial segment to the boundary lies in `W`, and the end of this segment belongs to the
neighbourhood. -/
private inductive Nbhd (Φ : ∀ n, C(N n × closedBall (0 : Fin n → ℝ) 1, Z)) (m : ℕ) (W B : Set Z) :
    Z → Prop
  | base {z : Z} (hz : z ∈ B) : Nbhd Φ m W B z
  | shell {n : ℕ} (hn : m < n) {x : N n} {y : closedBall (0 : Fin n → ℝ) 1}
      (hy : 2⁻¹ < ‖(y : Fin n → ℝ)‖) (hy1 : ‖(y : Fin n → ℝ)‖ < 1)
      (hW : ∀ s, Φ n (x, push s y) ∈ W) (h : Nbhd Φ m W B (Φ n (x, push 1 y))) :
      Nbhd Φ m W B (Φ n (x, y))

section Nbhd

variable {m : ℕ} {W B : Set Z} (hBW : B ⊆ W)

omit hΦ in
include hBW in
private theorem Nbhd.mem {z : Z} (h : Nbhd Φ m W B z) : z ∈ W := by
  cases h with
  | base hz => exact hBW hz
  | shell _ _ _ hW _ => simpa only [push_zero] using hW 0

omit hΦ in
private theorem Nbhd.mono {B' : Set Z} (hB : B' ⊆ B) {z : Z} (h : Nbhd Φ m W B' z) :
    Nbhd Φ m W B z := by
  induction h with
  | base hz => exact .base (hB hz)
  | shell hn hy hy1 hW _ ih => exact .shell hn hy hy1 hW ih

private theorem nbhd_iff_mem {z : Z} (hz : hΦ.dim z ≤ m) : Nbhd Φ m W B z ↔ z ∈ B := by
  refine ⟨fun h ↦ ?_, .base⟩
  cases h with
  | base h => exact h
  | shell hn _ hy1 _ _ => exact absurd hz (by rw [hΦ.dim_eq _ hy1]; omega)

private theorem Nbhd.le_dim (hB : ∀ z ∈ B, hΦ.dim z = m) {z : Z} (h : Nbhd Φ m W B z) :
    m ≤ hΦ.dim z := by
  cases h with
  | base h => exact (hB _ h).ge
  | shell hn _ hy1 _ _ => rw [hΦ.dim_eq _ hy1]; exact hn.le

include hBW in
private theorem nbhd_apply_iff (hB : ∀ z ∈ B, hΦ.dim z = m)
    {n : ℕ} (hn : m < n) (x : N n) (y : closedBall (0 : Fin n → ℝ) 1) :
    Nbhd Φ m W B (Φ n (x, y)) ↔ 2⁻¹ < ‖(y : Fin n → ℝ)‖ ∧ (∀ s, Φ n (x, push s y) ∈ W) ∧
      Nbhd Φ m W B (Φ n (x, push 1 y)) := by
  rcases (mem_closedBall_zero_iff.1 y.property).lt_or_eq with hy | hy
  · refine ⟨fun h ↦ ?_, fun h ↦ .shell hn h.1 hy h.2.1 h.2.2⟩
    generalize hz : Φ n (x, y) = z at h
    cases h with
    | base h => exact absurd (hB _ h) (by rw [← hz, hΦ.dim_eq x hy]; omega)
    | shell _ h1 h2 h3 h4 =>
      cases hΦ.cell_unique hy h2 hz
      exact ⟨h1, h3, h4⟩
  · simp only [push_of_norm_eq_one _ hy, hy, forall_const]
    exact ⟨fun h ↦ ⟨by norm_num, h.mem hBW, h⟩, fun h ↦ h.2.2⟩

include hBW in
/-- The neighbourhood is open, if `W` is open and `B` is open among the `m`-cells. -/
private theorem isOpen_preimage_nbhd (hB : ∀ z ∈ B, hΦ.dim z = m)
    (hW : IsOpen W) (hBo : IsOpen (Φ m ⁻¹' B)) (n : ℕ) :
    IsOpen (Φ n ⁻¹' {z | Nbhd Φ m W B z}) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases lt_trichotomy n m with hn | rfl | hn
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    exact absurd (Nbhd.le_dim hΦ hB hp) (not_le.2 ((hΦ.dim_le p.1 p.2).trans_lt hn))
  · convert hBo using 1
    ext p
    exact hΦ.nbhd_iff_mem (hΦ.dim_le p.1 p.2)
  · have h₂ : IsOpen {p : N n × closedBall (0 : Fin n → ℝ) 1 |
        ∀ s ∈ (univ : Set I), Φ n (p.1, push s p.2) ∈ W} := by
      refine isOpen_iff_mem_nhds.2 fun p hp ↦
        isCompact_univ.eventually_forall_of_forall_eventually fun s hs ↦ ?_
      have hc : Continuous fun q : (N n × closedBall (0 : Fin n → ℝ) 1) × I ↦
          Φ n (q.1.1, push q.2 q.1.2) :=
        (Φ n).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_push.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
      exact hc.continuousAt.eventually (hW.mem_nhds (hp s hs))
    convert h₂.inter (hΦ.isOpen_preimage_push_one ih) using 1
    ext p
    simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_univ, forall_const]
    rw [← and_left_comm]
    exact hΦ.nbhd_apply_iff hBW hB hn p.1 p.2

end Nbhd

/-! ### The deformation -/

omit hΦ in
open Classical in
/-- The push of the cells of dimension `n > m`, fixing all other points. -/
private noncomputable def stage (Φ : ∀ n, C(N n × closedBall (0 : Fin n → ℝ) 1, Z)) (m n : ℕ)
    (s : I) (z : Z) : Z :=
  if h : m < n ∧ ∃ p : N n × closedBall (0 : Fin n → ℝ) 1, ‖(p.2 : Fin n → ℝ)‖ < 1 ∧ Φ n p = z then
    Φ n (h.2.choose.1, push s h.2.choose.2) else z

private theorem stage_of_dim_lt {m n : ℕ} {z : Z} (hz : hΦ.dim z < n) (s : I) :
    stage Φ m n s z = z := by
  refine dite_eq_right fun ⟨_, p, hp, h⟩ ↦ hz.ne ?_
  rw [← h]
  exact hΦ.dim_eq p.1 hp

private theorem stage_apply {m n : ℕ} (hn : m < n) (s : I) (x : N n)
    (y : closedBall (0 : Fin n → ℝ) 1) : stage Φ m n s (Φ n (x, y)) = Φ n (x, push s y) := by
  rcases (mem_closedBall_zero_iff.1 y.property).lt_or_eq with hy | hy
  · have h : m < n ∧ ∃ p : N n × closedBall (0 : Fin n → ℝ) 1,
        ‖(p.2 : Fin n → ℝ)‖ < 1 ∧ Φ n p = Φ n (x, y) := ⟨hn, (x, y), hy, rfl⟩
    have he : h.2.choose = (x, y) :=
      eq_of_heq (Sigma.mk.inj (hΦ.cell_unique h.2.choose_spec.1 hy h.2.choose_spec.2)).2
    rw [stage, dite_eq_left h, he]
  · rw [hΦ.stage_of_dim_lt (hΦ.dim_lt x hy), push_of_norm_eq_one s hy]

omit hΦ in
private theorem stage_of_le {m n : ℕ} (hn : n ≤ m) (s : I) (z : Z) : stage Φ m n s z = z :=
  dite_eq_right fun h ↦ absurd h.1 hn.not_gt

private theorem stage_zero (m n : ℕ) (z : Z) : stage Φ m n 0 z = z := by
  by_cases h : m < n ∧ ∃ p : N n × closedBall (0 : Fin n → ℝ) 1, ‖(p.2 : Fin n → ℝ)‖ < 1 ∧ Φ n p = z
  · obtain ⟨hn, p, -, rfl⟩ := h
    exact (hΦ.stage_apply hn 0 p.1 p.2).trans (by rw [push_zero])
  · exact dite_eq_right h

omit hΦ in
/-- The pushes of the cells of dimension at most `k`, the largest dimension first. The cells of
dimension `n` are pushed during the time interval `[2⁻¹ ^ (n + 1), 2⁻¹ ^ n]`. -/
private noncomputable def run (Φ : ∀ n, C(N n × closedBall (0 : Fin n → ℝ) 1, Z)) (m : ℕ) :
    ℕ → I → Z → Z
  | 0, _, z => z
  | k + 1, t, z => run Φ m k t (stage Φ m (k + 1) (dyadicArcParam (k + 1) t) z)

private theorem run_of_le {m k : ℕ} {t : I} (ht : (t : ℝ) ≤ (2 ^ (k + 1))⁻¹) (z : Z) :
    run Φ m k t z = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (t : ℝ) ≤ (2 ^ (k + 1))⁻¹ := ht.trans (by gcongr <;> norm_num)
    rw [run, dyadicArcParam_eq_zero_iff.2 ht, hΦ.stage_zero, ih h]

private theorem run_add {m k : ℕ} {z : Z} (hz : hΦ.dim z ≤ k) (j : ℕ) (t : I) :
    run Φ m (k + j) t z = run Φ m k t z := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, run, hΦ.stage_of_dim_lt (by omega), ih]

/-- The deformation: the pushes of all cells of dimension larger than `m`, the cells of dimension
`n` being pushed during the time interval `[2⁻¹ ^ (n + 1), 2⁻¹ ^ n]`. -/
private noncomputable def flow (m : ℕ) (t : I) (z : Z) : Z := run Φ m (hΦ.dim z) t z

private theorem flow_eq_run {m k : ℕ} {z : Z} (hz : hΦ.dim z ≤ k) (t : I) :
    hΦ.flow m t z = run Φ m k t z := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hz
  exact (hΦ.run_add le_rfl j t).symm

private theorem flow_zero (m : ℕ) (z : Z) : hΦ.flow m 0 z = z :=
  hΦ.run_of_le (by simp) z

private theorem flow_of_dim_le {m : ℕ} {z : Z} (hz : hΦ.dim z ≤ m) (t : I) :
    hΦ.flow m t z = z := by
  have h (k : ℕ) (hk : k ≤ m) : run Φ m k t z = z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run, stage_of_le hk, ih (by omega)]
  exact h _ hz

private theorem flow_apply_of_le {m n : ℕ} (hn : m < n) {t : I} (ht : (t : ℝ) ≤ (2 ^ n)⁻¹)
    (x : N n) (y : closedBall (0 : Fin n → ℝ) 1) :
    hΦ.flow m t (Φ n (x, y)) = Φ n (x, push (dyadicArcParam n t) y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  rw [hΦ.flow_eq_run (hΦ.dim_le x y), run, hΦ.stage_apply hn, hΦ.run_of_le ht]

private theorem flow_apply_of_ge {m n : ℕ} (hn : m < n) {t : I} (ht : (2 ^ n)⁻¹ ≤ (t : ℝ))
    (x : N n) {y : closedBall (0 : Fin n → ℝ) 1} (hy : 2⁻¹ < ‖(y : Fin n → ℝ)‖) :
    hΦ.flow m t (Φ n (x, y)) = hΦ.flow m t (Φ n (x, push 1 y)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  rw [hΦ.flow_eq_run (hΦ.dim_le x y), run, hΦ.stage_apply hn, dyadicArcParam_eq_one_iff.2 ht,
    ← hΦ.flow_eq_run (Nat.lt_succ_iff.1 (hΦ.dim_lt x (norm_push_one hy)))]

section Flow

variable {m : ℕ} {W B : Set Z} (hBW : B ⊆ W)

include hBW in
/-- The deformation preserves the neighbourhood. -/
private theorem nbhd_flow (hB : ∀ z ∈ B, hΦ.dim z = m) {z : Z} (hz : Nbhd Φ m W B z) (t : I) :
    Nbhd Φ m W B (hΦ.flow m t z) := by
  induction hz with
  | base h => exact (hΦ.flow_of_dim_le (hB _ h).le t).symm ▸ .base h
  | @shell n hn x y hy _ hW h ih =>
    rcases le_total (t : ℝ) (2 ^ n)⁻¹ with ht | ht
    · rw [hΦ.flow_apply_of_le hn ht, hΦ.nbhd_apply_iff hBW hB hn, push_one_push _ hy]
      exact ⟨half_lt_norm_push _ hy, fun s ↦ push_push _ s hy ▸ hW _, h⟩
    · rwa [hΦ.flow_apply_of_ge hn ht x hy]

/-- The deformation ends in `B`. -/
private theorem flow_one_mem (hB : ∀ z ∈ B, hΦ.dim z = m) {z : Z} (hz : Nbhd Φ m W B z) :
    hΦ.flow m 1 z ∈ B := by
  induction hz with
  | base h => exact (hΦ.flow_of_dim_le (hB _ h).le 1).symm ▸ h
  | shell hn hy _ _ _ ih =>
    rwa [hΦ.flow_apply_of_ge hn (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)) _ hy]

open Classical in
/-- The trajectory of a point, as a continuous path when it is one. -/
private noncomputable def traj (m : ℕ) (z : Z) : C(I, Z) :=
  if h : Continuous fun t ↦ hΦ.flow m t z then ⟨_, h⟩ else .const _ z

private theorem traj_apply {z : Z} (h : Continuous fun t ↦ hΦ.flow m t z) (t : I) :
    hΦ.traj m z t = hΦ.flow m t z := by
  rw [traj, dite_eq_left h, ContinuousMap.coe_mk]

/-- If the deformation is continuous along the `k`-cells, then sets defined by open conditions on
trajectories have open preimages in the `k`-cells. -/
private theorem isOpen_preimage_traj {k : ℕ} (hV : IsOpen (Φ k ⁻¹' {z | Nbhd Φ m W B z}))
    (hk : ∀ p, Nbhd Φ m W B (Φ k p) → ∀ t, ContinuousAt
      (fun q : (N k × closedBall (0 : Fin k → ℝ) 1) × I ↦ hΦ.flow m q.2 (Φ k q.1)) (p, t))
    {O : Set C(I, Z)} (hO : IsOpen O) :
    IsOpen (Φ k ⁻¹' {z | Nbhd Φ m W B z ∧ hΦ.traj m z ∈ O}) := by
  let F : C((Φ k ⁻¹' {z | Nbhd Φ m W B z}) × I, Z) :=
    ⟨fun q ↦ hΦ.flow m q.2 (Φ k q.1), continuous_iff_continuousAt.2 fun q ↦
      (hk q.1 q.1.property q.2).comp (f := fun q : (Φ k ⁻¹' {z | Nbhd Φ m W B z}) × I ↦
        ((q.1 : N k × closedBall (0 : Fin k → ℝ) 1), q.2)) (by fun_prop)⟩
  have hF : (Φ k ⁻¹' {z | Nbhd Φ m W B z}).domRestrict (fun p ↦ hΦ.traj m (Φ k p)) =
      F.curry := by
    ext p t
    have h : Continuous fun t ↦ hΦ.flow m t (Φ k p) :=
      (F.comp (.prodMk (.const _ p) (.id I))).continuous
    exact hΦ.traj_apply h t
  exact (continuousOn_iff_continuous_domRestrict.2 (hF ▸ F.curry.continuous)).isOpen_inter_preimage
    hV hO

include hBW in
/-- The inductive step for the continuity of the deformation along cells. -/
private theorem continuousAt_flow_push_one (hB : ∀ z ∈ B, hΦ.dim z = m) {n : ℕ} (hn : m < n)
    (hV : ∀ k < n, IsOpen (Φ k ⁻¹' {z | Nbhd Φ m W B z}))
    (ih : ∀ k < n, ∀ p, Nbhd Φ m W B (Φ k p) → ∀ t, ContinuousAt
      (fun q : (N k × closedBall (0 : Fin k → ℝ) 1) × I ↦ hΦ.flow m q.2 (Φ k q.1)) (p, t))
    {p : N n × closedBall (0 : Fin n → ℝ) 1} (hp : Nbhd Φ m W B (Φ n p)) (t : I) :
    ContinuousAt (fun q : (N n × closedBall (0 : Fin n → ℝ) 1) × I ↦
      hΦ.flow m q.2 (Φ n (q.1.1, push 1 q.1.2))) (p, t) := by
  have hnb (q) (hq : Nbhd Φ m W B (Φ n q)) := (hΦ.nbhd_apply_iff hBW hB hn q.1 q.2).1 hq
  have hO {O : Set C(I, Z)} (hO : IsOpen O) := hΦ.isOpen_preimage_push_one fun k hk ↦
    hΦ.isOpen_preimage_traj (hV k hk) (ih k hk) hO
  have hc : ContinuousAt (fun q : N n × closedBall (0 : Fin n → ℝ) 1 ↦
      hΦ.traj m (Φ n (q.1, push 1 q.2))) p := by
    refine tendsto_nhds.2 fun O hOo hpO ↦ ?_
    filter_upwards [(hO hOo).mem_nhds ⟨(hnb p hp).1, (hnb p hp).2.2, hpO⟩] with q hq
    exact hq.2.2
  refine ((hc.comp continuousAt_fst).eval continuousAt_snd).congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds ((hO isOpen_univ).mem_nhds
    ⟨(hnb p hp).1, (hnb p hp).2.2, mem_univ _⟩)] with q hq
  refine hΦ.traj_apply ?_ q.2
  obtain ⟨k, hk, x', y', -, h⟩ := hΦ.exists_lt_of_norm_eq_one q.1.1 (norm_push_one hq.1)
  rw [← h]
  exact continuous_iff_continuousAt.2 fun t ↦ (ih k hk (x', y') (h ▸ hq.2.1) t).comp
    (f := fun t : I ↦ ((x', y'), t)) (by fun_prop)

include hBW in
/-- The deformation is jointly continuous along the cells meeting the neighbourhood. -/
private theorem continuousAt_flow_apply (hB : ∀ z ∈ B, hΦ.dim z = m)
    (hW : IsOpen W) (hBo : IsOpen (Φ m ⁻¹' B)) (n : ℕ)
    (p : N n × closedBall (0 : Fin n → ℝ) 1) (hp : Nbhd Φ m W B (Φ n p)) (t : I) :
    ContinuousAt (fun q : (N n × closedBall (0 : Fin n → ℝ) 1) × I ↦
      hΦ.flow m q.2 (Φ n q.1)) (p, t) := by
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  have hV := hΦ.isOpen_preimage_nbhd hBW hB hW hBo
  rcases le_or_gt n m with hn | hn
  · simp only [hΦ.flow_of_dim_le ((hΦ.dim_le _ _).trans hn)]
    fun_prop
  have hE : {q : (N n × closedBall (0 : Fin n → ℝ) 1) × I | (q.2 : ℝ) ≤ (2 ^ n)⁻¹} ∪
      {q | (2 ^ n)⁻¹ ≤ (q.2 : ℝ)} = univ := 
    eq_univ_of_forall fun q ↦ le_total (q.2 : ℝ) (2 ^ n)⁻¹
  rw [← continuousWithinAt_univ, ← hE, continuousWithinAt_union]
  constructor
  · by_cases ht : (t : ℝ) ≤ (2 ^ n)⁻¹
    · have hc : Continuous fun q : (N n × closedBall (0 : Fin n → ℝ) 1) × I ↦
          Φ n (q.1.1, push (dyadicArcParam n q.2) q.1.2) :=
        (Φ n).continuous.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_push.comp
          (((continuous_dyadicArcParam n).comp continuous_snd).prodMk
            (continuous_snd.comp continuous_fst))))
      exact hc.continuousWithinAt.congr (fun q hq ↦ hΦ.flow_apply_of_le hn hq _ _)
        (hΦ.flow_apply_of_le hn ht _ _)
    · refine continuousWithinAt_of_notMem_closure ?_
      rwa [(isClosed_le (by fun_prop) continuous_const).closure_eq]
  · by_cases ht : (2 ^ n)⁻¹ ≤ (t : ℝ)
    · have hy (q) (hq : Nbhd Φ m W B (Φ n q)) := ((hΦ.nbhd_apply_iff hBW hB hn q.1 q.2).1 hq).1
      refine (hΦ.continuousAt_flow_push_one hBW hB hn (fun k _ ↦ hV k)
        ih hp t).continuousWithinAt.congr_of_eventuallyEq ?_
        (hΦ.flow_apply_of_ge hn ht _ (hy p hp))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuousAt_fst.preimage_mem_nhds ((hV n).mem_nhds hp))] with q hq hq'
      exact hΦ.flow_apply_of_ge hn hq _ (hy _ hq')
    · refine continuousWithinAt_of_notMem_closure ?_
      rwa [(isClosed_le continuous_const (by fun_prop)).closure_eq]

include hBW in
/-- The deformation is jointly continuous on the neighbourhood. -/
private theorem continuousOn_flow (hB : ∀ z ∈ B, hΦ.dim z = m)
    (hW : IsOpen W) (hBo : IsOpen (Φ m ⁻¹' B)) :
    ContinuousOn (fun q : I × Z ↦ hΦ.flow m q.1 q.2) (univ ×ˢ {z | Nbhd Φ m W B z}) := by
  have hV := hΦ.isOpen_preimage_nbhd hBW hB hW hBo
  have hk := hΦ.continuousAt_flow_apply hBW hB hW hBo
  rintro ⟨t, z⟩ ⟨-, hz⟩
  have hc : ContinuousAt (hΦ.traj m) z := by
    refine tendsto_nhds.2 fun O hOo hzO ↦ ?_
    filter_upwards [(hΦ.isOpen_of_forall_preimage fun k ↦
      hΦ.isOpen_preimage_traj (hV k) (hk k) hOo).mem_nhds ⟨hz, hzO⟩] with q hq
    exact hq.2
  refine (((hc.comp continuousAt_snd).eval continuousAt_fst).congr ?_).continuousWithinAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    ((hΦ.isOpen_of_forall_preimage hV).mem_nhds hz)] with q hq
  refine hΦ.traj_apply ?_ q.1
  obtain ⟨k, x, y, -, h⟩ := hΦ.exists_cell q.2
  rw [← h]
  exact continuous_iff_continuousAt.2 fun t ↦ (hk k (x, y) (h ▸ hq) t).comp
    (f := fun t : I ↦ ((x, y), t)) (by fun_prop)

end Flow

/-! ### The open cells and local contractibility -/

private theorem dim_of_mem_image {m : ℕ} {S : Set (N m × closedBall (0 : Fin m → ℝ) 1)}
    (hS : ∀ p ∈ S, ‖(p.2 : Fin m → ℝ)‖ < 1) {z : Z} (hz : z ∈ Φ m '' S) : hΦ.dim z = m := by
  obtain ⟨p, hp, rfl⟩ := hz
  exact hΦ.dim_eq p.1 (hS p hp)

private theorem preimage_image_eq {m : ℕ} {S : Set (N m × closedBall (0 : Fin m → ℝ) 1)}
    (hS : ∀ p ∈ S, ‖(p.2 : Fin m → ℝ)‖ < 1) : Φ m ⁻¹' (Φ m '' S) = S := by
  refine (subset_preimage_image _ _).antisymm' ?_
  rintro p ⟨q, hq, h⟩
  rcases (mem_closedBall_zero_iff.1 p.2.property).lt_or_eq with hp | hp
  · have hqp : q = p := eq_of_heq (Sigma.mk.inj (hΦ.cell_unique (hS q hq) hp h)).2
    exact hqp ▸ hq
  · exact absurd (hΦ.dim_lt p.1 hp) (by rw [← h, hΦ.dim_eq q.1 (hS q hq)]; exact lt_irrefl m)

/-- The characteristic map of a family of cells embeds the family of open cells. -/
theorem isEmbedding_openCells (m : ℕ) :
    IsEmbedding fun p : {p : N m × closedBall (0 : Fin m → ℝ) 1 | ‖(p.2 : Fin m → ℝ)‖ < 1} ↦
      Φ m p := by
  have hlt : IsOpen {p : N m × closedBall (0 : Fin m → ℝ) 1 | ‖(p.2 : Fin m → ℝ)‖ < 1} :=
    isOpen_lt (continuous_subtypeVal.comp continuous_snd).norm continuous_const
  refine ⟨⟨le_antisymm ((Φ m).continuous.comp continuous_subtypeVal).le_induced
    fun O hO ↦ isOpen_induced_iff.2 ?_⟩, fun p q h ↦
      Subtype.ext (eq_of_heq (Sigma.mk.inj (hΦ.cell_unique p.property q.property h)).2)⟩
  have hS : ∀ p ∈ Subtype.val '' O, ‖(p.2 : Fin m → ℝ)‖ < 1 := by
    rintro _ ⟨p, -, rfl⟩
    exact p.property
  have hB : ∀ z ∈ Φ m '' (Subtype.val '' O), hΦ.dim z = m := fun _ ↦ hΦ.dim_of_mem_image hS
  have hpre := hΦ.preimage_image_eq hS
  refine ⟨{z | Nbhd Φ m univ (Φ m '' (Subtype.val '' O)) z}, hΦ.isOpen_of_forall_preimage
    (hΦ.isOpen_preimage_nbhd (subset_univ _) hB isOpen_univ
      (hpre.symm ▸ hlt.isOpenMap_subtypeVal O hO)), ?_⟩
  ext p
  refine (hΦ.nbhd_iff_mem (hΦ.dim_le p.val.1 p.val.2)).trans ?_
  exact (Set.ext_iff.1 hpre p.val).trans (Subtype.val_injective.mem_set_image)

/-- The image of the product of a contractible set of parameters and a small ball in the open cell
is contractible. -/
private theorem contractibleSpace_image {m : ℕ} {C : Set (N m)} [ContractibleSpace C]
    (y : closedBall (0 : Fin m → ℝ) 1) {r : ℝ} (hr : 0 < r)
    (hy : ball (y : Fin m → ℝ) r ⊆ ball 0 1) :
    ContractibleSpace (Φ m '' (C ×ˢ ball y r)) := by
  have hball : ContractibleSpace (ball y r) := by
    have h : Subtype.val '' ball y r = ball (y : Fin m → ℝ) r := by
      ext v
      exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv,
        fun hv ↦ ⟨⟨v, ball_subset_closedBall (hy hv)⟩, hv, rfl⟩⟩
    have := (convex_ball (y : Fin m → ℝ) r).contractibleSpace ⟨_, mem_ball_self hr⟩
    rw [← h] at this
    exact (IsEmbedding.subtypeVal.homeomorphImage (ball y r)).contractibleSpace
  have hprod : ContractibleSpace ↥(C ×ˢ ball y r) := (Homeomorph.Set.prod C _).contractibleSpace
  have he : IsEmbedding ((C ×ˢ ball y r).domRestrict (Φ m)) :=
    (hΦ.isEmbedding_openCells m).comp
      (IsEmbedding.inclusion fun (p : N m × _) (hp : p ∈ C ×ˢ ball y r) ↦
        mem_ball_zero_iff.1 (hy hp.2))
  exact range_domRestrict (Φ m) (C ×ˢ ball y r) ▸ he.toHomeomorph.symm.contractibleSpace

/-- The neighbourhood built outwards from a contractible set `B'` of points of `m`-cells is
contractible, if `B'` lies in a set `B` of such points which is open among the `m`-cells. -/
private theorem contractibleSpace_nbhd {m : ℕ} {W B B' : Set Z} (hBW : B ⊆ W)
    (hB : ∀ z ∈ B, hΦ.dim z = m) (hW : IsOpen W) (hBo : IsOpen (Φ m ⁻¹' B)) (hB' : B' ⊆ B)
    [ContractibleSpace B'] : ContractibleSpace {z | Nbhd Φ m W B' z} := by
  have hB'm : ∀ z ∈ B', hΦ.dim z = m := fun z hz ↦ hB z (hB' hz)
  have hc : Continuous fun q : I × {z | Nbhd Φ m W B' z} ↦ hΦ.flow m q.1 q.2 :=
    (hΦ.continuousOn_flow hBW hB hW hBo).comp_continuous (f := fun q : I × {z | Nbhd Φ m W B' z} ↦
      (q.1, (q.2 : Z))) (by fun_prop) fun q ↦ ⟨mem_univ _, q.2.property.mono hB'⟩
  exact (ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction (A := B')
    (B := {z | Nbhd Φ m W B' z}) (fun _ ↦ .base) _ hc
    (fun q ↦ hΦ.nbhd_flow (hB'.trans hBW) hB'm q.2.property q.1) (fun z ↦ hΦ.flow_zero m z)
    (fun z ↦ hΦ.flow_one_mem hB'm z.property)
    (fun t z hz ↦ (hΦ.flow_of_dim_le (hB'm z hz).le t).symm ▸ hz)).symm.contractibleSpace

/-- A space built from families of cells is strongly locally contractible, if the spaces
parametrising the cells are. -/
protected theorem stronglyLocallyContractibleSpace [∀ n, StronglyLocallyContractibleSpace (N n)] :
    StronglyLocallyContractibleSpace Z := by
  refine ⟨fun z ↦ Filter.hasBasis_self.2 fun T hT ↦ ?_⟩
  obtain ⟨W, hWT, hW, hzW⟩ := mem_nhds_iff.1 hT
  obtain ⟨m, x, y, hy, rfl⟩ := hΦ.exists_cell z
  obtain ⟨U, hU, hxU, r, hr, hry, hUr⟩ : ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ r > 0,
      ball (y : Fin m → ℝ) r ⊆ ball 0 1 ∧ U ×ˢ ball y r ⊆ Φ m ⁻¹' W := by
    obtain ⟨⟨U, r⟩, ⟨hU, hr⟩, h⟩ := ((nhds_basis_opens x).prod_nhds nhds_basis_ball).mem_iff.1
      ((hW.preimage (Φ m).continuous).mem_nhds hzW)
    refine ⟨U, hU.2, hU.1, min r (1 - ‖(y : Fin m → ℝ)‖), lt_min hr (by linarith),
      ball_subset_ball' ?_, (prod_mono_right (ball_subset_ball (min_le_left _ _))).trans h⟩
    rw [dist_zero_right]
    linarith [min_le_right r (1 - ‖(y : Fin m → ℝ)‖)]
  obtain ⟨C, ⟨hC, hCc, hCU⟩, -⟩ := (contractible_subset_basis hU hxU).mem_iff.1 (hU.mem_nhds hxU)
  have hlt (S : Set (N m)) : ∀ p ∈ S ×ˢ ball y r, ‖(p.2 : Fin m → ℝ)‖ < 1 :=
    fun p hp ↦ mem_ball_zero_iff.1 (hry hp.2)
  have hopen {S : Set (N m)} (hS : IsOpen S) : IsOpen (Φ m ⁻¹' (Φ m '' (S ×ˢ ball y r))) :=
    (hΦ.preimage_image_eq (hlt S)).symm ▸ hS.prod isOpen_ball
  have hCB : Φ m '' (C ×ˢ ball y r) ⊆ Φ m '' (U ×ˢ ball y r) := image_mono (prod_mono_left hCU)
  have hUW : Φ m '' (U ×ˢ ball y r) ⊆ W := image_subset_iff.2 hUr
  have := hΦ.contractibleSpace_image (C := C) y hr hry
  refine ⟨{z | Nbhd Φ m W (Φ m '' (C ×ˢ ball y r)) z}, ?_, hΦ.contractibleSpace_nbhd hUW
    (fun _ ↦ hΦ.dim_of_mem_image (hlt U)) hW (hopen hU) hCB,
    fun z hz ↦ hWT (hz.mem (hCB.trans hUW))⟩
  have hi : Φ m '' (interior C ×ˢ ball y r) ⊆ Φ m '' (C ×ˢ ball y r) :=
    image_mono (prod_mono_left interior_subset)
  exact Filter.mem_of_superset ((hΦ.isOpen_of_forall_preimage (hΦ.isOpen_preimage_nbhd
    (hi.trans (hCB.trans hUW)) (fun _ ↦ hΦ.dim_of_mem_image (hlt _)) hW
    (hopen isOpen_interior))).mem_nhds (.base ⟨(x, y), ⟨mem_interior_iff_mem_nhds.2 hC,
      mem_ball_self hr⟩, rfl⟩)) fun z hz ↦ hz.mono hi

end IsCellFamily

end TauCeti
