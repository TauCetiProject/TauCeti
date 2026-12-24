/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Connected.Basic
import TauCeti.Topology.Algebra.Monoid

/-!
# First exit from a neighborhood of the identity coset

Let `q` be a continuous map whose fibers are the left cosets of `U`.
A compact set of representatives `W` contains a neighborhood of the identity.
For words in a compact set of generators, the first exit from `W * U` has
a uniform positive distance from `q 1` in the target of `q`.
A preconnected set that meets both `W * U` and its complement has a similar bound.

These bounds give a nonconstant limit in the rescaling argument for
unipotent actions. See Margulis and Tomanov, *Invariant measures for actions
of unipotent groups over local fields on homogeneous spaces*, Invent. Math.
116 (1994), Basic Lemma 7.5, pp. 372–376.
-/

public section

open Set Filter
open scoped Pointwise Topology

namespace Subgroup

variable {G Y ι : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {U : Subgroup G} {W : Set G} {l : Filter ι} {g : ι → G}

/-- Small right perturbations of a compact subset of a subgroup eventually
lie in any given identity neighborhood times the subgroup. -/
theorem eventually_mul_mem_mul_of_isCompact (hg : Tendsto g l (𝓝 1)) (hw : W ∈ 𝓝 1)
    {K : Set U} (hk : IsCompact K) :
    ∀ᶠ i in l, ∀ u ∈ K, u.val * g i ∈ W * (U : Set G) := by
  let V := interior W * (U : Set G)
  have ho : IsOpen V := isOpen_interior.mul_right
  have hc : Continuous (fun p : U × G ↦ p.1.val * p.2) := by fun_prop
  have hs : K ×ˢ ({1} : Set G) ⊆ (fun p : U × G ↦ p.1.val * p.2) ⁻¹' V := by
    rintro ⟨u, y⟩ ⟨_, rfl : y = 1⟩
    exact ⟨1, mem_interior_iff_mem_nhds.mpr hw, u.val, u.property, by simp⟩
  obtain ⟨S, T, _, ht, hs, h1, h⟩ :=
    generalized_tube_lemma hk isCompact_singleton (ho.preimage hc) hs
  filter_upwards [hg.eventually (ht.mem_nhds (h1 (mem_singleton 1)))] with i hi
  exact fun u hu ↦ mul_subset_mul interior_subset Subset.rfl (h (show (u, g i) ∈ S ×ˢ T from
    ⟨hs hu, hi⟩))

variable [MetricSpace Y] {q : G → Y}

/-- Among cosets with a representative in `K`, those without a representative
in `W` stay a positive distance from the identity coset. -/
theorem exists_pos_le_dist_of_notMem_mul (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) {K : Set G} (hk : IsCompact K)
    (hw : W ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K * (U : Set G), z ∉ W * (U : Set G) →
      δ ≤ dist (q 1) (q z) := by
  let L := K \ (interior W * (U : Set G))
  have hl : IsCompact L := hk.diff isOpen_interior.mul_right
  have h : q 1 ∉ q '' L := by
    rintro ⟨y, hy, he⟩
    have hyU : y ∈ U := by simpa using (hsep 1 y).mp he.symm
    exact hy.2 ⟨1, mem_interior_iff_mem_nhds.mpr hw, y, hyU, one_mul _⟩
  obtain ⟨δ, hd, hs⟩ := Metric.mem_nhds_iff.mp ((hl.image hq).isClosed.isOpen_compl.mem_nhds h)
  refine ⟨δ, hd, ?_⟩
  rintro _ ⟨w, hK, v, hv, rfl⟩ he
  have hm : w ∈ L := by
    refine ⟨hK, ?_⟩
    rintro ⟨a, ha, b, hb, hab⟩
    exact he ⟨a, interior_subset ha, b * v, U.mul_mem hb hv,
      (mul_assoc a b v).symm.trans (congrArg (· * v) hab)⟩
  have hv' : q w = q (w * v) := (hsep _ _).mpr (by rw [inv_mul_cancel_left]; exact hv)
  rw [← hv', dist_comm]
  exact le_of_not_gt fun hdist ↦ hs (Metric.mem_ball.mpr hdist) (mem_image_of_mem _ hm)

/-- A preconnected set that meets both the union of cosets `W * U` and its
complement contains a point a fixed positive distance from the identity coset. -/
theorem exists_pos_le_dist_of_isPreconnected (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) (hw : IsCompact W) (h1 : W ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : Set G, IsPreconnected C → (C ∩ (W * (U : Set G))).Nonempty →
      ¬ C ⊆ W * (U : Set G) → ∃ z ∈ C, δ ≤ dist (q 1) (q z) := by
  obtain ⟨δ, hd, he⟩ := exists_pos_le_dist_of_notMem_mul hq hsep hw
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr h1))
  have hs : IsClosed (W * (U : Set G)) := by
    have heq : W * (U : Set G) = q ⁻¹' (q '' W) := by
      ext x
      constructor
      · rintro ⟨w, hw', u, hu, rfl⟩
        exact ⟨w, hw', (hsep _ _).mpr (by rw [inv_mul_cancel_left]; exact hu)⟩
      · rintro ⟨w, hw', h⟩
        exact ⟨w, hw', _, (hsep _ _).mp h, mul_inv_cancel_left _ _⟩
    rw [heq]
    exact (hw.image hq).isClosed.preimage hq
  refine ⟨δ, hd, ?_⟩
  rintro C hc ⟨a, ha, ha'⟩ hC
  by_contra! h
  have hin {z : G} (hz : z ∈ C) (hz' : z ∈ W * (U : Set G)) :
      z ∈ interior W * (U : Set G) := by
    by_contra hbad
    exact (h z hz).not_ge (he z hz' hbad)
  have hle := mul_subset_mul (interior_subset (s := W)) (Subset.refl (U : Set G))
  apply hC
  exact (hc.subset_of_closure_inter_subset isOpen_interior.mul_right
    ⟨a, ha, hin ha ha'⟩ fun _ hy ↦ hin hy.2 (closure_minimal hle hs hy.1)).trans hle

/-- Suppose `g` tends to the identity and a word in the compact set `B` eventually
moves each `g i` outside `W * U`. The last length before the first exit tends to
infinity. At the next length some word moves `g i` a uniform positive distance from
the identity coset. The set `B` need not contain the identity. -/
theorem exists_coset_exit_scale (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) {B : Set U} (hb : IsCompact B)
    (hw : IsCompact W) (hw1 : W ∈ 𝓝 1) (hg : Tendsto g l (𝓝 1))
    (he : ∀ᶠ i in l, ∃ n : ℕ, ∃ u ∈ B ^ n, u.val * g i ∉ W * (U : Set G)) :
    ∃ (T : ι → ℕ) (δ : ℝ), Tendsto T l atTop ∧ 0 < δ ∧ ∀ᶠ i in l,
      (∀ n ≤ T i, ∀ u ∈ B ^ n, u.val * g i ∈ W * (U : Set G)) ∧
      ∃ u ∈ B ^ (T i + 1), δ ≤ dist (q 1) (q (u.val * g i)) := by
  classical
  let E (i : ι) (n : ℕ) := ∃ u ∈ B ^ n, u.val * g i ∉ W * (U : Set G)
  let N (i : ι) := if h : ∃ n, E i n then Nat.find h else 0
  have hmin : ∀ᶠ i in l, E i (N i) ∧ ∀ n < N i, ¬ E i n := by
    filter_upwards [he] with i hi
    have h : ∃ n, E i n := hi
    simp only [N, dite_eq_left h]
    exact ⟨Nat.find_spec h, fun _ hn ↦ Nat.find_min h hn⟩
  have hn : Tendsto N l atTop := by
    let : ContinuousMul U := U.toSubmonoid.continuousMul
    refine tendsto_atTop.2 fun n ↦ ?_
    have hs : ∀ᶠ i in l, ∀ j ∈ Iio n, ¬ E i j := by
      refine (eventually_all_finite (finite_Iio n)).mpr fun j _ ↦ ?_
      filter_upwards [eventually_mul_mem_mul_of_isCompact hg hw1 (hb.pow j)] with i hi
      rintro ⟨u, hu, hx⟩
      exact hx (hi u hu)
    filter_upwards [hmin, hs] with i hi hi'
    exact le_of_not_gt fun h ↦ hi' _ h hi.1
  obtain ⟨δ, hd, hdist⟩ := exists_pos_le_dist_of_notMem_mul hq hsep
    ((hb.image continuous_subtypeVal).mul hw) hw1
  let T := fun i ↦ N i - 1
  have ht : Tendsto T l atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (n + 1))] with i hi
    exact Nat.le_sub_one_of_lt hi
  refine ⟨T, δ, ht, hd, ?_⟩
  filter_upwards [hmin, hn.eventually (eventually_gt_atTop 0)] with i hi hi'
  have hN : N i = T i + 1 := by dsimp [T]; omega
  have hlow (n) (hn : n ≤ T i) (u : U) (hu : u ∈ B ^ n) : u.val * g i ∈ W * (U : Set G) := by
    by_contra hx
    exact hi.2 n (by omega) ⟨u, hu, hx⟩
  obtain ⟨u, hu, hx⟩ := hi.1
  rw [hN] at hu
  refine ⟨hlow, u, hu, hdist _ ?_ hx⟩
  rw [pow_succ'] at hu
  obtain ⟨v, hv, w, hw', rfl⟩ := hu
  rw [Subgroup.coe_mul, mul_assoc, mul_assoc]
  exact mul_mem_mul (mem_image_of_mem _ hv) (hlow _ le_rfl _ hw')

end Subgroup
