/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact
import TauCeti.Algebra.Group.Subgroup.Pointwise
public import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Monoid
import TauCeti.Topology.Frontier

/-!
# First exit from a neighborhood of the identity coset

Let `q` take values in a metric space. Suppose `q` is constant on left cosets of `U`
and `q x = q 1` only for `x ∈ U`. Let `W * U` be a neighborhood of the identity.
For compact `K`, continuity of `q` on `K` gives a uniform positive lower bound on
`dist (q 1) (q z)` for `z ∈ K * U` outside `W * U`.

Now suppose `W` is compact. Let `g i` tend to the identity and let `B` be a compact
subset of `U`. The first exit is the least length `n` for which some word `u ∈ B ^ n`
satisfies `u.val * g i ∉ W * U`. If such words eventually exist, the last length
before exit tends to infinity. Continuity of `q` on `(Subtype.val '' B) * W` gives
a uniform positive lower bound on `dist (q 1) (q (u.val * g i))` at the first exit.

If `W * U` is closed, continuity on `W` gives a uniform bound on the frontier.
Each preconnected set that meets both `W * U` and its complement meets this frontier.
A continuous map that separates left cosets gives the required closedness.

In rescaling arguments for unipotent actions, these bounds help show that a limit map
is nonconstant modulo `U`. See Margulis and Tomanov, *Invariant measures for actions
of unipotent groups over local fields on homogeneous spaces*, Invent. Math.
116 (1994), Basic Lemma 7.5, pp. 372–376.
-/

public section

open Set Filter
open scoped Pointwise Topology

namespace ContinuousOn

private theorem coset_exit_hypotheses {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [T2Space Y] {U : Subgroup G} {W : Set G} {q : G → Y}
    (hq : Continuous q) (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) (hw : IsCompact W) :
    (∀ x, q 1 = q x → x ∈ U) ∧ (∀ x u, u ∈ U → q x = q (x * u)) ∧
      IsClosed (W * (U : Set G)) := by
  have hone (x : G) (hx : q 1 = q x) : x ∈ U := by
    simpa only [inv_one, one_mul] using (hsep 1 x).mp hx
  have hinv (x u : G) (hu : u ∈ U) : q x = q (x * u) :=
    (hsep x (x * u)).mpr (by simpa only [inv_mul_cancel_left] using hu)
  exact ⟨hone, hinv, hq.isClosed_mul_subgroup_of_isCompact hsep hw⟩

variable {G Y : Type*} [Group G] [TopologicalSpace G] [MetricSpace Y]
  {U : Subgroup G} {W : Set G} {q : G → Y}

section RightTranslations

variable [ContinuousConstSMul Gᵐᵒᵖ G]

/-- Let `K` be compact and let `W * U` be a neighborhood of the identity.
Suppose `q` is continuous on `K`, is constant on left cosets of `U` and has
`q x = q 1` only for `x ∈ U`. Then `dist (q 1) (q z)` has a uniform positive
lower bound for `z ∈ K * U` outside `W * U`. -/
theorem exists_pos_le_dist_of_notMem_mul {K : Set G} (hq : ContinuousOn q K)
    (hone : ∀ x, q 1 = q x → x ∈ U) (hinv : ∀ x u, u ∈ U → q x = q (x * u))
    (hk : IsCompact K) (hw : W * (U : Set G) ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K * (U : Set G), z ∉ W * (U : Set G) →
      δ ≤ dist (q 1) (q z) := by
  let L := K \ interior (W * (U : Set G))
  have hl : IsCompact L := hk.diff isOpen_interior
  have hpos (y : G) (hy : y ∈ L) : 0 < dist (q 1) (q y) := by
    apply dist_pos.mpr
    intro he
    apply hy.2
    rw [mem_interior_iff_mem_nhds]
    simpa only [mul_assoc, Subgroup.subgroup_mul_singleton (hone y he)] using
      mul_singleton_mem_nhds_of_nhds_one y hw
  have hL : ContinuousOn q L := hq.mono Set.sdiff_subset
  obtain ⟨δ, hd, hs⟩ := hl.exists_forall_le' (a := 0) (f := fun y ↦ dist (q 1) (q y))
    (fun y hy ↦ tendsto_const_nhds.dist (hL y hy)) hpos
  refine ⟨δ, hd, ?_⟩
  rintro _ ⟨w, hK, v, hv, rfl⟩ he
  have hm : w ∈ L :=
    ⟨hK, fun h ↦ he ((TauCeti.mul_mem_mul_subgroup_iff hv).mpr (interior_subset h))⟩
  rw [← hinv w v hv]
  exact hs w hm

/-- Let `W` be compact and let `W * U` be a closed neighborhood of the identity.
Suppose `q` is continuous on `W`, is constant on left cosets of `U` and has
`q x = q 1` only for `x ∈ U`. Then there is a `δ > 0` such that
`δ ≤ dist (q 1) (q z)` for every `z` on the frontier of `W * U`. -/
theorem exists_pos_le_dist_of_mem_frontier_mul (hq : ContinuousOn q W)
    (hone : ∀ x, q 1 = q x → x ∈ U) (hinv : ∀ x u, u ∈ U → q x = q (x * u))
    (hw : IsCompact W) (h1 : W * (U : Set G) ∈ 𝓝 1) (hs : IsClosed (W * (U : Set G))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ frontier (W * (U : Set G)), δ ≤ dist (q 1) (q z) := by
  obtain ⟨δ, hd, he⟩ := hq.exists_pos_le_dist_of_notMem_mul hone hinv hw
    (W := interior (W * (U : Set G)))
    (mem_of_superset (interior_mem_nhds.mpr h1) (subset_mul_left _ U.one_mem))
  refine ⟨δ, hd, fun z hz ↦ he z (hs.frontier_subset hz) fun h ↦ hz.2 ?_⟩
  simpa only [mul_assoc, coe_mul_coe] using subset_interior_mul_left h

/-- Let `W` be compact and let `W * U` be a closed neighborhood of the identity.
Suppose `q` is continuous on `W`, is constant on left cosets of `U` and has
`q x = q 1` only for `x ∈ U`. Then there is a `δ > 0` such that every preconnected set that
meets both `W * U` and its complement contains a point `z` with `δ ≤ dist (q 1) (q z)`. -/
theorem exists_pos_le_dist_of_isPreconnected (hq : ContinuousOn q W)
    (hone : ∀ x, q 1 = q x → x ∈ U) (hinv : ∀ x u, u ∈ U → q x = q (x * u))
    (hw : IsCompact W) (h1 : W * (U : Set G) ∈ 𝓝 1) (hs : IsClosed (W * (U : Set G))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : Set G, IsPreconnected C → (C ∩ (W * (U : Set G))).Nonempty →
      ¬ C ⊆ W * (U : Set G) → ∃ z ∈ C, δ ≤ dist (q 1) (q z) := by
  obtain ⟨δ, hd, he⟩ := hq.exists_pos_le_dist_of_mem_frontier_mul hone hinv hw h1 hs
  exact ⟨δ, hd, fun _ hc hm hx ↦
    (hc.inter_frontier_nonempty hm (not_subset.mp hx)).imp fun z hz ↦ ⟨hz.1, he z hz.2⟩⟩

/-- Let `W` be compact and let `W * U` be a neighborhood of the identity.
Suppose `q` is continuous and separates left cosets of `U`. Then there is a `δ > 0` such that
`δ ≤ dist (q 1) (q z)` for every `z` on the frontier of `W * U`. -/
theorem _root_.Continuous.exists_pos_le_dist_of_mem_frontier_mul (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) (hw : IsCompact W)
    (h1 : W * (U : Set G) ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ frontier (W * (U : Set G)), δ ≤ dist (q 1) (q z) := by
  obtain ⟨hone, hinv, hs⟩ := coset_exit_hypotheses hq hsep hw
  exact hq.continuousOn.exists_pos_le_dist_of_mem_frontier_mul hone hinv hw h1 hs

/-- Let `W` be compact and let `W * U` be a neighborhood of the identity.
Suppose `q` is continuous and separates left cosets of `U`.
Then there is a `δ > 0` such that every preconnected set that
meets both `W * U` and its complement contains a point `z` with `δ ≤ dist (q 1) (q z)`. -/
theorem _root_.Continuous.exists_pos_le_dist_of_isPreconnected (hq : Continuous q)
    (hsep : ∀ x y : G, q x = q y ↔ x⁻¹ * y ∈ U) (hw : IsCompact W)
    (h1 : W * (U : Set G) ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : Set G, IsPreconnected C → (C ∩ (W * (U : Set G))).Nonempty →
      ¬ C ⊆ W * (U : Set G) → ∃ z ∈ C, δ ≤ dist (q 1) (q z) := by
  obtain ⟨hone, hinv, hs⟩ := coset_exit_hypotheses hq hsep hw
  exact hq.continuousOn.exists_pos_le_dist_of_isPreconnected hone hinv hw h1 hs

end RightTranslations

variable [ContinuousMul G] {ι : Type*} {l : Filter ι} {g : ι → G}

/-- Let `W` be compact and let `W * U` be a neighborhood of the identity.
Suppose `q` is constant on left cosets of `U` and `q x = q 1` only for `x ∈ U`.
Let `B` be a compact subset of `U` and suppose `q` is continuous on `(Subtype.val '' B) * W`.
Suppose `g i` tends to the identity and eventually some word in `B` moves `g i`
outside `W * U`. The last length before the first exit tends to infinity.
At the next length, some word `u` satisfies `u.val * g i ∉ W * U`, and the distance
from `q (u.val * g i)` to `q 1` has a uniform positive lower bound.
The set `B` need not contain the identity. -/
theorem exists_tendsto_atTop_and_le_dist_of_eventually_notMem_mul {B : Set U}
    (hq : ContinuousOn q ((Subtype.val '' B) * W))
    (hone : ∀ x, q 1 = q x → x ∈ U) (hinv : ∀ x u, u ∈ U → q x = q (x * u))
    (hb : IsCompact B) (hw : IsCompact W) (hw1 : W * (U : Set G) ∈ 𝓝 1)
    (hg : Tendsto g l (𝓝 1))
    (he : ∀ᶠ i in l, ∃ n : ℕ, ∃ u ∈ B ^ n, u.val * g i ∉ W * (U : Set G)) :
    ∃ (T : ι → ℕ) (δ : ℝ), Tendsto T l atTop ∧ 0 < δ ∧ ∀ᶠ i in l,
      (∀ n ≤ T i, ∀ u ∈ B ^ n, u.val * g i ∈ W * (U : Set G)) ∧
      ∃ u ∈ B ^ (T i + 1), u.val * g i ∉ W * (U : Set G) ∧
        δ ≤ dist (q 1) (q (u.val * g i)) := by
  let E (i : ι) (n : ℕ) := ∃ u ∈ B ^ n, u.val * g i ∉ W * (U : Set G)
  let N (i : ι) := sInf {n | E i n}
  have hmin : ∀ᶠ i in l, IsLeast {n | E i n} (N i) :=
    he.mono fun i hi ↦ isLeast_csInf (s := {n | E i n}) hi
  have hn : Tendsto N l atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    have hs : ∀ᶠ i in l, ∀ j ∈ Iio n, ¬ E i j := by
      refine (eventually_all_finite (finite_Iio n)).mpr fun j _ ↦ ?_
      filter_upwards [hg.eventually_mul_mem_mul_of_isCompact hw1
        ((hb.pow j).image continuous_subtypeVal) (Subtype.coe_image_subset (U : Set G) _)] with i hi
      rintro ⟨u, hu, hx⟩
      apply hx
      simpa only [mul_assoc, coe_mul_coe] using hi u.val (mem_image_of_mem _ hu)
    filter_upwards [hmin, hs] with i hi hi'
    exact le_of_not_gt fun h ↦ hi' _ h hi.1
  obtain ⟨δ, hd, hdist⟩ := hq.exists_pos_le_dist_of_notMem_mul hone hinv
    ((hb.image continuous_subtypeVal).mul hw) hw1
  let T := fun i ↦ N i - 1
  have ht : Tendsto T l atTop := (tendsto_sub_atTop_nat 1).comp hn
  refine ⟨T, δ, ht, hd, ?_⟩
  filter_upwards [hmin, hn.eventually (eventually_gt_atTop 0)] with i hi hi'
  have hN : N i = T i + 1 := by dsimp [T]; omega
  have hlow (n) (hn : n ≤ T i) (u : U) (hu : u ∈ B ^ n) : u.val * g i ∈ W * (U : Set G) := by
    by_contra hx
    have hlt : n < N i := by omega
    exact hlt.not_ge (hi.2 ⟨u, hu, hx⟩)
  obtain ⟨u, hu, hx⟩ := hi.1
  rw [hN] at hu
  refine ⟨hlow, u, hu, hx, hdist _ ?_ hx⟩
  rw [pow_succ'] at hu
  obtain ⟨v, hv, w, hw', rfl⟩ := hu
  rw [Subgroup.coe_mul, mul_assoc, mul_assoc]
  exact mul_mem_mul (mem_image_of_mem _ hv) (hlow _ le_rfl _ hw')

end ContinuousOn
