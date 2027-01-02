/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Spheres avoiding a set

Spheres of different radii about a point are disjoint, so a countable set misses spheres of
arbitrarily small positive radius (`Set.Countable.exists_pos_lt_forall_dist_eq_notMem`). And if a
map continuous on a closed ball of a proper space sends no point of the boundary sphere into a
closed set `Z`, then by compactness it sends no point of a thin shell near this sphere into `Z`
(`ContinuousOn.exists_lt_forall_dist_lt`). Together, a disc meeting a closed set countably often
can be shrunk to one that misses it near its boundary circle.

Such radii also give coverings: a countable compact set `K` is covered by finitely many open balls,
centred at points of `K` and as small as desired, whose closed balls are pairwise disjoint
(`Set.Countable.exists_finset_pairwiseDisjoint_closedBall_covering`). The balls are chosen greedily
along an enumeration of `K`, with spheres that miss `K`. A point of `K` that is not in one of the
finitely many open balls chosen so far then has positive distance to their closed balls, and there
is room for a new ball around it. By compactness finitely many steps cover `K`.

## Main results

* `Set.Countable.exists_pos_lt_forall_dist_eq_notMem`: a countable set misses spheres of
  arbitrarily small positive radius about a given point.
* `ContinuousOn.exists_lt_forall_dist_lt`: a map sending no point of the boundary sphere of a
  closed ball into a closed set sends no point of a shell near the sphere into it.
* `Set.Countable.exists_finset_pairwiseDisjoint_closedBall_covering`: a countable compact set is
  covered by finitely many small balls whose closed balls are pairwise disjoint.
-/

public section

open Filter Metric Set Topology

/-- A countable set misses spheres of arbitrarily small positive radius about a given point. -/
theorem Set.Countable.exists_pos_lt_forall_dist_eq_notMem {E : Type*} [PseudoMetricSpace E]
    {C : Set E} (hC : C.Countable) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, R < ε ∧ ∀ z, dist z x = R → z ∉ C := by
  obtain ⟨R, hR, hRC⟩ := ((hC.image (dist · x)).dense_compl ℝ).exists_between hε
  exact ⟨R, hRC.1, hRC.2, fun z hz hzC ↦ hR ⟨z, hzC, hz⟩⟩

/-- If a map continuous on the closed ball of radius `R` about `x` in a proper space sends no
point of the sphere of radius `R` into a closed set `Z`, then for some `ρ < R` it sends no point `z`
of the closed ball with `ρ ≤ dist z x` into `Z`. -/
theorem ContinuousOn.exists_lt_forall_dist_lt {E X : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [TopologicalSpace X] {f : E → X} {x : E} {R : ℝ} (hf : ContinuousOn f (closedBall x R))
    {Z : Set X} (hZ : IsClosed Z) (h : ∀ z, dist z x = R → f z ∉ Z) :
    ∃ ρ < R, ∀ z ∈ closedBall x R, f z ∈ Z → dist z x < ρ := by
  obtain ⟨ρ, hρ, hsub⟩ := exists_lt_subset_ball
    (hf.preimage_isClosed_of_isClosed isClosed_closedBall hZ) fun z hz ↦
      (mem_closedBall.1 hz.1).lt_of_ne fun h' ↦ h z h' hz.2
  exact ⟨ρ, hρ, fun z hz hzZ ↦ hsub ⟨hz, hzZ⟩⟩

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- A finite family of pairs `(x, r)` of points `x ∈ K` and radii `0 < r < R x`, whose closed balls
are disjoint and whose spheres miss `K`. -/
private structure IsDisjointBallFamily (K : Set X) (R : X → ℝ) (F : Finset (X × ℝ)) : Prop where
  mem : ∀ p ∈ F, p.1 ∈ K
  pos : ∀ p ∈ F, 0 < p.2
  lt : ∀ p ∈ F, p.2 < R p.1
  disjoint_sphere : ∀ p ∈ F, Disjoint (sphere p.1 p.2) K
  pairwiseDisjoint : (F : Set (X × ℝ)).PairwiseDisjoint fun p ↦ closedBall p.1 p.2

/-- The greedy step: a family of disjoint balls can be enlarged to cover one more point of `K`. -/
private theorem IsDisjointBallFamily.exists_subset_mem_ball {K : Set X} (hK : K.Countable)
    {R : X → ℝ} (hR : ∀ x ∈ K, 0 < R x) {F : Finset (X × ℝ)} (hF : IsDisjointBallFamily K R F)
    {y : X} (hy : y ∈ K) :
    ∃ F', F ⊆ F' ∧ IsDisjointBallFamily K R F' ∧ ∃ p ∈ F', y ∈ ball p.1 p.2 := by
  classical
  by_cases h : ∃ p ∈ F, y ∈ ball p.1 p.2
  · exact ⟨F, subset_rfl, hF, h⟩
  have hdist (p) (hp : p ∈ F) : p.2 < dist y p.1 :=
    (not_lt.1 fun hlt ↦ h ⟨p, hp, hlt⟩).lt_of_ne fun he ↦
      disjoint_left.1 (hF.disjoint_sphere p hp) (mem_sphere.2 he.symm) hy
  -- Small radii leave the other closed balls alone, and most of them give spheres missing `K`.
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < R y ∧ ∀ p ∈ F, r < dist y p.1 - p.2 :=
    nhdsWithin_le_nhds ((gt_mem_nhds (hR y hy)).and ((Finset.eventually_all F).2 fun p hp ↦
      gt_mem_nhds (sub_pos.2 (hdist p hp))))
  obtain ⟨δ, hδ, hδF⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  obtain ⟨r, hr0, hrδ, hr⟩ := hK.exists_pos_lt_forall_dist_eq_notMem y hδ
  obtain ⟨hrR, hrF⟩ := hδF ⟨hr0, hrδ⟩
  refine ⟨insert (y, r) F, Finset.subset_insert _ _, ⟨?_, ?_, ?_, ?_, ?_⟩, (y, r),
    Finset.mem_insert_self _ _, mem_ball_self hr0⟩
  · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hy, hF.mem⟩
  · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hr0, hF.pos⟩
  · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hrR, hF.lt⟩
  · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨disjoint_left.2 fun x hx ↦
      hr x (mem_sphere.1 hx), hF.disjoint_sphere⟩
  · rw [Finset.coe_insert]
    exact hF.pairwiseDisjoint.insert fun p hp _ ↦
      closedBall_disjoint_closedBall (by linarith [hrF p hp])

/-- **Countable compact sets are covered by finitely many small disjoint balls.** Let `K` be a
countable compact set in a pseudometric space, and let `R x > 0` for `x ∈ K`. Then there are
finitely many points `x` of `K` and radii `0 < r x < R x` such that the closed balls
`closedBall x (r x)` are disjoint and the open balls `ball x (r x)` cover `K`. -/
theorem _root_.Set.Countable.exists_finset_pairwiseDisjoint_closedBall_covering {K : Set X}
    (hK : K.Countable) (hKc : IsCompact K) {R : X → ℝ} (hR : ∀ x ∈ K, 0 < R x) :
    ∃ (t : Finset X) (r : X → ℝ), ↑t ⊆ K ∧ (∀ x ∈ t, 0 < r x ∧ r x < R x) ∧
      ((t : Set X).PairwiseDisjoint fun x ↦ closedBall x (r x)) ∧ K ⊆ ⋃ x ∈ t, ball x (r x) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, 0, by simp⟩
  obtain ⟨y, rfl⟩ := hK.exists_eq_range hne
  have step (F : {F // IsDisjointBallFamily (range y) R F}) (n : ℕ) :
      ∃ F' : {F // IsDisjointBallFamily (range y) R F},
        F.val ⊆ F'.val ∧ ∃ p ∈ F'.val, y n ∈ ball p.1 p.2 :=
    have ⟨F', h, hF', hp⟩ := F.property.exists_subset_mem_ball hK hR (mem_range_self n)
    ⟨⟨F', hF'⟩, h, hp⟩
  choose next hsub hnext using step
  let F : ℕ → {F // IsDisjointBallFamily (range y) R F} :=
    Nat.rec ⟨∅, by constructor <;> simp⟩ fun n F ↦ next F n
  have hmono : Monotone fun n ↦ (F n).val := monotone_nat_of_le_succ fun n ↦ hsub (F n) n
  -- By compactness, one of the families covers `K`.
  obtain ⟨n, hn⟩ := hKc.elim_directed_cover (fun n ↦ ⋃ p ∈ (F n).val, ball p.1 p.2)
    (fun n ↦ isOpen_biUnion fun _ _ ↦ isOpen_ball)
    (range_subset_iff.2 fun n ↦ mem_iUnion.2 ⟨n + 1, by simpa using hnext (F n) n⟩)
    (directed_of_isDirected_le fun _ _ h ↦ biUnion_subset_biUnion_left (hmono h))
  have hF := (F n).property
  have hinj {p q : X × ℝ} (hp : p ∈ (F n).val) (hq : q ∈ (F n).val) (h : p.1 = q.1) : p = q :=
    hF.pairwiseDisjoint.elim_set hp hq p.1 (mem_closedBall_self (hF.pos p hp).le)
      (h ▸ mem_closedBall_self (hF.pos q hq).le)
  have hr (x) (hx : x ∈ (F n).val.image Prod.fst) : ∃ ρ, (x, ρ) ∈ (F n).val := by simpa using hx
  choose! r hr using hr
  have hr' (p) (hp : p ∈ (F n).val) : r p.1 = p.2 :=
    congrArg Prod.snd (hinj (hr _ (Finset.mem_image_of_mem _ hp)) hp rfl)
  refine ⟨(F n).val.image Prod.fst, r, fun x hx ↦ hF.mem _ (hr x hx),
    fun x hx ↦ ⟨hF.pos _ (hr x hx), hF.lt _ (hr x hx)⟩, fun x hx x' hx' hxx' ↦
      hF.pairwiseDisjoint (hr x hx) (hr x' hx') fun h ↦ hxx' (congrArg Prod.fst h), ?_⟩
  refine hn.trans (iUnion₂_subset fun p hp ↦ ?_)
  rw [← hr' p hp]
  exact subset_biUnion_of_mem (u := fun x ↦ ball x (r x)) (Finset.mem_image_of_mem _ hp)

end TauCeti
