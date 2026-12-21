/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Topology.Algebra.GroupAction.PrincipalPoints

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.Connected.Basic

/-!
# Linear actions of compact groups: fixed vectors and principal orbits

Let a compact group `K` act continuously and linearly on a finite-dimensional real vector space
`V`, and let `F` be the subspace of vectors fixed by `K`, the invariants of
`Representation.ofDistribMulAction ℝ K V`. This file collects the facts about `F` and the orbit
space of `V` that the slice induction of the principal orbit type theorem uses.

* **Fixed hyperplanes.** If `F` is the kernel of a linear form `f`, then `K` exchanges the two
  sides of `F`: for `f w = 1` some `k` has `f (k • w) < 0`
  (`TauCeti.exists_apply_smul_neg_of_ker_eq_invariants`). Otherwise `k ↦ f (k • w)` would be a
  bounded nonnegative multiplicative function on `K`, hence identically `1`, and `w` would be fixed.
* **Non-fixed vectors of a ball.** If `F ≠ V`, the orbits of the vectors of an open ball about `0`
  which are not fixed form a preconnected subset of the orbit space
  (`TauCeti.isPreconnected_image_ball_sdiff_invariants`): in codimension at least two the ball with
  `F` removed is connected (`Submodule.isPathConnected_ball_zero_sdiff_of_one_lt_codim`), and in
  codimension one its two halves are exchanged by the previous point.
* **Principal vectors.** If `F ≠ V`, no principal point of the action is fixed
  (`TauCeti.notMem_invariants_of_mem_principalPoints`), so the principal orbits through a ball are
  preconnected as soon as they are so locally near every non-fixed vector
  (`TauCeti.isPreconnected_image_ball_inter_principalPoints`).

## Main results

* `TauCeti.mem_invariants_ofDistribMulAction_iff`,
  `TauCeti.stabilizer_eq_top_iff_mem_invariants_ofDistribMulAction`: the invariants of a
  distributive action are the vectors fixed by every element, equivalently with full stabilizer.
* `TauCeti.exists_apply_smul_neg_of_ker_eq_invariants`: a compact group whose fixed vectors form a
  hyperplane exchanges the two sides of that hyperplane.
* `TauCeti.isPreconnected_image_ball_sdiff_invariants`: for a linear action of a compact group, the
  orbits of the vectors of a ball that are not fixed form a preconnected set.
* `TauCeti.notMem_invariants_of_mem_principalPoints`: principal vectors are not fixed, unless every
  vector is.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter IV, § 3 (the principal orbit theorem, by induction through slices).
-/

public section

open Filter Metric Set Topology MulAction TauCeti.MulAction

namespace TauCeti

/-! ### Invariants of a distributive action -/

section Invariants

variable {k G A : Type*} [CommRing k] [Group G] [AddCommGroup A] [Module k A]
  [DistribMulAction G A] [SMulCommClass G k A]

/-- A vector is invariant under the representation `Representation.ofDistribMulAction k G A`
exactly when every element of `G` fixes it. -/
theorem mem_invariants_ofDistribMulAction_iff {v : A} :
    v ∈ (Representation.ofDistribMulAction k G A).invariants ↔ ∀ g : G, g • v = v :=
  Iff.rfl

/-- A vector is invariant under the representation `Representation.ofDistribMulAction k G A`
exactly when its stabilizer is all of `G`. -/
theorem stabilizer_eq_top_iff_mem_invariants_ofDistribMulAction {v : A} :
    stabilizer G v = ⊤ ↔ v ∈ (Representation.ofDistribMulAction k G A).invariants := by
  rw [mem_invariants_ofDistribMulAction_iff, Subgroup.eq_top_iff']
  exact forall_congr' fun _ ↦ mem_stabilizer_iff

end Invariants

/-! ### Linear actions of compact groups -/

section Linear

variable {K V : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContinuousSMul K V]

omit [FiniteDimensional ℝ V] [SMulCommClass K ℝ V] in
/-- An element `k` of a compact group acting continuously on a normed space by additive maps, which
moves `w` by a vector `k • w - w` that it fixes, also fixes `w`: its iterates
`k ^ n • w = w + n • (k • w - w)` stay in the bounded orbit of `w`. -/
theorem smul_eq_self_of_smul_sub_eq (k : K) (w : V) (h : k • (k • w - w) = k • w - w) :
    k • w = w := by
  obtain ⟨C, hC⟩ := (isCompact_range (by fun_prop : Continuous fun k : K ↦ k • w)).isBounded
    |>.exists_norm_le
  set a := k • w - w with ha
  have hpow (n : ℕ) : (k ^ n) • w = w + n • a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, smul_add, smul_comm, h, succ_nsmul, ha]; abel
  by_contra hne
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 (by rwa [ha, sub_ne_zero])
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + ‖w‖) / ‖a‖)
  have hle : n * ‖a‖ ≤ C + ‖w‖ := by
    have := norm_sub_le (w + n • a) w
    rw [add_sub_cancel_left, ← hpow, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_natCast] at this
    linarith [hC _ ⟨k ^ n, rfl⟩]
  rw [div_lt_iff₀ ha0] at hn
  linarith

/-- **A compact group cannot preserve the sides of a fixed hyperplane.** Let a compact group `K`
act continuously and linearly on a finite-dimensional real vector space `V`, and let `f` be a
linear form whose kernel is the space of fixed vectors. Then for every `w` with `f w = 1` some
element `k` moves `w` to the other side of the kernel: `f (k • w) < 0`. -/
theorem exists_apply_smul_neg_of_ker_eq_invariants {f : V →ₗ[ℝ] ℝ}
    (hf : LinearMap.ker f = (Representation.ofDistribMulAction ℝ K V).invariants) {w : V}
    (hw : f w = 1) : ∃ k : K, f (k • w) < 0 := by
  by_contra! hpos
  have hfix (k : K) {v : V} (hv : v ∈ LinearMap.ker f) : k • v = v :=
    mem_invariants_ofDistribMulAction_iff.1 (hf ▸ hv) k
  -- `f (k • v) = f (k • w) * f v`, since `v - f v • w` is fixed.
  have hmul (k : K) (v : V) : f (k • v) = f (k • w) * f v := by
    have hk := hfix k (v := v - f v • w) (by simp [hw])
    rw [smul_sub, smul_comm k (f v) w, sub_eq_iff_eq_add] at hk
    rw [hk, map_add, map_sub, map_smul, map_smul, hw, smul_eq_mul, smul_eq_mul]
    ring
  -- The orbit of `w` is bounded, so are the values `f (k • w)`.
  obtain ⟨C', hC'⟩ := (isCompact_range (by fun_prop : Continuous fun k : K ↦ k • w)).isBounded
    |>.exists_norm_le
  have horbit (k : K) : ‖k • w‖ ≤ C' := hC' _ ⟨k, rfl⟩
  set C := ‖LinearMap.toContinuousLinearMap f‖ * C'
  have hbound (k : K) : f (k • w) ≤ C :=
    (le_abs_self _).trans <| ((LinearMap.toContinuousLinearMap f).le_opNorm _).trans <|
      mul_le_mul_of_nonneg_left (horbit k) (norm_nonneg _)
  -- `f (k • w) ≤ 1`, as its powers `f (k ^ n • w)` are bounded.
  have hle (k : K) : f (k • w) ≤ 1 := by
    by_contra! h
    have hpow (n : ℕ) : f ((k ^ n) • w) = f (k • w) ^ n := by
      induction n with
      | zero => simp [hw]
      | succ n ih => rw [pow_succ', mul_smul, hmul, ih, pow_succ', mul_comm (f (k • w))]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    exact (hbound (k ^ n)).not_gt (hpow n ▸ hn)
  -- Hence `f (k • w) = 1`, as `f (k • w) * f (k⁻¹ • w) = 1`.
  have hone (k : K) : f (k • w) = 1 := by
    have h := hmul k (k⁻¹ • w)
    rw [smul_inv_smul, hw] at h
    nlinarith [hle k, hle k⁻¹, hpos k, hpos k⁻¹]
  -- So `k` moves `w` by a fixed vector, and then fixes `w`.
  have hfixw (k : K) : k • w = w := smul_eq_self_of_smul_sub_eq k w (hfix k (by simp [hone k, hw]))
  have hwker : w ∈ LinearMap.ker f := hf ▸ mem_invariants_ofDistribMulAction_iff.2 hfixw
  simp [LinearMap.mem_ker.1 hwker] at hw

/-- **The non-fixed vectors of a ball have preconnected orbit space.** Let a compact group `K` act
continuously and linearly on a finite-dimensional real vector space `V`, not fixing every vector.
Then the orbits of the vectors of an open ball about `0` which are not fixed by `K`
form a preconnected subset of the orbit space. When the fixed vectors have codimension at least two,
the ball with them removed is already connected; in codimension one it has two halves, and some
element of `K` exchanges them (`TauCeti.exists_apply_smul_neg_of_ker_eq_invariants`). -/
theorem isPreconnected_image_ball_sdiff_invariants
    (hF : (Representation.ofDistribMulAction ℝ K V).invariants ≠ ⊤) (ε : ℝ) :
    IsPreconnected (Quotient.mk (orbitRel K V) ''
      (ball (0 : V) ε \ (Representation.ofDistribMulAction ℝ K V).invariants)) := by
  set F := (Representation.ofDistribMulAction ℝ K V).invariants
  rcases le_or_gt ε 0 with hε | hε
  · simp [ball_eq_empty.2 hε, isPreconnected_empty]
  rcases Nat.lt_or_ge 1 (Module.finrank ℝ (V ⧸ F)) with h | h
  · refine (F.isPathConnected_ball_zero_sdiff_of_one_lt_codim ?_ hε).isConnected.isPreconnected
      |>.image _ continuous_quot_mk.continuousOn
    rw [← Module.finrank_eq_rank]
    exact_mod_cast h
  -- In codimension one, `F` is the kernel of a linear form `f`.
  have : Nontrivial (V ⧸ F) := Submodule.Quotient.nontrivial_iff.2 hF
  have h1 : Module.finrank ℝ (V ⧸ F) = 1 := le_antisymm h Module.finrank_pos
  let e : (V ⧸ F) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simp [h1])
  set f : V →ₗ[ℝ] ℝ := e.toLinearMap ∘ₗ F.mkQ
  have hker : LinearMap.ker f = F := by
    rw [LinearMap.ker_comp, e.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  obtain ⟨w, hw⟩ := F.mkQ_surjective (e.symm 1)
  have hfw : f w = 1 := by simp [f, hw]
  obtain ⟨k, hk⟩ := exists_apply_smul_neg_of_ker_eq_invariants hker hfw
  -- The ball without `F` is the union of its two convex halves `0 < f` and `f < 0`.
  have hsplit : ball (0 : V) ε \ F =
      (ball 0 ε ∩ {v | 0 < f v}) ∪ (ball 0 ε ∩ {v | f v < 0}) := by
    ext v
    have hv : v ∈ F ↔ f v = 0 := by rw [← hker, LinearMap.mem_ker]
    simp only [Set.mem_sdiff, SetLike.mem_coe, hv, mem_union, mem_inter_iff, Set.mem_ofPred_eq,
      ← and_or_left, ← ne_iff_gt_or_lt]
  -- A small multiple `t • w` lies in the first half, and `k • t • w` in the second.
  set t := ε / (‖w‖ + ‖k • w‖ + 1)
  have ht : 0 < t := by positivity
  have hball (u : V) (hu : ‖u‖ < ‖w‖ + ‖k • w‖ + 1) : t • u ∈ ball (0 : V) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hu hε
  rw [hsplit, image_union]
  refine IsPreconnected.union (Quotient.mk (orbitRel K V) (t • w))
    ⟨t • w, ⟨hball w (by linarith [norm_nonneg (k • w)]), by simp [hfw, ht]⟩, rfl⟩
    ⟨k • t • w, ⟨?_, ?_⟩, Quotient.sound (mem_orbit _ k)⟩
    (((convex_ball 0 ε).inter (convex_halfSpace_gt f.isLinear 0)).isPreconnected.image _
      continuous_quot_mk.continuousOn)
    (((convex_ball 0 ε).inter (convex_halfSpace_lt f.isLinear 0)).isPreconnected.image _
      continuous_quot_mk.continuousOn)
  · rw [smul_comm]
    exact hball _ (by linarith [norm_nonneg w])
  · simp only [Set.mem_ofPred_eq, smul_comm k t w, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg ht hk

omit [TopologicalSpace K] [CompactSpace K] [FiniteDimensional ℝ V] [ContinuousSMul K V] in
/-- **Principal vectors are not fixed.** If not every vector of `V` is fixed by `K`, then no
principal point of the linear action is fixed: near a fixed principal point every vector would have
a translate fixed by all of `K`, so the fixed vectors would contain an open set. -/
theorem notMem_invariants_of_mem_principalPoints
    (hF : (Representation.ofDistribMulAction ℝ K V).invariants ≠ ⊤) {v : V}
    (hv : v ∈ principalPoints K V) : v ∉ (Representation.ofDistribMulAction ℝ K V).invariants := by
  intro hvF
  refine hF (Submodule.eq_top_of_nonempty_interior' _ ⟨v, mem_interior_iff_mem_nhds.2 ?_⟩)
  filter_upwards [mem_principalPoints.1 hv] with y ⟨k, hk⟩
  rw [stabilizer_eq_top_iff_mem_invariants_ofDistribMulAction.2 hvF] at hk
  refine mem_invariants_ofDistribMulAction_iff.2 fun g ↦ ?_
  have hg : (k * g * k⁻¹) • k • y = k • y := mem_stabilizer_iff.1 (hk ▸ Subgroup.mem_top _)
  rw [mul_smul, mul_smul, inv_smul_smul] at hg
  exact smul_left_cancel k hg

/-- **The inductive step for a linear action.** Let a compact group `K` act continuously and
linearly on `V`, with dense principal points, and let `B` be an open ball about `0`. Suppose that
each vector `b ∈ B` that is not fixed by `K` has a neighbourhood `U` of its orbit, consisting of
orbits through `B`, in which the principal orbits form a preconnected set. Then the principal
orbits through `B` form a preconnected set. -/
theorem isPreconnected_image_ball_inter_principalPoints
    (hdense : Dense (principalPoints K V)) (ε : ℝ)
    (hloc : ∀ b ∈ ball (0 : V) ε, b ∉ (Representation.ofDistribMulAction ℝ K V).invariants →
      ∃ U ∈ 𝓝 (Quotient.mk (orbitRel K V) b), U ⊆ Quotient.mk (orbitRel K V) '' ball 0 ε ∧
        IsPreconnected (U ∩ Quotient.mk (orbitRel K V) '' principalPoints K V)) :
    IsPreconnected (Quotient.mk (orbitRel K V) '' (ball (0 : V) ε ∩ principalPoints K V)) := by
  set F := (Representation.ofDistribMulAction ℝ K V).invariants
  by_cases hF : F = ⊤
  · -- If `K` fixes every vector, every vector is principal.
    have hfix (g : K) (v : V) : g • v = v :=
      mem_invariants_ofDistribMulAction_iff.1 (hF ▸ Submodule.mem_top : v ∈ F) g
    have hall : ball (0 : V) ε ∩ principalPoints K V = ball 0 ε :=
      inter_eq_left.2 fun v _ ↦ mem_principalPoints.2 <| Eventually.of_forall fun y ↦
        ⟨1, by ext g; simp [mem_stabilizer_iff, hfix]⟩
    rw [hall]
    exact (convex_ball 0 ε).isPreconnected.image _ continuous_quot_mk.continuousOn
  refine (isPreconnected_image_ball_sdiff_invariants hF ε).of_subset_closure_of_isPreconnected_inter
    (image_mono fun v hv ↦ ⟨hv.1, notMem_invariants_of_mem_principalPoints hF hv.2⟩) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact image_closure_subset_closure_image continuous_quot_mk
      ⟨v, hdense.open_subset_closure_inter isOpen_ball hv.1, rfl⟩
  · rintro _ ⟨⟨b, hb, rfl⟩, -⟩
    obtain ⟨U, hU, hUB, hUc⟩ := hloc b hb.1 hb.2
    refine ⟨U, hU, ?_⟩
    -- Inside the orbits through the ball, the principal orbits are those through the ball.
    convert hUc using 1
    refine Subset.antisymm (inter_subset_inter_right _ (image_mono inter_subset_right)) ?_
    rintro q ⟨hqU, v, hv, rfl⟩
    obtain ⟨w, hw, hwv⟩ := hUB hqU
    obtain ⟨k, rfl⟩ := orbitRel_apply.1 (Quotient.exact hwv)
    exact ⟨hqU, k • v, ⟨hw, (smul_mem_principalPoints_iff k).2 hv⟩, hwv⟩


end Linear

end TauCeti
