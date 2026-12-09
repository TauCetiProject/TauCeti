/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Contractible

/-!
# Complements of boxes at the boundary of a quadrant

Let `V` be a real topological vector space and `ι` a type. In the quadrant
`Q = {(v, t) ∈ V × ℝ^ι | t_i ≥ 0 for all i}`, the local model of manifolds with corners, consider a
set `K` on which a corner coordinate `t_j` is bounded above, and which is downward closed in the
direction of `t_j` as long as `t_j` stays nonnegative, such as a box `C × ∏_i [a_i, b_i]` with
`a_j ≤ 0`. Then `Q ∖ K` is contractible (`TauCeti.contractibleSpace_quadrant_diff`): pushing a
point of `Q ∖ K` in the direction of `t_j` keeps it outside `K`, and moves it into the convex
region `t_j ≥ b + 1` of `Q`, which misses `K`.

This is the input for the vanishing of local homology of manifolds with corners along boxes
meeting the boundary, `TauCeti.isZero_localHomology_quadrant_prod_pi`. Unlike a half-space, where
the complement of a compact convex set meeting the boundary hyperplane is handled by radial
pushes from a boundary point (`StarConvex.contractibleSpace_halfSpace_diff`), a quadrant is not
closed under radial pushes from a point of one face: in `[0, ∞)²`, the push from `(0, 1)` moves
`(1, 0)` to `(2, -1)`.
-/

public section

noncomputable section

open Set

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] {ι : Type*} [DecidableEq ι]

/-- **The complement of a box at the boundary of the quadrant is contractible.** Let `K` be a set
of `V × ℝ^ι` on which the corner coordinate `t_j` is bounded above by `b`, and which is downward
closed in the direction of `t_j` as long as `t_j` stays nonnegative. Then the complement of `K` in
the quadrant `{t ≥ 0}` is contractible: pushing a point outside `K` in the direction of `t_j`
keeps it outside `K`, and moves it into the convex region `t_j ≥ b + 1` of the quadrant, which
misses `K`. -/
theorem contractibleSpace_quadrant_diff {K : Set (V × (ι → ℝ))} (j : ι) (b : ℝ)
    (hKb : ∀ y ∈ K, y.2 j ≤ b)
    (hKd : ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s → s ≤ y.2 j → y - s • ((0 : V), Pi.single j (1 : ℝ)) ∈ K) :
    ContractibleSpace ↥({m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i} \ K) := by
  set v : V × (ι → ℝ) := ((0 : V), Pi.single j (1 : ℝ))
  set S := {m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i} \ K
  -- A point of `S` pushed in the direction `v` stays in `S`.
  have hv : (0 : ι → ℝ) ≤ v.2 := Pi.single_nonneg.2 zero_le_one
  have hpush (x : V × (ι → ℝ)) (hx : x ∈ S) (s : ℝ) (hs : 0 ≤ s) : x + s • v ∈ S := by
    refine ⟨fun i ↦ ?_, fun h ↦ hx.2 ?_⟩
    · simpa using add_nonneg (hx.1 i) (mul_nonneg hs (hv i))
    · have h' := hKd _ h s hs (by simpa [v] using hx.1 j)
      rwa [add_sub_cancel_right] at h'
  -- The convex region `T` of the quadrant where `t_j ≥ b + 1` misses `K`, and pushing a point
  -- of the quadrant by `max 0 (b + 1 - t_j)` in the direction `v` moves it into `T`.
  set T := {m : V × (ι → ℝ) | (∀ i, 0 ≤ m.2 i) ∧ b + 1 ≤ m.2 j}
  have hT : Convex ℝ T := by
    intro x ⟨hx, hxj⟩ y ⟨hy, hyj⟩ a c ha hc hac
    simp only [T, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hc (hy i)), by
      have : (a + c) * (b + 1) = b + 1 := by rw [hac, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hxj ha, mul_le_mul_of_nonneg_left hyj hc]⟩
  have hTS : T ⊆ S := fun x hx ↦ ⟨hx.1, fun h ↦ by linarith [hKb x h, hx.2]⟩
  have hpushT (x : V × (ι → ℝ)) (hx : ∀ i, 0 ≤ x.2 i) : x + max 0 (b + 1 - x.2 j) • v ∈ T :=
    ⟨fun i ↦ by simpa using add_nonneg (hx i) (mul_nonneg (le_max_left _ _) (hv i)), by
      have := le_max_right 0 (b + 1 - x.2 j)
      simp only [v, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
      linarith⟩
  -- The push `r` factors through `T`, which is convex and so contractible.
  have hT₀ : ((0 : V), Pi.single j (max 0 (b + 1))) ∈ T :=
    ⟨Pi.single_nonneg.2 (le_max_left _ _), by simp⟩
  have : ContractibleSpace T := hT.contractibleSpace ⟨_, hT₀⟩
  let r : C(S, T) := ⟨fun x ↦ ⟨_, hpushT x x.property.1⟩, by fun_prop⟩
  let e : C(T, S) := ⟨inclusion hTS, by fun_prop⟩
  -- The straight line from the identity of `S` to the push.
  let F : ContinuousMap.Homotopy (ContinuousMap.id S) (e.comp ((ContinuousMap.id T).comp r)) :=
    { toFun p := ⟨(p.2 : V × (ι → ℝ)) +
          ((p.1 : ℝ) * max 0 (b + 1 - (p.2 : V × (ι → ℝ)).2 j)) • v,
        hpush _ p.2.property _ (mul_nonneg p.1.property.1 (le_max_left _ _))⟩
      continuous_toFun := by fun_prop
      map_zero_left x := by ext <;> simp
      map_one_left x := by ext <;> simp [r, e] }
  obtain ⟨y₀, hy₀⟩ := ((id_nullhomotopic T).comp_right e).comp_left r
  exact (contractible_iff_id_nullhomotopic S).2 ⟨y₀, ContinuousMap.Homotopic.trans ⟨F⟩ hy₀⟩

end TauCeti
