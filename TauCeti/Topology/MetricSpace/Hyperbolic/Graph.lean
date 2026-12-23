/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Metric
public import TauCeti.Topology.MetricSpace.Hyperbolic.Basic
import Mathlib.Tactic.Rify

/-!
# Slim triangles in graphs

A geodesic triangle in a simple graph consists of three shortest walks joining three vertices in
pairs. It is `δ`-slim if every vertex of one side is at graph distance at most `δ` from a vertex of
one of the other two sides. This file compares slimness of all such triangles with Gromov's
inequality for the graph distance, without realising the graph as a metric space with unit edges.

The comparison is the discrete form of the one for geodesic spaces in
`TauCeti.Topology.MetricSpace.Hyperbolic.Slim`. There a point `m` of a geodesic segment from `x` to
`y` with `(x | w)_m = (y | w)_m` is found by the intermediate value theorem. On a walk
the difference of these two products is a multiple of `1/2` and changes by at most `1` at each step,
so at some vertex its absolute value is at most `1/2`. The constants grow from `3δ` to `3δ + 1/2`.

A simple graph is not a metric space in Mathlib, so the graph distance enters through a map
`f : V → X` to a pseudometric space with `dist (f x) (f y) = Γ.dist x y`. For a Cayley graph, `f`
is the identification of the group with its copy carrying the word metric.

## Main definitions

* `SimpleGraph.IsRipsHyperbolicWith Γ δ`: all triangles of shortest walks in `Γ` are `δ`-slim.

## Main results

* `SimpleGraph.isRipsHyperbolicWith_three_mul_add`: if the graph distance is `δ`-hyperbolic, then
  the graph is Rips `(3δ + 1/2)`-hyperbolic.
* `SimpleGraph.IsRipsHyperbolicWith.isHyperbolicWith_three_mul_add`: the graph distance of a Rips
  `δ`-hyperbolic graph is `(3δ + 1/2)`-hyperbolic.
* `SimpleGraph.isGromovHyperbolic_iff_exists_isRipsHyperbolicWith`: the graph distance is Gromov
  hyperbolic if and only if, for some `δ`, all triangles of shortest walks are `δ`-slim.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Definitions 11.1 and 11.2 and Lemmas 11.22,
  11.27 and 11.28, for geodesic metric spaces.
-/

public section

namespace SimpleGraph

open Metric

variable {V X : Type*} {Γ : SimpleGraph V} [PseudoMetricSpace X] {f : V → X} {δ δ' : ℝ}

/-! ### Slim triangles of shortest walks -/

/-- A simple graph is *Rips `δ`-hyperbolic* if every triangle of shortest walks in it is
`δ`-slim: each vertex of a side is at graph distance at most `δ` from a vertex of one of the other
two sides. The condition is stated for the first side of a triangle whose sides run from `x` to
`y`, from `y` to `z` and from `z` to `x`; it covers the other sides by rotating the triangle. -/
def IsRipsHyperbolicWith (Γ : SimpleGraph V) (δ : ℝ) : Prop :=
  ∀ ⦃x y z : V⦄ ⦃p : Γ.Walk x y⦄ ⦃q : Γ.Walk y z⦄ ⦃r : Γ.Walk z x⦄, p.length = Γ.dist x y →
    q.length = Γ.dist y z → r.length = Γ.dist z x →
      ∀ a ∈ p.support, ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ (Γ.dist a b : ℝ) ≤ δ

/-- The defining condition of a Rips `δ`-hyperbolic graph. -/
theorem isRipsHyperbolicWith_iff : Γ.IsRipsHyperbolicWith δ ↔
    ∀ ⦃x y z : V⦄ ⦃p : Γ.Walk x y⦄ ⦃q : Γ.Walk y z⦄ ⦃r : Γ.Walk z x⦄, p.length = Γ.dist x y →
      q.length = Γ.dist y z → r.length = Γ.dist z x →
        ∀ a ∈ p.support, ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ (Γ.dist a b : ℝ) ≤ δ := by
  rw [IsRipsHyperbolicWith]

/-- Rips hyperbolicity of a graph with constant `δ` implies it with every larger constant. -/
theorem IsRipsHyperbolicWith.mono (h : Γ.IsRipsHyperbolicWith δ) (hδ : δ ≤ δ') :
    Γ.IsRipsHyperbolicWith δ' :=
  isRipsHyperbolicWith_iff.2 fun _ _ _ _ _ _ hp hq hr a ha ↦
    let ⟨b, hb, hab⟩ := isRipsHyperbolicWith_iff.1 h hp hq hr a ha
    ⟨b, hb, hab.trans hδ⟩

/-- The constant of a Rips hyperbolic graph with at least one vertex is nonnegative. -/
theorem IsRipsHyperbolicWith.nonneg [Nonempty V] (h : Γ.IsRipsHyperbolicWith δ) : 0 ≤ δ := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨b, -, hb⟩ := isRipsHyperbolicWith_iff.1 h (p := .nil' x) (q := .nil' x) (r := .nil' x)
    (by simp) (by simp) (by simp) x (by simp)
  exact (Nat.cast_nonneg _).trans hb

/-! ### Comparison with Gromov's inequality -/

/-- The images in `X` of the vertices of a shortest walk from `x` to `y` lie between the images of
`x` and `y`. -/
theorem Walk.dist_map_add_dist_map_eq (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y)
    {x y m : V} {p : Γ.Walk x y} (hp : p.length = Γ.dist x y) (hm : m ∈ p.support) :
    Dist.dist (f x) (f m) + Dist.dist (f m) (f y) = Dist.dist (f x) (f y) := by
  simp only [hf]
  exact_mod_cast Walk.dist_add_dist_of_mem_support hp hm

/-- Let `p` be a walk from `x` to `y` and `w` a vertex. If at every vertex `m` of `p` one of the
products `(x | w)_m` and `(y | w)_m` is at most `δ`, then some vertex of `p` is at distance at most
`(x | y)_w + 2δ + 1/2` from `w`. -/
theorem Walk.exists_mem_support_dist_le (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y)
    {x y : V} (p : Γ.Walk x y) (w : V)
    (hδ : ∀ m ∈ p.support,
      min (gromovProduct (f m) (f x) (f w)) (gromovProduct (f m) (f y) (f w)) ≤ δ) :
    ∃ m ∈ p.support,
      Dist.dist (f w) (f m) ≤ gromovProduct (f w) (f x) (f y) + 2 * δ + 1 / 2 := by
  -- `t m` is twice the difference of the two products at `m`. It is an integer, goes from a
  -- nonpositive to a nonnegative value along `p` and changes by at most `2` at each step.
  let t (m : V) : ℤ := (Γ.dist x m + Γ.dist w y) - (Γ.dist y m + Γ.dist w x)
  have ht (m : V) :
      gromovProduct (f m) (f x) (f w) - gromovProduct (f m) (f y) (f w) = t m / 2 := by
    simp only [t, gromovProduct_eq, hf, dist_comm (u := m), dist_comm (v := w)]
    push_cast
    ring
  suffices ∃ m ∈ p.support, |t m| ≤ 1 by
    obtain ⟨m, hm, htm⟩ := this
    refine ⟨m, hm, dist_le_gromovProduct_add_of_min_le ?_ (hδ m hm)⟩
    rify at htm
    rw [ht, abs_div, abs_two]
    linarith
  have h₁ := dist_triangle (f w) (f x) (f y)
  have h₂ := dist_triangle_right (f w) (f x) (f y)
  simp only [hf] at h₁ h₂
  norm_cast at h₁ h₂
  have hx : t x ≤ 0 := by simp only [t, dist_self, dist_comm (u := y) (v := x)]; omega
  have hy : 0 ≤ t y := by simp only [t, dist_self]; omega
  by_cases hx' : t x < 0
  · obtain ⟨d, hd, hd₁, hd₂⟩ := p.exists_boundary_dart {m | t m < 0} hx' (not_lt.2 hy)
    refine ⟨d.snd, p.dart_snd_mem_support_of_mem_darts hd, ?_⟩
    simp only [Set.mem_ofPred_eq, t] at hd₁ hd₂ ⊢
    have h₃ := d.adj.diff_dist_adj (u := x)
    have h₄ := d.adj.diff_dist_adj (u := y)
    rw [abs_le]
    omega
  · exact ⟨x, p.start_mem_support, by rw [abs_le]; omega⟩

/-- The Gromov product `(x | y)_w` is at most the distance from `w` to any vertex of a shortest
walk from `x` to `y`. -/
theorem Walk.gromovProduct_le_dist (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y) {x y m : V}
    {p : Γ.Walk x y} (hp : p.length = Γ.dist x y) (hm : m ∈ p.support) (w : X) :
    gromovProduct w (f x) (f y) ≤ Dist.dist w (f m) :=
  gromovProduct_le_dist_of_dist_add_dist_eq (Walk.dist_map_add_dist_map_eq hf hp hm) w

/-- **Gromov's inequality gives slim triangles in graphs.** If the graph distance of `Γ` is
`δ`-hyperbolic, then every triangle of shortest walks in `Γ` is `(3δ + 1/2)`-slim. The graph need
not be connected. -/
theorem isRipsHyperbolicWith_three_mul_add (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y)
    (h : IsHyperbolicWith X δ) : Γ.IsRipsHyperbolicWith (3 * δ + 1 / 2) := by
  have near {x y : V} {p : Γ.Walk x y} (hp : p.length = Γ.dist x y) (a : V) :=
    Walk.exists_mem_support_dist_le hf p a fun m hm ↦
      h.min_gromovProduct_le_of_dist_add_dist_eq (Walk.dist_map_add_dist_map_eq hf hp hm) (f a)
  rw [isRipsHyperbolicWith_iff]
  intro x y z p q r hp hq hr a ha
  -- Since `a` lies between `x` and `y`, one of `(x | z)_a` and `(y | z)_a` is at most `δ`.
  rcases min_le_iff.1 (h.min_gromovProduct_le_of_dist_add_dist_eq
    (Walk.dist_map_add_dist_map_eq hf hp ha) (f z)) with hle | hle
  · obtain ⟨b, hb, hab⟩ := near hr a
    rw [gromovProduct_comm, hf] at hab
    exact ⟨b, .inr hb, by linarith⟩
  · obtain ⟨b, hb, hab⟩ := near hq a
    rw [hf] at hab
    exact ⟨b, .inl hb, by linarith⟩

/-- If the graph distance of a graph that is not preconnected satisfies the triangle inequality,
then it vanishes: distances between different components are `0`. -/
private theorem dist_eq_zero_of_not_preconnected
    (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y) (hΓ : ¬Γ.Preconnected) (x y : V) :
    Γ.dist x y = 0 := by
  obtain ⟨u, v, huv⟩ : ∃ u v, ¬Γ.Reachable u v := by simpa [Preconnected] using hΓ
  have hu (z : V) : Γ.dist z u = 0 := by
    by_cases hz : Γ.Reachable z u
    · have h₁ := dist_triangle_right (f z) (f u) (f v)
      simp only [hf, dist_eq_zero_of_not_reachable huv,
        dist_eq_zero_of_not_reachable fun h ↦ huv (hz.symm.trans h)] at h₁
      simpa using h₁
    · exact dist_eq_zero_of_not_reachable hz
  have h₂ := dist_triangle_right (f x) (f y) (f u)
  simp only [hf, hu] at h₂
  simpa using h₂

/-- **Slim triangles give Gromov's inequality in graphs.** If every triangle of shortest walks in
`Γ` is `δ`-slim, then the graph distance of `Γ` is `(3δ + 1/2)`-hyperbolic. -/
theorem IsRipsHyperbolicWith.isHyperbolicWith_three_mul_add (h : Γ.IsRipsHyperbolicWith δ)
    (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y) (hsurj : Function.Surjective f) :
    IsHyperbolicWith X (3 * δ + 1 / 2) := by
  rw [isHyperbolicWith_iff]
  refine hsurj.forall.2 fun x ↦ hsurj.forall.2 fun y ↦ hsurj.forall.2 fun z ↦
    hsurj.forall.2 fun w ↦ ?_
  have : Nonempty V := ⟨x⟩
  have hδ := h.nonneg
  by_cases hΓ : Γ.Preconnected
  swap
  · simp only [gromovProduct_eq, hf, dist_eq_zero_of_not_preconnected hf hΓ]
    norm_num
    linarith
  obtain ⟨p, hp⟩ := (hΓ x z).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hΓ z y).exists_walk_length_eq_dist
  obtain ⟨r, hr⟩ := (hΓ y x).exists_walk_length_eq_dist
  -- Some vertex `m` of `p` is near `w`, and it is within `δ` of a vertex `b` of `q` or of `r`.
  obtain ⟨m, hm, hwm⟩ := Walk.exists_mem_support_dist_le (δ := δ) hf p w fun m hm ↦ by
    obtain ⟨s, hs⟩ := (hΓ z w).exists_walk_length_eq_dist
    obtain ⟨t, ht⟩ := (hΓ w x).exists_walk_length_eq_dist
    obtain ⟨b, hb, hmb⟩ := isRipsHyperbolicWith_iff.1 h hp hs ht m hm
    rw [← hf] at hmb
    refine min_le_iff.2 (hb.symm.imp (fun hb ↦ ?_) fun hb ↦ ?_)
    · rw [gromovProduct_comm]
      exact (Walk.gromovProduct_le_dist hf ht hb _).trans hmb
    · exact (Walk.gromovProduct_le_dist hf hs hb _).trans hmb
  obtain ⟨b, hb, hmb⟩ := isRipsHyperbolicWith_iff.1 h hp hq hr m hm
  rw [← hf] at hmb
  have hwb := dist_triangle (f w) (f m) (f b)
  rcases hb with hb | hb
  · have := Walk.gromovProduct_le_dist hf hq hb (f w)
    rw [gromovProduct_comm] at this
    linarith [min_le_right (gromovProduct (f w) (f x) (f y)) (gromovProduct (f w) (f y) (f z))]
  · have := Walk.gromovProduct_le_dist hf hr hb (f w)
    rw [gromovProduct_comm] at this
    linarith [min_le_left (gromovProduct (f w) (f x) (f y)) (gromovProduct (f w) (f y) (f z))]

/-- The graph distance is Gromov hyperbolic if and only if, for some `δ`, all triangles of
shortest walks are `δ`-slim. -/
theorem isGromovHyperbolic_iff_exists_isRipsHyperbolicWith
    (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y) (hsurj : Function.Surjective f) :
    IsGromovHyperbolic X ↔ ∃ δ : ℝ, Γ.IsRipsHyperbolicWith δ := by
  rw [isGromovHyperbolic_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨_, isRipsHyperbolicWith_three_mul_add hf h⟩,
    fun ⟨_, h⟩ ↦ ⟨_, h.isHyperbolicWith_three_mul_add hf hsurj⟩⟩

end SimpleGraph
