/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Metric
public import TauCeti.Topology.MetricSpace.Hyperbolic.Basic

/-!
# Slim triangles in graphs

A geodesic triangle in a simple graph consists of three shortest walks joining three vertices in
pairs. It is `δ`-slim if every vertex of one side is at graph distance at most `δ` from a vertex of
one of the other two sides. This file compares slimness of all such triangles with Gromov's
inequality for the graph distance, without realising the graph as a metric space with unit edges.

The comparison is the discrete form of the one for geodesic spaces in
`TauCeti.Topology.MetricSpace.Hyperbolic.Slim`. There a point `m` of a geodesic segment from `x` to
`y` with `(x | w)_m = (y | w)_m` is found by the intermediate value theorem. On a walk
the difference of these two products changes by at most `1` at each step, so at some vertex its
absolute value is at most `1/2`. The constants grow from `3δ` to `3δ + 1/2`.

A simple graph is not a metric space in Mathlib, so the graph distance enters through a map
`f : V → X` to a pseudometric space with `dist (f x) (f y) = Γ.dist x y`. For a Cayley graph, `f`
is the identification of the group with its copy carrying the word metric.

## Main definitions

* `SimpleGraph.IsRipsHyperbolicWith Γ δ`: all triangles of shortest walks in `Γ` are `δ`-slim.

## Main results

* `SimpleGraph.IsRipsHyperbolicWith.of_dist_eq`: the constant is inherited along maps of the vertex
  sets that preserve distances. So isomorphic graphs have the same constants
  (`SimpleGraph.Iso.isRipsHyperbolicWith_iff`).
* `SimpleGraph.IsAcyclic.isRipsHyperbolicWith_zero`: acyclic graphs are Rips `0`-hyperbolic.
* `SimpleGraph.isRipsHyperbolicWith_three_mul_add`: if some map `f : V → X` carries the graph
  distance to the distance of a `δ`-hyperbolic space `X`, then the graph is Rips
  `(3δ + 1/2)`-hyperbolic.
* `SimpleGraph.IsRipsHyperbolicWith.isHyperbolicWith_three_mul_add`: if the graph is Rips
  `δ`-hyperbolic and a surjective map `f : V → X` carries the graph distance to the distance of the
  pseudometric space `X`, then `X` is `(3δ + 1/2)`-hyperbolic.
* `SimpleGraph.isGromovHyperbolic_iff_exists_isRipsHyperbolicWith`: for such a map, `X` is Gromov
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

/-- If a map of vertex sets to a Rips `δ`-hyperbolic graph preserves distances, then its source is
Rips `δ`-hyperbolic. -/
theorem IsRipsHyperbolicWith.of_dist_eq {W : Type*} {Γ' : SimpleGraph W}
    (h : Γ'.IsRipsHyperbolicWith δ) (f : V → W)
    (hf : ∀ x y, Γ'.dist (f x) (f y) = Γ.dist x y) : Γ.IsRipsHyperbolicWith δ := by
  -- Adjacency means distance `1`, so the map is a graph homomorphism.
  let g : Γ →g Γ' := ⟨f, fun {x y} hxy ↦ dist_eq_one_iff_adj.1 <|
    (hf x y).trans (dist_eq_one_iff_adj.2 hxy)⟩
  have hg (x y : V) : Γ'.dist (g x) (g y) = Γ.dist x y := hf x y
  have hmap {x y : V} {p : Γ.Walk x y} (hp : p.length = Γ.dist x y) :
      (p.map g).length = Γ'.dist (g x) (g y) :=
    (p.length_map _).trans (hp.trans (hg x y).symm)
  refine isRipsHyperbolicWith_iff.2 fun x y z p q r hp hq hr a ha ↦ ?_
  obtain ⟨b, hb, hab⟩ := isRipsHyperbolicWith_iff.1 h (hmap hp) (hmap hq) (hmap hr) (g a)
    (p.support_map g ▸ List.mem_map_of_mem ha)
  simp only [Walk.support_map, List.mem_map] at hb
  obtain ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ := hb
  · exact ⟨b, .inl hb, by rwa [hg] at hab⟩
  · exact ⟨b, .inr hb, by rwa [hg] at hab⟩

/-- Isomorphic graphs are Rips hyperbolic with the same constants. -/
theorem Iso.isRipsHyperbolicWith_iff {W : Type*} {Γ' : SimpleGraph W} (e : Γ ≃g Γ') :
    Γ.IsRipsHyperbolicWith δ ↔ Γ'.IsRipsHyperbolicWith δ :=
  ⟨fun h ↦ h.of_dist_eq e.symm e.symm.dist_eq, fun h ↦ h.of_dist_eq e e.dist_eq⟩

/-- An acyclic graph is Rips `0`-hyperbolic: in a triangle of shortest walks, each vertex of a side
lies on one of the other two sides. -/
theorem IsAcyclic.isRipsHyperbolicWith_zero (hΓ : Γ.IsAcyclic) : Γ.IsRipsHyperbolicWith 0 := by
  classical
  refine isRipsHyperbolicWith_iff.2 fun x y z p q r hp _ _ a ha ↦ ⟨a, ?_, by simp⟩
  -- The side `p` is the only path from `x` to `y`, so it runs inside the walk through `z`.
  have hpath := (hΓ.subsingleton_path x y).elim ⟨p, p.isPath_of_length_eq_dist hp⟩
    (q.append r).reverse.toPath
  have := (q.append r).reverse.support_toPath_subset_support (by rwa [← hpath])
  simpa [or_comm] using this

/-! ### Comparison with Gromov's inequality -/

/-- If `g` carries the graph distance to a distance function on `Y`, then the images of the vertices
of a shortest walk from `x` to `y` lie between the images of `x` and `y`. The distance function on
`Y` need not satisfy the triangle inequality. -/
theorem Walk.dist_map_add_dist_map_eq {Y : Type*} [Dist Y] {g : V → Y}
    (hg : ∀ x y, Dist.dist (g x) (g y) = Γ.dist x y) {x y m : V} {p : Γ.Walk x y}
    (hp : p.length = Γ.dist x y) (hm : m ∈ p.support) :
    Dist.dist (g x) (g m) + Dist.dist (g m) (g y) = Dist.dist (g x) (g y) := by
  simp only [hg]
  exact_mod_cast Walk.dist_add_dist_eq_of_mem_support hp hm

/-- Let `f` map adjacent vertices to points at distance at most `1`, let `p` be a walk from `x` to
`y` and let `w` be a point of `X`. If at the image `m` of every vertex of `p` one of the products
`(f x | w)_m` and `(f y | w)_m` is at most `δ`, then some vertex of `p` has image at distance at
most `(f x | f y)_w + 2δ + 1/2` from `w`. -/
theorem Walk.exists_mem_support_dist_le (hf : ∀ ⦃u v⦄, Γ.Adj u v → Dist.dist (f u) (f v) ≤ 1)
    {x y : V} (p : Γ.Walk x y) (w : X)
    (hδ : ∀ m ∈ p.support,
      min (gromovProduct (f m) (f x) w) (gromovProduct (f m) (f y) w) ≤ δ) :
    ∃ m ∈ p.support, Dist.dist w (f m) ≤ gromovProduct w (f x) (f y) + 2 * δ + 1 / 2 := by
  -- The difference `t m` of the two products at `m` goes from a nonpositive to a nonnegative value
  -- along `p` and changes by at most `1` at each step.
  let t (m : V) : ℝ := gromovProduct (f m) (f x) w - gromovProduct (f m) (f y) w
  suffices ∃ m ∈ p.support, |t m| ≤ 1 / 2 by
    obtain ⟨m, hm, htm⟩ := this
    exact ⟨m, hm, dist_le_gromovProduct_add_of_min_le htm (hδ m hm)⟩
  have hx : t x ≤ 0 := by simp [t, gromovProduct_nonneg]
  have hy : 0 ≤ t y := by simp [t, gromovProduct_nonneg]
  by_cases hx' : t x < 0
  · obtain ⟨d, hd, hd₁, hd₂⟩ := p.exists_boundary_dart {m | t m < 0} hx' (not_lt.2 hy)
    have hstep : t d.snd - t d.fst ≤ 1 := by
      have := hf d.adj
      simp only [t, gromovProduct_eq]
      linarith [dist_triangle_left (f d.snd) (f x) (f d.fst),
        dist_triangle (f d.fst) (f d.snd) (f y)]
    simp only [Set.mem_ofPred_eq, not_lt] at hd₁ hd₂
    rcases le_total (t d.snd) (1 / 2) with h | h
    · exact ⟨d.snd, p.dart_snd_mem_support_of_mem_darts hd, abs_le.2 ⟨by linarith, h⟩⟩
    · exact ⟨d.fst, p.dart_fst_mem_support_of_mem_darts hd, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · exact ⟨x, p.start_mem_support, by simp [hx.antisymm (not_lt.1 hx')]⟩

/-- The Gromov product `(x | y)_w` is at most the distance from `w` to any vertex of a shortest
walk from `x` to `y`. -/
theorem Walk.gromovProduct_le_dist (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y) {x y m : V}
    {p : Γ.Walk x y} (hp : p.length = Γ.dist x y) (hm : m ∈ p.support) (w : X) :
    gromovProduct w (f x) (f y) ≤ Dist.dist w (f m) :=
  gromovProduct_le_dist_of_dist_add_dist_eq (Walk.dist_map_add_dist_map_eq hf hp hm) w

/-- **Gromov's inequality gives slim triangles in graphs.** Let `f` map the vertices of `Γ` to a
`δ`-hyperbolic space so that distances in `X` between images are graph distances. Then every
triangle of shortest walks in `Γ` is `(3δ + 1/2)`-slim. The graph need not be connected. -/
theorem isRipsHyperbolicWith_three_mul_add (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y)
    (h : IsHyperbolicWith X δ) : Γ.IsRipsHyperbolicWith (3 * δ + 1 / 2) := by
  have hadj ⦃u v : V⦄ (h : Γ.Adj u v) : Dist.dist (f u) (f v) ≤ 1 := by
    simp [hf, dist_eq_one_iff_adj.2 h]
  have near {x y : V} {p : Γ.Walk x y} (hp : p.length = Γ.dist x y) (a : V) :=
    Walk.exists_mem_support_dist_le hadj p (f a) fun m hm ↦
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

/-- **Slim triangles give Gromov's inequality in graphs.** Let `f` be a surjective map from
the vertices of `Γ` to a pseudometric space `X` such that distances in `X` between images are graph
distances. If every triangle of shortest walks in `Γ` is `δ`-slim, then `X` is
`(3δ + 1/2)`-hyperbolic. -/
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
  · have htri (u v w : V) : Γ.dist u w ≤ Γ.dist u v + Γ.dist v w := by
      have := dist_triangle (f u) (f v) (f w)
      simp only [hf] at this
      exact_mod_cast this
    simp only [gromovProduct_eq, hf, dist_eq_zero_of_not_preconnected_of_dist_triangle hΓ htri]
    norm_num
    linarith
  obtain ⟨p, hp⟩ := (hΓ x z).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hΓ z y).exists_walk_length_eq_dist
  obtain ⟨r, hr⟩ := (hΓ y x).exists_walk_length_eq_dist
  have hadj ⦃u v : V⦄ (h : Γ.Adj u v) : Dist.dist (f u) (f v) ≤ 1 := by
    simp [hf, dist_eq_one_iff_adj.2 h]
  -- Some vertex `m` of `p` is near `w`, and it is within `δ` of a vertex `b` of `q` or of `r`.
  obtain ⟨m, hm, hwm⟩ := Walk.exists_mem_support_dist_le (δ := δ) hadj p (f w) fun m hm ↦ by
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

/-- Let `f` be a surjective map from the vertices of `Γ` to a pseudometric space `X` such that
distances in `X` between images are graph distances. Then `X` is Gromov hyperbolic if and only if,
for some `δ`, all triangles of shortest walks in `Γ` are `δ`-slim. -/
theorem isGromovHyperbolic_iff_exists_isRipsHyperbolicWith
    (hf : ∀ x y, Dist.dist (f x) (f y) = Γ.dist x y) (hsurj : Function.Surjective f) :
    IsGromovHyperbolic X ↔ ∃ δ : ℝ, Γ.IsRipsHyperbolicWith δ := by
  rw [isGromovHyperbolic_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨_, isRipsHyperbolicWith_three_mul_add hf h⟩,
    fun ⟨_, h⟩ ↦ ⟨_, h.isHyperbolicWith_three_mul_add hf hsurj⟩⟩

end SimpleGraph
