/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Topology.Instances.AddCircle.StraightCircle

/-!
# Graphs of real functions on the circle in the two-torus

For a function `g : UnitAddCircle → ℝ`, the map `θ ↦ (θ, [g θ])` from the circle `ℝ / ℤ` to the
torus `T² = ℝ² / ℤ²` (`TauCeti.graphCircleMap`) parametrizes the graph of `g`, read modulo one in
the second coordinate. Its first coordinate is the identity, so it is injective, and for
continuous `g` it is a closed embedding of the circle (`TauCeti.isClosedEmbedding_graphCircleMap`):
the graph is an embedded circle. The graph of `0` is the straight circle `α = {y = 0}` of direction
`(1, 0)` (`TauCeti.range_graphCircleMap_zero`), and the graph of a constant `c` is its translate by
`(0, c)`, a parallel copy of `α` (`TauCeti.graphCircleMap_const`).

The graph meets `α` exactly at the points `(θ, 0)` at which `g θ` is an integer
(`TauCeti.graphCircleMap_mem_straightCircle_iff`), so `α ∩ graph g` is the image of the set of
those `θ` (`TauCeti.range_graphCircleMap_inter_straightCircle`) and has as many points
(`TauCeti.ncard_range_graphCircleMap_inter_straightCircle`). When `|g| < 1` these are the zeros of
`g` (`TauCeti.graphCircleMap_mem_straightCircle_iff_of_abs_lt_one`), so `α ∩ graph g` is the image
of the zero set of `g` (`TauCeti.range_graphCircleMap_inter_straightCircle_of_abs_lt_one`), and a
parallel copy at a height `c ∉ ℤ` does not meet `α` at all
(`TauCeti.range_graphCircleMap_const_inter_straightCircle`).

The graphs of a jointly continuous family of functions form a continuous family of maps
(`TauCeti.continuous_graphCircleMap_uncurry`), each of them a closed embedding. In particular the
graphs of the functions `(1 - s) g₀ + s g₁`, `s ∈ ℝ`, form an isotopy of embedded circles from the
graph of `g₀` to the graph of `g₁` (`TauCeti.continuous_graphCircleMap_lineMap`), along which the
number of intersection points with `α` can change. For a continuous `g` vanishing at `0` the graph
is a loop at `0` (`TauCeti.graphCircleLoop`), which lifts to a path in `ℝ²` from `0` to `(1, 0)`
(`TauCeti.graphCircleLoop_eq_coe_graphCircleLift`).

These are the attaching circles of the genus-one Heegaard diagrams of `S¹ × S²` with `α` the
straight circle of direction `(1, 0)` and `β` a graph over it.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

/-- The graph of a function `g : UnitAddCircle → ℝ` in the torus `T² = ℝ² / ℤ²`: the map sending
`θ` to the point `(θ, [g θ])`. -/
def graphCircleMap (g : UnitAddCircle → ℝ) (θ : UnitAddCircle) : UnitAddTorus (Fin 2) :=
  ![θ, (g θ : UnitAddCircle)]

@[simp]
theorem graphCircleMap_apply_zero (g : UnitAddCircle → ℝ) (θ : UnitAddCircle) :
    graphCircleMap g θ 0 = θ :=
  (rfl)

@[simp]
theorem graphCircleMap_apply_one (g : UnitAddCircle → ℝ) (θ : UnitAddCircle) :
    graphCircleMap g θ 1 = (g θ : UnitAddCircle) :=
  (rfl)

/-- The graph map is injective: its first coordinate is the identity of the circle. -/
theorem graphCircleMap_injective (g : UnitAddCircle → ℝ) : Function.Injective (graphCircleMap g) :=
  fun θ θ' h ↦ by simpa using congrFun h 0

theorem continuous_graphCircleMap {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    Continuous (graphCircleMap g) := by
  unfold graphCircleMap
  fun_prop

/-- **The graph of a continuous function is an embedded circle.** The graph map of a continuous
`g` is a closed embedding of the circle into the torus. -/
theorem isClosedEmbedding_graphCircleMap {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    IsClosedEmbedding (graphCircleMap g) :=
  (continuous_graphCircleMap hg).isClosedEmbedding (graphCircleMap_injective g)

/-- The graphs of a jointly continuous family of functions on the circle form a continuous family
of maps into the torus. -/
theorem continuous_graphCircleMap_uncurry {X : Type*} [TopologicalSpace X]
    {G : X → UnitAddCircle → ℝ} (hG : Continuous (Function.uncurry G)) :
    Continuous fun p : X × UnitAddCircle ↦ graphCircleMap (G p.1) p.2 := by
  unfold graphCircleMap
  have : Continuous fun p : X × UnitAddCircle ↦ G p.1 p.2 := hG
  fun_prop

/-- **The straight-line isotopy between two graphs.** For continuous `g₀` and `g₁`, the graphs of
`(1 - s) g₀ + s g₁` depend continuously on `(s, θ)`. Each of them is an embedded circle
(`TauCeti.isClosedEmbedding_graphCircleMap`), so this is an isotopy of embedded circles from the
graph of `g₀` at `s = 0` to the graph of `g₁` at `s = 1`. -/
theorem continuous_graphCircleMap_lineMap {g₀ g₁ : UnitAddCircle → ℝ} (hg₀ : Continuous g₀)
    (hg₁ : Continuous g₁) :
    Continuous fun p : ℝ × UnitAddCircle ↦
      graphCircleMap (fun θ ↦ AffineMap.lineMap (g₀ θ) (g₁ θ) p.1) p.2 :=
  continuous_graphCircleMap_uncurry (G := fun s θ ↦ AffineMap.lineMap (g₀ θ) (g₁ θ) s)
    ((hg₀.comp continuous_snd).lineMap (hg₁.comp continuous_snd) continuous_fst)

/-! ### Intersections with the straight circle of direction `(1, 0)` -/

/-- The graph of `0` is the straight circle of direction `(1, 0)`. -/
theorem graphCircleMap_zero (θ : UnitAddCircle) :
    graphCircleMap 0 θ = straightCircleHom UnitAddCircle ![1, 0] θ := by
  ext i
  fin_cases i <;> simp

/-- The image of the graph of `0` is the straight circle of direction `(1, 0)`. -/
theorem range_graphCircleMap_zero :
    range (graphCircleMap 0) = straightCircle UnitAddCircle ![1, 0] := by
  ext x
  simp only [mem_range, graphCircleMap_zero, SetLike.mem_coe, AddMonoidHom.mem_range]

/-- **The graph of a constant is a parallel copy.** The graph of the constant `c` is the straight
circle of direction `(1, 0)` translated by `(0, c)`. -/
theorem graphCircleMap_const (c : ℝ) (θ : UnitAddCircle) :
    graphCircleMap (fun _ ↦ c) θ =
      straightCircleHom UnitAddCircle ![1, 0] θ + ![0, (c : UnitAddCircle)] := by
  ext i
  fin_cases i <;> simp

/-- A point of the graph of `g` lies on the straight circle of direction `(1, 0)` exactly when
`g` takes an integer value there. -/
theorem graphCircleMap_mem_straightCircle_iff {g : UnitAddCircle → ℝ} {θ : UnitAddCircle} :
    graphCircleMap g θ ∈ straightCircle UnitAddCircle ![1, 0] ↔ ∃ n : ℤ, g θ = n := by
  rw [mem_straightCircle_one_zero_iff, graphCircleMap_apply_one, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

/-- When `|g θ| < 1`, the point of the graph over `θ` lies on the straight circle of direction
`(1, 0)` exactly when `g θ = 0`. -/
theorem graphCircleMap_mem_straightCircle_iff_of_abs_lt_one {g : UnitAddCircle → ℝ}
    {θ : UnitAddCircle} (hg : |g θ| < 1) :
    graphCircleMap g θ ∈ straightCircle UnitAddCircle ![1, 0] ↔ g θ = 0 := by
  rw [graphCircleMap_mem_straightCircle_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨0, by simp [h]⟩⟩
  rw [hn] at hg ⊢
  have h := abs_lt.1 (show |n| < 1 by exact_mod_cast hg)
  have hn0 : n = 0 := by omega
  simp [hn0]

/-- **The intersection points with `α`.** The graph of `g` meets the straight circle of direction
`(1, 0)` in the points of the graph over the `θ` at which `g θ` is an integer. -/
theorem range_graphCircleMap_inter_straightCircle (g : UnitAddCircle → ℝ) :
    range (graphCircleMap g) ∩ straightCircle UnitAddCircle ![1, 0] =
      graphCircleMap g '' {θ | ∃ n : ℤ, g θ = n} := by
  ext x
  simp only [mem_inter_iff, mem_range, SetLike.mem_coe, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨θ, rfl⟩, hx⟩
    exact ⟨θ, graphCircleMap_mem_straightCircle_iff.1 hx, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨⟨θ, rfl⟩, graphCircleMap_mem_straightCircle_iff.2 hθ⟩

/-- **The intersection points with `α` for a small function.** When `|g| < 1`, the graph of `g`
meets the straight circle of direction `(1, 0)` in the points of the graph over the zeros of `g`. -/
theorem range_graphCircleMap_inter_straightCircle_of_abs_lt_one {g : UnitAddCircle → ℝ}
    (hg : ∀ θ, |g θ| < 1) :
    range (graphCircleMap g) ∩ straightCircle UnitAddCircle ![1, 0] =
      graphCircleMap g '' {θ | g θ = 0} := by
  rw [range_graphCircleMap_inter_straightCircle]
  congr 1
  ext θ
  exact graphCircleMap_mem_straightCircle_iff.symm.trans
    (graphCircleMap_mem_straightCircle_iff_of_abs_lt_one (hg θ))

/-- The graph of `g` meets the straight circle of direction `(1, 0)` in as many points as there are
`θ` at which `g θ` is an integer. -/
theorem ncard_range_graphCircleMap_inter_straightCircle (g : UnitAddCircle → ℝ) :
    (range (graphCircleMap g) ∩ straightCircle UnitAddCircle ![1, 0]).ncard =
      {θ | ∃ n : ℤ, g θ = n}.ncard := by
  rw [range_graphCircleMap_inter_straightCircle, ncard_image_of_injective _
    (graphCircleMap_injective g)]

/-- **A parallel copy at a non-integral height is disjoint from `α`.** For `c ∉ ℤ`, the graph of
the constant `c` does not meet the straight circle of direction `(1, 0)`. -/
theorem range_graphCircleMap_const_inter_straightCircle {c : ℝ} (hc : (c : UnitAddCircle) ≠ 0) :
    range (graphCircleMap fun _ ↦ c) ∩ straightCircle UnitAddCircle ![1, 0] = ∅ := by
  rw [range_graphCircleMap_inter_straightCircle, image_eq_empty, eq_empty_iff_forall_notMem]
  rintro θ ⟨n, hn⟩
  refine hc ((AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, ?_⟩)
  simp [hn]

/-! ### The graph as a loop -/

/-- The graph of a continuous function `g` on the circle with `g 0 = 0`, as a loop at `0` in the
torus: at the time `t ∈ [0, 1]` it is the point `(t, [g t])`. -/
def graphCircleLoop (g : C(UnitAddCircle, ℝ)) (h0 : g 0 = 0) :
    Path (0 : UnitAddTorus (Fin 2)) 0 where
  toFun t := graphCircleMap g ((t : ℝ) : UnitAddCircle)
  continuous_toFun := (continuous_graphCircleMap g.continuous).comp (by fun_prop)
  source' := by
    ext i
    fin_cases i <;> simp [h0]
  target' := by
    ext i
    fin_cases i <;> simp [AddCircle.coe_period, h0]

@[simp]
theorem graphCircleLoop_apply (g : C(UnitAddCircle, ℝ)) (h0 : g 0 = 0) (t : unitInterval) :
    graphCircleLoop g h0 t = graphCircleMap g ((t : ℝ) : UnitAddCircle) :=
  (rfl)

/-- The lift of the graph loop of `g` to `ℝ²`: the path `t ↦ (t, g t)` from `0` to `(1, 0)`. -/
def graphCircleLift (g : C(UnitAddCircle, ℝ)) (h0 : g 0 = 0) :
    Path (0 : Fin 2 → ℝ) fun i ↦ (![1, 0] i : ℤ) * 1 where
  toFun t := ![(t : ℝ), g ((t : ℝ) : UnitAddCircle)]
  continuous_toFun := by
    have : Continuous fun t : unitInterval ↦ g ((t : ℝ) : UnitAddCircle) :=
      g.continuous.comp (by fun_prop)
    fun_prop
  source' := by
    ext i
    fin_cases i <;> simp [h0]
  target' := by
    ext i
    fin_cases i <;> simp [AddCircle.coe_period, h0]

@[simp]
theorem graphCircleLift_apply (g : C(UnitAddCircle, ℝ)) (h0 : g 0 = 0) (t : unitInterval) :
    graphCircleLift g h0 t = ![(t : ℝ), g ((t : ℝ) : UnitAddCircle)] :=
  (rfl)

/-- The graph loop of `g` is the image in the torus of the path `t ↦ (t, g t)` in `ℝ²`. -/
theorem graphCircleLoop_eq_coe_graphCircleLift (g : C(UnitAddCircle, ℝ)) (h0 : g 0 = 0)
    (t : unitInterval) :
    graphCircleLoop g h0 t = fun i ↦ (graphCircleLift g h0 t i : UnitAddCircle) := by
  ext i
  fin_cases i <;> simp

end TauCeti
