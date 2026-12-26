/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Algebra.Order.Floor.Ring

import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Order.Group
import TauCeti.Algebra.Order.Floor.Semiring

/-!
# Neighbourhoods and the intervals between multiples of a step

For a step `δ > 0` in a linearly ordered field with an integer floor and an order-closed
topology, the closed intervals `[δ m, δ (m + 1)]` with `m ∈ ℤ` through a point `x` cover a
neighbourhood of `x`: every point near `x` shares one of these intervals with `x`.

A map `G` on `X × K` which is periodic in the second coordinate near `0`, in the sense that
`G (y, t + 1) = G (y, t)` for `t` slightly below `0`, has a periodization
`(y, t) ↦ G (y, fract t)` which near every point `z` is a translate `(y, t) ↦ G (y, t - ⌊z.2⌋)`
of `G`. So the periodization inherits every local property of `G`, such as smoothness. More
generally, if `G (y, t + 1) = ψ (G (y, t))` near `0` for a permutation `ψ` of the target, then
the twisted periodization `(y, t) ↦ ψ^⌊t⌋ (G (y, fract t))` is near `z` the translate of `G`
followed by `ψ^⌊z.2⌋`. Near points
whose second coordinate lies in `(0, 1)`, any periodization agrees with `G` itself.

Away from the positive integers, the natural floor `⌊·⌋₊` is locally constant. Just to the left of
any point `x` it equals `⌈x⌉₊ - 1`, and just to the right it equals `⌊x⌋₊`, so `⌊·⌋₊` is a càdlàg
function.

The point `a + h ⌊(x - a) / h⌋` of the lattice `a + h ℤ` next to `x` is at distance at most `|h|`
from `x`, so it tends to `x` as the span `h` tends to `0`, uniformly in the centre `a`.

## Main results

* `TauCeti.eventually_exists_int_mem_Icc_and_mem`: every point near `x` lies in an interval
  `[δ m, δ (m + 1)]` that contains `x`.
* `TauCeti.apply_zpow_floor_fract_snd_eventuallyEq`: near every point, the twisted periodization
  of a map with a twisted periodicity near `0` is a translate of the map followed by a power of
  the twist.
* `TauCeti.apply_fract_snd_eventuallyEq`: near every point, the periodization of a map which is
  periodic near `0` is a translate of the map.
* `TauCeti.apply_fract_snd_eventuallyEq_self`: near points whose second coordinate lies in
  `(0, 1)`, a map read through `Int.fract` of the second coordinate agrees with the map.
* `TauCeti.eventually_natFloor_eq`: `⌊y⌋₊ = ⌊x⌋₊` for all `y` near a point `x` which is not a
  positive integer.
* `Nat.eventually_floor_eq_ceil_sub_one_nhdsLT`: `⌊y⌋₊ = ⌈x⌉₊ - 1` for all `y` just left of `x`.
* `Nat.eventually_floor_eq_nhdsGE`: `⌊y⌋₊ = ⌊x⌋₊` for `y = x` and all `y` just right of `x`.
* `Nat.isCadlag_floor`: `⌊·⌋₊` is right-continuous and has left limits.
* `TauCeti.abs_add_mul_floor_sub_div_sub_le`: `|a + h ⌊(x - a) / h⌋ - x| ≤ |h|` for `h ≠ 0`.
* `TauCeti.tendsto_add_mul_floor_sub_div`: `a i + h i ⌊(x - a i) / h i⌋ → x` when `h i → 0`.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
  [TopologicalSpace K] [OrderClosedTopology K] {δ : K}

/-- For a step `δ > 0`, every point near `x` shares an interval `[δ m, δ (m + 1)]`, `m ∈ ℤ`,
with `x`. -/
theorem eventually_exists_int_mem_Icc_and_mem (hδ : 0 < δ) (x : K) :
    ∀ᶠ y in 𝓝 x, ∃ m : ℤ,
      x ∈ Icc (δ * m) (δ * (m + 1)) ∧ y ∈ Icc (δ * m) (δ * (m + 1)) := by
  have hm₁ : δ * ⌊x / δ⌋ ≤ x := (mem_Icc_mul_floor_div hδ x).1
  have hm₂ : x < δ * (⌊x / δ⌋ + 1) := by
    rw [mul_comm, ← div_lt_iff₀ hδ]
    exact Int.lt_floor_add_one _
  have hn₁ : δ * ((⌈x / δ⌉ - 1 : ℤ) : K) < x := by
    rw [mul_comm, ← lt_div_iff₀ hδ]
    push_cast
    linarith [Int.ceil_lt_add_one (x / δ)]
  have hn₂ : x ≤ δ * (((⌈x / δ⌉ - 1 : ℤ) : K) + 1) := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    push_cast
    linarith [Int.le_ceil (x / δ)]
  filter_upwards [Ioo_mem_nhds hn₁ hm₂] with y hy
  rcases le_total x y with hxy | hyx
  · exact ⟨⌊x / δ⌋, ⟨hm₁, hm₂.le⟩, hm₁.trans hxy, hy.2.le⟩
  · exact ⟨⌈x / δ⌉ - 1, ⟨hn₁.le, hn₂⟩, hy.1.le, hyx.trans hn₂⟩

/-- Near every point `z`, the twisted periodization `(y, t) ↦ ψ^⌊t⌋ (G (y, fract t))` of a map `G`
with `G (y, t + 1) = ψ (G (y, t))` for `t` slightly below `0`, where `ψ` is a permutation of the
target, is the map `(y, t) ↦ ψ^⌊z.2⌋ (G (y, t - ⌊z.2⌋))`. -/
theorem apply_zpow_floor_fract_snd_eventuallyEq {X M : Type*} [TopologicalSpace X]
    {ψ : Equiv.Perm M} {G : X × K → M} {ε : K} (hε : 0 < ε)
    (hG : ∀ y {t : K}, -ε < t → t < 0 → G (y, t + 1) = ψ (G (y, t))) (z : X × K) :
    (fun w : X × K ↦ (ψ ^ ⌊w.2⌋) (G (w.1, Int.fract w.2))) =ᶠ[𝓝 z]
      fun w ↦ (ψ ^ ⌊z.2⌋) (G (w.1, w.2 - ⌊z.2⌋)) := by
  have hz₁ : z.2 < ⌊z.2⌋ + 1 := Int.lt_floor_add_one _
  have hz₀ : (⌊z.2⌋ : K) ≤ z.2 := Int.floor_le _
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have hδε : min ε 1 ≤ ε := min_le_left _ _
  have hδ₁ : min ε 1 ≤ 1 := min_le_right _ _
  by_cases h : Int.fract z.2 = 0
  · -- At the seam `fract` jumps by `1` and the floor drops by `1`, which `ψ` compensates.
    rw [← Int.self_sub_floor, sub_eq_zero] at h
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (by linarith : (⌊z.2⌋ : K) - min ε 1 < z.2),
      (isOpen_lt continuous_snd continuous_const).mem_nhds
        (by linarith : z.2 < ⌊z.2⌋ + min ε 1)] with w hw₀ hw₁
    rcases le_or_gt (⌊z.2⌋ : K) w.2 with hw | hw
    · have h' : Int.fract w.2 = w.2 - ⌊z.2⌋ :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊z.2⌋, by ring⟩
      have h'' : ⌊w.2⌋ = ⌊z.2⌋ := Int.floor_eq_iff.2 ⟨hw, by linarith⟩
      rw [h', h'']
    · have h' : Int.fract w.2 = w.2 - ⌊z.2⌋ + 1 :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊z.2⌋ - 1, by push_cast; ring⟩
      have h'' : ⌊w.2⌋ = ⌊z.2⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [h', h'', hG _ (by linarith) (by linarith), ← Equiv.Perm.mul_apply, ← zpow_add_one,
        sub_add_cancel]
  · -- Off the seam, the floor is locally constant and `fract` is a translation near `z`.
    have hz : (⌊z.2⌋ : K) < z.2 :=
      lt_of_le_of_ne hz₀ fun h' ↦ h (by rw [← Int.self_sub_floor]; linarith)
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz,
      (isOpen_lt continuous_snd continuous_const).mem_nhds hz₁] with w hw₀ hw₁
    have h' : Int.fract w.2 = w.2 - ⌊z.2⌋ :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊z.2⌋, by ring⟩
    have h'' : ⌊w.2⌋ = ⌊z.2⌋ := Int.floor_eq_iff.2 ⟨hw₀.le, hw₁⟩
    rw [h', h'']

/-- Near every point `z`, the periodization `(y, t) ↦ G (y, fract t)` of a map `G` which is periodic
in its second coordinate near `0` is the translate `(y, t) ↦ G (y, t - ⌊z.2⌋)` of `G`. This is the
case `ψ = 1` of `TauCeti.apply_zpow_floor_fract_snd_eventuallyEq`. -/
theorem apply_fract_snd_eventuallyEq {X M : Type*} [TopologicalSpace X] {G : X × K → M} {ε : K}
    (hε : 0 < ε) (hG : ∀ y {t : K}, -ε < t → t < 0 → G (y, t + 1) = G (y, t)) (z : X × K) :
    (fun w : X × K ↦ G (w.1, Int.fract w.2)) =ᶠ[𝓝 z] fun w ↦ G (w.1, w.2 - ⌊z.2⌋) := by
  simpa using apply_zpow_floor_fract_snd_eventuallyEq (ψ := 1) hε
    (fun y _ h₁ h₂ ↦ (hG y h₁ h₂).trans (Equiv.Perm.one_apply _).symm) z

omit [IsStrictOrderedRing K] in
/-- Near a point whose second coordinate lies in `(0, 1)`, a map `G` read through the fractional
part `Int.fract` of the second coordinate agrees with `G`. -/
theorem apply_fract_snd_eventuallyEq_self {X M : Type*} [TopologicalSpace X] {G : X × K → M}
    {z : X × K} (hz : z.2 ∈ Ioo (0 : K) 1) :
    (fun w : X × K ↦ G (w.1, Int.fract w.2)) =ᶠ[𝓝 z] G := by
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
  rw [Int.fract_eq_self.2 ⟨hw.1.le, hw.2⟩]

end TauCeti

namespace Nat

open Filter Topology

variable {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R] [TopologicalSpace R]

/-- Just to the left of `x`, the integer part is `⌈x⌉₊ - 1`. -/
theorem eventually_floor_eq_ceil_sub_one_nhdsLT [ClosedIicTopology R] (x : R) :
    ∀ᶠ y in 𝓝[<] x, ⌊y⌋₊ = ⌈x⌉₊ - 1 := by
  rcases le_or_gt x 0 with hx | hx
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Nat.floor_of_nonpos ((Set.mem_Iio.mp hy).le.trans hx), Nat.ceil_eq_zero.mpr hx]
  · have hm : ((⌈x⌉₊ - 1 : ℕ) : R) < x := ((Nat.ceil_eq_iff (Nat.ceil_pos.mpr hx).ne').1 rfl).1
    filter_upwards [Ioo_mem_nhdsLT hm] with y ⟨hy1, hy2⟩
    exact (Nat.le_sub_one_of_lt (Nat.floor_lt_ceil_of_lt_of_pos hy2 hx)).antisymm
      (Nat.le_floor hy1.le)

/-- At `x` and just to the right of `x`, the integer part is that of `x`. -/
theorem eventually_floor_eq_nhdsGE [ClosedIciTopology R] (x : R) :
    ∀ᶠ y in 𝓝[≥] x, ⌊y⌋₊ = ⌊x⌋₊ := by
  filter_upwards [Ico_mem_nhdsGE (Nat.lt_floor_add_one x)] with y ⟨hy1, hy2⟩
  refine (Nat.lt_add_one_iff.1 ?_).antisymm (Nat.floor_mono hy1)
  exact (Nat.floor_lt' (Nat.succ_ne_zero _)).2 (by exact_mod_cast hy2)

/-- The integer part `x ↦ ⌊x⌋₊` is right-continuous and has left limits. -/
theorem isCadlag_floor [OrderClosedTopology R] : IsCadlag (Nat.floor : R → ℕ) where
  isRightContinuous x := tendsto_nhds_of_eventually_eq <|
    (eventually_floor_eq_nhdsGE x).filter_mono (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
  tendsto_nhdsLT x :=
    ⟨⌈x⌉₊ - 1, tendsto_nhds_of_eventually_eq (eventually_floor_eq_ceil_sub_one_nhdsLT x)⟩

end Nat

/-- Away from the positive integers `⌊·⌋₊` is locally constant. -/
theorem TauCeti.eventually_natFloor_eq {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R]
    [TopologicalSpace R] [OrderClosedTopology R] {x : R} (hx : ∀ n : ℕ, x ≠ n + 1) :
    ∀ᶠ y in 𝓝 x, ⌊y⌋₊ = ⌊x⌋₊ := by
  rw [← nhdsLT_sup_nhdsGE x, eventually_sup]
  exact ⟨(Nat.eventually_floor_eq_ceil_sub_one_nhdsLT x).mono fun _ h ↦
    h.trans (Nat.ceil_sub_one_eq_floor hx), Nat.eventually_floor_eq_nhdsGE x⟩

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The point `a + h ⌊(x - a) / h⌋` of the lattice `a + h ℤ` is at distance at most `|h|` from `x`,
for a span `h ≠ 0` of any sign. -/
theorem abs_add_mul_floor_sub_div_sub_le (a : K) {h : K} (hh : h ≠ 0) (x : K) :
    |a + h * ⌊(x - a) / h⌋ - x| ≤ |h| := by
  have hx : a + h * ⌊(x - a) / h⌋ - x = -(h * Int.fract ((x - a) / h)) := by
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ hh]
    ring
  rw [hx, abs_neg, abs_mul, Int.abs_fract]
  exact mul_le_of_le_one_right (abs_nonneg h) (Int.fract_lt_one _).le

/-- If the spans `h i` are eventually nonzero and tend to `0`, the points
`a i + h i ⌊(x - a i) / h i⌋` of the lattices `a i + h i ℤ` tend to `x`, for any centres `a i`. -/
theorem tendsto_add_mul_floor_sub_div [TopologicalSpace K] [OrderTopology K] {ι : Type*}
    {l : Filter ι} {a h : ι → K} (hh : ∀ᶠ i in l, h i ≠ 0) (hh0 : Tendsto h l (𝓝 0)) (x : K) :
    Tendsto (fun i ↦ a i + h i * ⌊(x - a i) / h i⌋) l (𝓝 x) :=
  tendsto_sub_nhds_zero_iff.1 <| (tendsto_zero_iff_abs_tendsto_zero _).2 <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hh0.abs)
      (.of_forall fun _ ↦ abs_nonneg _)
      (hh.mono fun i hi ↦ abs_add_mul_floor_sub_div_sub_le (a i) hi x)

end TauCeti
