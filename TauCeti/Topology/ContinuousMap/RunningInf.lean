/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Interpolate
public import TauCeti.Topology.ContinuousMap.Stopped
import TauCeti.Order.Filter.Extr
import TauCeti.Topology.UnitInterval

/-!
# The running infimum of a continuous path

Let `f` be a continuous map on a linearly ordered space `T` with a least element and compact
intervals, such as `[0, 1]` or `[0, ∞)`, with values in a conditionally complete linear order, such
as `ℝ`. The running infimum `t ↦ inf_{s ≤ t} f s` is again a continuous map,
`ContinuousMap.runningInf f`, and it depends continuously on `f` for the compact-open topology. By
the continuous mapping theorem, limits in distribution of random paths therefore pass to the pairs
of a path and its running infimum. More generally, the infimum of `f` on the interval between two
times, `ContinuousMap.uIccInf f s t`, depends continuously on `f` and on both times.

The running minimum of a finite real sequence, linearly interpolated, is close to the running
infimum of the interpolated sequence if the sequence has no large downward step
(`TauCeti.dist_runningInf_interpolate_le`). In general the two paths differ: just before the
sequence passes below its past minimum, the interpolated running minimum already decreases, while
the running infimum only does so once the interpolation is below that minimum.

## Main declarations

* `ContinuousMap.runningInf`: the running infimum of a continuous path.
* `ContinuousMap.le_runningInf_iff`: its characterization as a greatest lower bound, attained by
  `ContinuousMap.exists_le_apply_eq_runningInf`.
* `ContinuousMap.continuous_runningInf`: its continuity as a function of the path.
* `ContinuousMap.uIccInf`: the infimum of a continuous map on the interval between two times.
* `ContinuousMap.le_uIccInf_iff`: its characterization as a greatest lower bound, attained by
  `ContinuousMap.exists_mem_uIcc_eq_uIccInf`.
* `IsMinOn.uIccInf_eq`: its value when the minimum is attained at a known time.
* `ContinuousMap.min_uIccInf_le_uIccInf`, `ContinuousMap.uIccInf_eq_min_of_mem_uIcc`: a lower bound
  by the infima up to and from a third time, and equality when that time is an intermediate one.
* `ContinuousMap.continuous_uIccInf`: its joint continuity in the map and both times.
* `ContinuousMap.uIccInf_comp_le`, `ContinuousMap.uIccInf_comp_of_monotone`,
  `ContinuousMap.uIccInf_comp_addLeft`, `ContinuousMap.uIccInf_stopAt`: its behaviour under a
  continuous change of time, a monotone one, a shift of the origin of time, and stopping.
* `TauCeti.dist_runningInf_interpolate_le`: the comparison with running minima of sequences.
-/

public section

open Set unitInterval
open scoped Topology

namespace ContinuousMap

variable {T E : Type*} [LinearOrder T] [TopologicalSpace T] [ConditionallyCompleteLinearOrder E]
  [TopologicalSpace E]

/-! ### The infimum between two times -/

/-- The infimum of a continuous map `f` on the interval `Set.uIcc s t` between two times. -/
noncomputable def uIccInf (f : C(T, E)) (s t : T) : E :=
  sInf (f '' uIcc s t)

theorem uIccInf_def (f : C(T, E)) (s t : T) : f.uIccInf s t = sInf (f '' uIcc s t) := (rfl)

/-- The infimum between two times does not depend on their order. -/
theorem uIccInf_comm (f : C(T, E)) (s t : T) : f.uIccInf s t = f.uIccInf t s := by
  rw [uIccInf_def, uIccInf_def, uIcc_comm]

@[simp]
theorem uIccInf_self (f : C(T, E)) (s : T) : f.uIccInf s s = f s := by
  simp [uIccInf_def]

theorem uIccInf_of_le (f : C(T, E)) {s t : T} (h : s ≤ t) :
    f.uIccInf s t = sInf (f '' Icc s t) := by
  rw [uIccInf_def, uIcc_of_le h]

/-- If `f` attains its minimum between `s` and `t` at `r`, then its infimum there is `f r`. -/
theorem _root_.IsMinOn.uIccInf_eq {f : C(T, E)} {s t r : T} (h : IsMinOn f (uIcc s t) r)
    (hr : r ∈ uIcc s t) : f.uIccInf s t = f r :=
  h.csInf_eq hr

/-- Reparametrizing time by a continuous map can only lower the infimum between two times. -/
theorem uIccInf_comp_le {S : Type*} [ConditionallyCompleteLinearOrder S] [DenselyOrdered S]
    [TopologicalSpace S] [OrderTopology S] [OrderClosedTopology T] [OrderTopology E]
    (f : C(T, E)) (φ : C(S, T)) (a b : S) :
    (f.comp φ).uIccInf a b ≤ f.uIccInf (φ a) (φ b) := by
  rw [uIccInf_def, uIccInf_def]
  -- By the intermediate value theorem, `φ` covers the interval between `φ a` and `φ b`.
  refine csInf_le_csInf (isCompact_uIcc.image (f.comp φ).continuous).bddBelow
    (nonempty_uIcc.image f) ?_
  rw [coe_comp, image_comp]
  exact image_mono (intermediate_value_uIcc φ.continuous.continuousOn)

/-- The infimum of a map reparametrized by a continuous nondecreasing `φ` is the infimum between the
reparametrized times. -/
theorem uIccInf_comp_of_monotone {S : Type*} [ConditionallyCompleteLinearOrder S]
    [DenselyOrdered S] [TopologicalSpace S] [OrderTopology S] [OrderClosedTopology T]
    (f : C(T, E)) {φ : C(S, T)} (hφ : Monotone φ) (a b : S) :
    (f.comp φ).uIccInf a b = f.uIccInf (φ a) (φ b) := by
  rw [uIccInf_def, uIccInf_def, coe_comp, image_comp,
    φ.continuous.continuousOn.image_uIcc_of_monotoneOn (hφ.monotoneOn _)]

/-- The infimum of a map observed from time `s` on is the infimum between the shifted times. -/
@[simp]
theorem uIccInf_comp_addLeft [AddCommMonoid T] [IsOrderedCancelAddMonoid T] [ExistsAddOfLE T]
    [SeparatelyContinuousAdd T] (f : C(T, E)) (s a b : T) :
    (f.comp (.addLeft s)).uIccInf a b = f.uIccInf (s + a) (s + b) := by
  rw [uIccInf_def, uIccInf_def, coe_comp, image_comp, coe_addLeft, uIcc, uIcc, image_const_add_Icc,
    min_add_add_left, max_add_add_left]

/-- The infimum of a path stopped at time `s` is the infimum between the stopped times. -/
@[simp]
theorem uIccInf_stopAt [OrderClosedTopology T] (s : T) (f : C(T, E)) (a b : T) :
    (TauCeti.stopAt s f).uIccInf a b = f.uIccInf (min a s) (min b s) := by
  have h : (min · s) '' uIcc a b = uIcc (min a s) (min b s) := by
    have hmono : Monotone (min · s) := fun _ _ h ↦ min_le_min_right s h
    refine (hmono.monotoneOn _).image_uIcc_subset.antisymm fun r hr ↦ ?_
    rw [uIcc, ← inf_inf_distrib_right, ← inf_sup_right] at hr
    have hrs : r ≤ s := hr.2.trans (min_le_right _ _)
    refine ⟨max r (min a b), ⟨le_max_right _ _,
      max_le (hr.2.trans (min_le_left _ _)) min_le_max⟩, ?_⟩
    dsimp only
    rcases le_total (min a b) r with hr' | hr'
    · rw [max_eq_left hr', min_eq_left hrs]
    · rw [max_eq_right hr']
      exact hr.1.antisymm (le_min hr' hrs)
  rw [uIccInf_def, uIccInf_def, ← h, image_image]
  simp only [TauCeti.stopAt_apply]

variable [CompactIccSpace T] [OrderTopology E]

/-- The infimum of `f` between two times is attained. -/
theorem exists_mem_uIcc_eq_uIccInf (f : C(T, E)) (s t : T) :
    ∃ r ∈ uIcc s t, f r = f.uIccInf s t :=
  (isCompact_uIcc.image f.continuous).sInf_mem (nonempty_uIcc.image f)

/-- The infimum of `f` between two times is the greatest lower bound of its values there. -/
@[simp]
theorem le_uIccInf_iff {f : C(T, E)} {s t : T} {a : E} :
    a ≤ f.uIccInf s t ↔ ∀ r ∈ uIcc s t, a ≤ f r := by
  rw [uIccInf_def, le_csInf_iff (isCompact_uIcc.image f.continuous).bddBelow
    (nonempty_uIcc.image f), forall_mem_image]

theorem uIccInf_le (f : C(T, E)) {s t r : T} (hr : r ∈ uIcc s t) : f.uIccInf s t ≤ f r :=
  le_uIccInf_iff.1 le_rfl r hr

theorem uIccInf_le_left (f : C(T, E)) (s t : T) : f.uIccInf s t ≤ f s :=
  f.uIccInf_le left_mem_uIcc

theorem uIccInf_le_right (f : C(T, E)) (s t : T) : f.uIccInf s t ≤ f t :=
  f.uIccInf_le right_mem_uIcc

/-- The infimum over a larger interval is smaller. -/
theorem uIccInf_le_uIccInf (f : C(T, E)) {s t s' t' : T} (h : uIcc s t ⊆ uIcc s' t') :
    f.uIccInf s' t' ≤ f.uIccInf s t :=
  le_uIccInf_iff.2 fun _ hr ↦ f.uIccInf_le (h hr)

/-- The infimum between `s` and `u` is at least the smaller of the infima between `s` and `t` and
between `t` and `u`, for all `s, t, u`. -/
theorem min_uIccInf_le_uIccInf (f : C(T, E)) (s t u : T) :
    min (f.uIccInf s t) (f.uIccInf t u) ≤ f.uIccInf s u := by
  refine le_uIccInf_iff.2 fun r hr ↦ ?_
  rcases uIcc_subset_uIcc_union_uIcc hr with hr | hr
  · exact (min_le_left _ _).trans (f.uIccInf_le hr)
  · exact (min_le_right _ _).trans (f.uIccInf_le hr)

/-- For `t` between `s` and `u`, the infimum between `s` and `u` is the smaller of the infima
between `s` and `t` and between `t` and `u`. -/
theorem uIccInf_eq_min_of_mem_uIcc (f : C(T, E)) {s t u : T} (ht : t ∈ uIcc s u) :
    f.uIccInf s u = min (f.uIccInf s t) (f.uIccInf t u) :=
  le_antisymm (le_min (f.uIccInf_le_uIccInf (uIcc_subset_uIcc_left ht))
    (f.uIccInf_le_uIccInf (uIcc_subset_uIcc_right ht))) (f.min_uIccInf_le_uIccInf s t u)

variable [OrderClosedTopology T]

/-- The infimum of a continuous map on the interval between two times depends continuously on the
map, for the compact-open topology, and on both times. -/
theorem continuous_uIccInf : Continuous fun p : C(T, E) × T × T ↦ p.1.uIccInf p.2.1 p.2.2 := by
  simp only [uIccInf_def]
  -- Each time has a compact interval `[l, u]` as a neighbourhood, so `T` is locally compact.
  have hnhds (t : T) : ∃ l u, ∀ᶠ r in 𝓝 t, r ∈ Icc l u :=
    let ⟨u, hu⟩ := isBounded_le_nhds t
    let ⟨l, hl⟩ := isBounded_ge_nhds t
    ⟨l, u, hl.and hu⟩
  have : WeaklyLocallyCompactSpace T := ⟨fun t ↦
    let ⟨l, u, h⟩ := hnhds t
    ⟨Icc l u, isCompact_Icc, h⟩⟩
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  -- Near `p`, both times lie in a common compact interval `[l, u]`, and clamping `[l, u]` onto the
  -- interval between the two times turns the infimum into one over the fixed set `[l, u]`.
  obtain ⟨l₁, u₁, h₁⟩ := hnhds p.2.1
  obtain ⟨l₂, u₂, h₂⟩ := hnhds p.2.2
  have hcont : Continuous fun q : C(T, E) × T × T ↦
      sInf ((fun r ↦ q.1 (max (min r (max q.2.1 q.2.2)) (min q.2.1 q.2.2))) '' Icc (min l₁ l₂)
        (max u₁ u₂)) :=
    isCompact_Icc.continuous_sInf (by fun_prop)
  refine hcont.continuousAt.congr ?_
  filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually h₁,
    (continuous_snd.comp continuous_snd).continuousAt.eventually h₂] with q hq₁ hq₂
  rw [← image_image q.1]
  congr 2
  ext r
  refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ ⟨le_max_right _ _, max_le (min_le_right _ _) (min_le_max)⟩,
    fun hr ↦ ⟨r, ⟨?_, ?_⟩, ?_⟩⟩
  · exact (min_le_min hq₁.1 hq₂.1).trans hr.1
  · exact hr.2.trans (max_le_max hq₁.2 hq₂.2)
  · dsimp only
    rw [min_eq_left hr.2, max_eq_left hr.1]

/-- The infimum of a continuous family of maps between continuously varying times is continuous. -/
@[fun_prop]
protected theorem _root_.Continuous.uIccInf {Y : Type*} [TopologicalSpace Y] {f : Y → C(T, E)}
    {a b : Y → T} (hf : Continuous f) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun y ↦ (f y).uIccInf (a y) (b y) :=
  continuous_uIccInf.comp (hf.prodMk (ha.prodMk hb))

/-! ### The running infimum -/

variable [OrderBot T]

private theorem continuous_sInf_image_Iic :
    Continuous fun p : C(T, E) × T ↦ sInf (p.1 '' Iic p.2) := by
  simpa only [uIccInf_def, uIcc_of_le bot_le, Icc_bot] using
    continuous_fst.uIccInf (continuous_const (y := (⊥ : T))) continuous_snd

/-- The **running infimum** `t ↦ inf_{s ≤ t} f s` of a continuous map `f` on a linearly
ordered space with a first time and compact intervals, such as `[0, 1]` or `[0, ∞)`. -/
noncomputable def runningInf (f : C(T, E)) : C(T, E) where
  toFun t := sInf (f '' Iic t)
  continuous_toFun := continuous_sInf_image_Iic.comp (.prodMk_right f)

theorem runningInf_apply (f : C(T, E)) (t : T) : f.runningInf t = sInf (f '' Iic t) := (rfl)

/-- The infimum from the first time to `t` is the running infimum at `t`. -/
@[simp]
theorem uIccInf_bot_left (f : C(T, E)) (t : T) : f.uIccInf ⊥ t = f.runningInf t := by
  rw [uIccInf_def, runningInf_apply, uIcc_of_le bot_le, Icc_bot]

/-- The infimum of `f` up to time `t` is attained. -/
theorem exists_le_apply_eq_runningInf (f : C(T, E)) (t : T) : ∃ s ≤ t, f s = f.runningInf t := by
  simpa [uIcc_of_le] using f.exists_mem_uIcc_eq_uIccInf ⊥ t

/-- The running infimum at time `t` is the greatest lower bound of the values up to time `t`. -/
@[simp]
theorem le_runningInf_iff {f : C(T, E)} {t : T} {a : E} :
    a ≤ f.runningInf t ↔ ∀ s ≤ t, a ≤ f s := by
  rw [← uIccInf_bot_left, le_uIccInf_iff, uIcc_of_le bot_le, Icc_bot]
  simp only [mem_Iic]

/-- The running infimum at time `t` is below `a` exactly when a value up to time `t` is. -/
theorem runningInf_lt_iff {f : C(T, E)} {t : T} {a : E} :
    f.runningInf t < a ↔ ∃ s ≤ t, f s < a := by
  contrapose!
  exact le_runningInf_iff

theorem runningInf_le (f : C(T, E)) {s t : T} (h : s ≤ t) : f.runningInf t ≤ f s :=
  le_runningInf_iff.1 le_rfl s h

theorem antitone_runningInf (f : C(T, E)) : Antitone f.runningInf := fun _ _ h ↦
  le_runningInf_iff.2 fun _ hs ↦ f.runningInf_le (hs.trans h)

/-- The running infimum at the first time is the first value. -/
@[simp]
theorem runningInf_bot (f : C(T, E)) : f.runningInf ⊥ = f ⊥ := by
  simp [runningInf_apply]

/-- The running infimum of a path on `[0, 1]` at time `0` is the first value. -/
@[simp]
theorem runningInf_zero (f : C(I, E)) : f.runningInf 0 = f 0 :=
  (f.runningInf_le le_rfl).antisymm <| le_runningInf_iff.2 fun _ hs ↦
    (congrArg f (hs.antisymm nonneg')).ge

/-- A path is its own running infimum exactly when it is nonincreasing. -/
@[simp]
theorem runningInf_eq_self_iff {f : C(T, E)} : f.runningInf = f ↔ Antitone f :=
  ⟨fun h ↦ h ▸ f.antitone_runningInf, fun h ↦ ext fun _ ↦
    (f.runningInf_le le_rfl).antisymm (le_runningInf_iff.2 fun _ hs ↦ h hs)⟩

@[simp]
theorem runningInf_runningInf (f : C(T, E)) : f.runningInf.runningInf = f.runningInf :=
  runningInf_eq_self_iff.2 f.antitone_runningInf

@[simp]
theorem runningInf_const (a : E) : (const T a).runningInf = const T a :=
  runningInf_eq_self_iff.2 antitone_const

/-- The running infimum depends continuously on the path, for the compact-open topology. -/
@[fun_prop]
theorem continuous_runningInf : Continuous (runningInf : C(T, E) → C(T, E)) :=
  continuous_of_continuous_uncurry _ continuous_sInf_image_Iic

end ContinuousMap

namespace TauCeti

/-- **Running minima and linear interpolation.** If no step of `f 0, …, f n` goes down by more than
`c ≥ 0`, the running infimum of the linear interpolation of `f` is at uniform distance at most `c`
from the linear interpolation of the running minima `min_{j ≤ k} f j`. -/
theorem dist_runningInf_interpolate_le {n : ℕ} {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k < n, f k - c ≤ f (k + 1)) :
    dist (interpolate n f).runningInf
      (interpolate n fun k ↦ (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one f) ≤ c := by
  set m : ℕ → ℝ := fun k ↦ (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one f
  have hm {k j : ℕ} (hj : j ≤ k) : m k ≤ f j :=
    Finset.inf'_le _ (Finset.mem_range_succ_iff.2 hj)
  refine (ContinuousMap.dist_le hc).2 fun t ↦ ?_
  -- Both values lie between `m k - c` and `m k`, for the last grid point `k / n` up to `t`.
  set k := ⌊(n : ℝ) * t⌋₊
  obtain ⟨hkt, htk⟩ := unitInterval.natCast_mul_mem_Ico_floor n t
  have hf {j : ℕ} (hjn : j ≤ n) (hjk : j ≤ k + 1) : m k - c ≤ f j := by
    rcases hjk.lt_or_eq with hjk | rfl
    · exact (sub_le_self _ hc).trans (hm (Nat.lt_succ_iff.1 hjk))
    · exact (sub_le_sub_right (hm le_rfl) c).trans (h k hjn)
  have hle {i : ℕ} {s : I} (hs : s ≤ t) (hi : |(n : ℝ) * s - i| < 1) : i ≤ k + 1 := by
    have hst : (n : ℝ) * s ≤ n * t := mul_le_mul_of_nonneg_left hs n.cast_nonneg
    have hik : (i : ℝ) < k + 2 := by linarith [(abs_lt.1 hi).1]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast hik)
  have hinf : (interpolate n f).runningInf t ∈ Icc (m k - c) (m k) := by
    refine ⟨ContinuousMap.le_runningInf_iff.2 fun s hs ↦ (convex_Ici _).interpolate_apply_mem
      fun i hin hi ↦ hf hin (hle hs hi), ?_⟩
    obtain ⟨j, hj, hjm⟩ : ∃ j ∈ Finset.range (k + 1), m k = f j :=
      Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one f
    have hjk : j ≤ k := Finset.mem_range_succ_iff.1 hj
    have hjn := hjk.trans (Nat.floor_le_of_le (mul_le_of_le_one_right n.cast_nonneg (le_one t)))
    rw [hjm, ← interpolate_projIcc_div f hjn]
    refine ContinuousMap.runningInf_le _
      ((monotone_projIcc _ (div_le_of_le_mul₀ n.cast_nonneg (nonneg t) ?_)).trans_eq
        (projIcc_val _ t))
    exact (Nat.cast_le.2 hjk).trans (hkt.trans_eq (mul_comm _ _))
  have hint : interpolate n m t ∈ Icc (m k - c) (m k) := by
    refine (convex_Icc _ _).interpolate_apply_mem fun i hin hi ↦ ⟨?_, ?_⟩
    · exact Finset.le_inf' _ _ fun j hj ↦
        have hji := Finset.mem_range_succ_iff.1 hj
        hf (hji.trans hin) (hji.trans (hle le_rfl hi))
    · refine Finset.inf'_mono f (Finset.range_mono (Nat.succ_le_succ ?_)) _
      have hki : (k : ℝ) < i + 1 := by linarith [(abs_lt.1 hi).2]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast hki)
  simpa using Real.dist_le_of_mem_Icc hinf hint

end TauCeti
