/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.EMetricSpace.Weak
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Topology.UniformSpace.Complete

/-!
# Lipschitz maps from extended metric spaces

This file gives a real-valued Lipschitz estimate for the extended distance from a fixed point,
records non-expansiveness (`edist` contraction) of `ENNReal.toReal` and `ENNReal.ofReal`
(`ENNReal.edist_toReal_le`, `ENNReal.edist_ofReal_le`; stated directly in terms of `edist` because
`ℝ≥0∞` carries `WeakEMetricSpace` rather than `PseudoEMetricSpace`), computes the extended distance
between the images of nonnegative reals (`ENNReal.edist_ofReal`), shows that the inclusion of a
subset into a larger subset is `1`-Lipschitz, shows that a binary operation whose extended
distances are bounded by the sum of those of its arguments is `2`-Lipschitz on the product
(`LipschitzWith.uncurry_of_edist_le_add`), records that a Lipschitz bound on a set only depends on
the values there (`LipschitzOnWith.congr`), records that a map Lipschitz on a set is locally
Lipschitz on that set (`LipschitzOnWith.locallyLipschitzOn`), covers any separable set on which a
map is locally Lipschitz by countably many open sets on whose intersections with the set the map is
Lipschitz (`LocallyLipschitzOn.exists_open_cover_lipschitzOnWith`), and shows
(`LocallyLipschitzOn.comp`), also for outer maps locally Lipschitz only on a set containing the
image, that composing a function locally Lipschitz on a set with a locally Lipschitz map keeps it
locally Lipschitz on that set.

`LipschitzWith.pi` assembles maps into a finite product with the sup extended metric from a
common coordinate bound, and `LipschitzWith.piMap` applies this bound to `Pi.map`.
The iterates of a map that is `K`-Lipschitz on a set it maps into itself are `K ^ n`-Lipschitz
there (`LipschitzOnWith.iterate`).

`LipschitzOnWith.closure_of_continuousWithinAt` extends a Lipschitz bound to the closure when
continuity is supplied only at the added points. `LipschitzOnWith.Icc_of_Ico` specializes this
to a half-open real interval. `LipschitzOnWith.edist_apply_min_le` controls a backward time clamp.

Completeness gives a limit as a Lipschitz curve approaches the right endpoint from the left
(`LipschitzOnWith.exists_tendsto_nhdsLT`). The extended distance to that limit is bounded by
`L * edist s T` (`LipschitzOnWith.edist_le_mul_edist_of_tendsto_nhdsLT`), and in a pseudometric
space the real distance is bounded by `L * (T - s)`
(`LipschitzOnWith.dist_le_mul_sub_of_tendsto_nhdsLT`).

The declaration `TauCeti.lipschitzWith_toReal_edist` and its proof follow
[Mathlib pull request #41839](https://github.com/leanprover-community/mathlib4/pull/41839),
available under Apache 2.0.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- Distance from a fixed point, converted to a real number, is `1`-Lipschitz. -/
theorem lipschitzWith_toReal_edist {X : Type*} [PseudoEMetricSpace X] (a : X) :
    LipschitzWith 1 (fun x ↦ (edist a x).toReal) := by
  -- At finite distance the triangle inequality transfers to real numbers, since then
  -- `edist a x = ∞` whenever `edist a y = ∞`.
  have key {x y : X} (hxy : edist x y ≠ ∞) :
      (edist a x).toReal - (edist a y).toReal ≤ (edist x y).toReal := by
    refine sub_le_iff_le_add'.2 (ENNReal.toReal_le_add_of_top_imp_top
      ((edist_triangle a y x).trans_eq (by rw [edist_comm y x])) (fun hay ↦ ?_) (absurd · hxy))
    simpa [hay, hxy] using edist_triangle a x y
  refine LipschitzWith.of_edist_le fun x y ↦ ?_
  rcases eq_or_ne (edist x y) ∞ with hxy | hxy
  · simp [hxy]
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_of_le_toReal (abs_sub_le_iff.2 ⟨key hxy, ?_⟩)
  simpa only [edist_comm y x] using key (x := y) (y := x) (by rwa [edist_comm])

end TauCeti

/-- A binary operation that moves by at most the sum of the moves of its two arguments,
`edist (f a b) (f a' b') ≤ edist a a' + edist b b'`, is `2`-Lipschitz as a map on the product. -/
theorem LipschitzWith.uncurry_of_edist_le_add {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {f : α → β → γ}
    (h : ∀ a b a' b', edist (f a b) (f a' b') ≤ edist a a' + edist b b') :
    LipschitzWith 2 (Function.uncurry f) := by
  simpa only [one_add_one_eq_two] using
    LipschitzWith.uncurry (fun b ↦ .of_edist_le fun a a' ↦ by simpa using h a b a' b)
      (fun a ↦ .of_edist_le fun b b' ↦ by simpa using h a b a b')

/-- A family of `K`-Lipschitz maps with a common domain gives a `K`-Lipschitz map into the
finite product with the sup extended metric. -/
protected theorem LipschitzWith.pi {ι α : Type*} [Fintype ι] [PseudoEMetricSpace α]
    {Y : ι → Type*} [∀ i, PseudoEMetricSpace (Y i)] {K : ℝ≥0} {f : ∀ i, α → Y i}
    (hf : ∀ i, LipschitzWith K (f i)) : LipschitzWith K (fun x i ↦ f i x) :=
  fun x y ↦ edist_pi_le_iff.mpr fun i ↦ hf i x y

/-- If each coordinate map is `K`-Lipschitz, then `Pi.map` is `K`-Lipschitz for the
sup extended metrics on the finite products. -/
protected theorem LipschitzWith.piMap {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    [∀ i, PseudoEMetricSpace (X i)] [∀ i, PseudoEMetricSpace (Y i)]
    {K : ℝ≥0} {f : ∀ i, X i → Y i} (hf : ∀ i, LipschitzWith K (f i)) :
    LipschitzWith K (Pi.map f) :=
  LipschitzWith.pi fun i ↦ by
    simpa only [Pi.map_apply, Function.comp_def, Function.eval_apply, mul_one] using
      (hf i).comp (LipschitzWith.eval i)

/-- The iterates of a map that is `K`-Lipschitz on a set it maps into itself are
`K ^ n`-Lipschitz on that set. This is the version of `LipschitzWith.iterate` on a set. -/
protected theorem LipschitzOnWith.iterate {X : Type*} [PseudoEMetricSpace X] {f : X → X}
    {K : ℝ≥0} {s : Set X} (hf : LipschitzOnWith K f s) (hsf : MapsTo f s s) :
    ∀ n : ℕ, LipschitzOnWith (K ^ n) f^[n] s
  | 0 => by simpa only [pow_zero, Function.iterate_zero] using LipschitzWith.id.lipschitzOnWith
  | n + 1 => by
    rw [pow_succ, Function.iterate_succ]
    exact (hf.iterate hsf n).comp hf hsf

/-- A Lipschitz bound extends to the closure if the prescribed values at the added points are
continuous limits from the original set. Continuity on the original set follows from the bound. -/
theorem LipschitzOnWith.closure_of_continuousWithinAt {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {s : Set X} {L : ℝ≥0}
    (hf : LipschitzOnWith L f s)
    (hc : ∀ x ∈ closure s \ s, ContinuousWithinAt f s x) :
    LipschitzOnWith L f (closure s) := by
  have hcont (x : X) (hx : x ∈ closure s) : ContinuousWithinAt f s x := by
    by_cases hxs : x ∈ s
    · exact hf.continuousOn x hxs
    · exact hc x ⟨hx, hxs⟩
  exact hf.closure (continuousOn_closure_inter_setOf.mono fun x hx ↦ ⟨hx, hcont x hx⟩)

/-- A Lipschitz bound on `[a, b)` extends to `[a, b]` when the value at `b` is its left limit.
The closed interval may be empty or a singleton. -/
theorem LipschitzOnWith.Icc_of_Ico {Y : Type*} [PseudoEMetricSpace Y] {f : ℝ → Y}
    {a b : ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f (Ico a b))
    (hb : ContinuousWithinAt f (Iio b) b) : LipschitzOnWith L f (Icc a b) := by
  by_cases hab : a < b
  · rw [← closure_Ico hab.ne]
    apply hf.closure_of_continuousWithinAt
    intro t ht
    have htb : t = b := by
      rw [closure_Ico hab.ne] at ht
      exact le_antisymm ht.1.2 (not_lt.mp fun h ↦ ht.2 ⟨ht.1.1, h⟩)
    subst t
    exact hb.mono Ico_subset_Iio_self
  · intro x hx y hy
    have hxy : x = y := by linarith [not_lt.mp hab, hx.1, hx.2, hy.1, hy.2]
    subst y
    simp

/-- A Lipschitz curve into a complete pseudo-emetric space admits a limit at the right endpoint. -/
theorem LipschitzOnWith.exists_tendsto_nhdsLT {Y : Type*} [PseudoEMetricSpace Y]
    [CompleteSpace Y] {a T : ℝ} {f : ℝ → Y} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Ico a T)) (haT : a < T) :
    ∃ p, Tendsto f (𝓝[<] T) (𝓝 p) := by
  rw [← nhdsWithin_Ico_eq_nhdsLT haT]
  apply hf.uniformContinuousOn.exists_tendsto_nhdsWithin
  rw [closure_Ico haT.ne]
  exact ⟨haT.le, le_rfl⟩

/-- The extended distance to a left limit is bounded by the Lipschitz constant times the
extended distance to the endpoint. -/
theorem LipschitzOnWith.edist_le_mul_edist_of_tendsto_nhdsLT {Y : Type*} [PseudoEMetricSpace Y]
    {a T s : ℝ} {f : ℝ → Y} {g : Y} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Ico a T)) (hs : s ∈ Ico a T)
    (hg : Tendsto f (𝓝[<] T) (𝓝 g)) : edist (f s) g ≤ L * edist s T := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] T) (𝓝 T) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.edist hg)
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.edist hid) (Or.inr ENNReal.coe_ne_top))
    (by filter_upwards [Ico_mem_nhdsLT (hs.1.trans_lt hs.2)] with t ht
        exact hf hs ht)

/-- The distance to a left limit is bounded by the Lipschitz constant times the remaining time. -/
theorem LipschitzOnWith.dist_le_mul_sub_of_tendsto_nhdsLT {Y : Type*} [PseudoMetricSpace Y]
    {a T s : ℝ} {f : ℝ → Y} {g : Y} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Ico a T)) (hs : s ∈ Ico a T)
    (hg : Tendsto f (𝓝[<] T) (𝓝 g)) : dist (f s) g ≤ L * (T - s) := by
  have h := hf.edist_le_mul_edist_of_tendsto_nhdsLT hs hg
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hdist : dist (f s) g ≤ L * dist s T := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL dist_nonneg)).1
    simpa only [edist_dist, ENNReal.ofReal_mul hL, ENNReal.ofReal_coe_nnreal] using h
  simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.le), neg_sub] using hdist

/-- A Lipschitz bound on `[a, b]` controls displacement under clamping a time at `a`.
If the time is already at most `a`, the displacement is zero. -/
theorem LipschitzOnWith.edist_apply_min_le {Y : Type*} [PseudoEMetricSpace Y]
    {f : ℝ → Y} {a b t : ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f (Icc a b)) (ht : t ≤ b) :
    edist (f t) (f (min t a)) ≤ L * edist a b := by
  by_cases hta : t ≤ a
  · simp only [min_eq_left hta, edist_self]
    exact zero_le
  · have hat : a ≤ t := le_of_not_ge hta
    have hab : a ≤ b := hat.trans ht
    rw [min_eq_right hat]
    refine (hf ⟨hat, ht⟩ ⟨le_rfl, hab⟩).trans (mul_le_mul' le_rfl ?_)
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hat),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith

/-- The inclusion of a subset into a larger subset is `1`-Lipschitz. -/
protected theorem LipschitzWith.inclusion {α : Type*} [PseudoEMetricSpace α] {s t : Set α}
    (h : s ⊆ t) : LipschitzWith 1 (Set.inclusion h) :=
  LipschitzWith.of_edist_le fun _ _ ↦ le_rfl

/-- A function equal on a set to a Lipschitz function is Lipschitz there. -/
protected theorem LipschitzOnWith.congr {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f g : X → Y} {K : ℝ≥0} {s : Set X}
    (h : LipschitzOnWith K f s) (he : EqOn g f s) :
    LipschitzOnWith K g s := fun x hx y hy ↦ by
  rw [he hx, he hy]
  exact h hx hy

/-- A function that is Lipschitz on `s` is locally Lipschitz on `s`. -/
protected theorem LipschitzOnWith.locallyLipschitzOn {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {K : ℝ≥0} {f : α → β} {s : Set α} (hf : LipschitzOnWith K f s) :
    LocallyLipschitzOn s f :=
  fun _ _ ↦ ⟨K, s, self_mem_nhdsWithin, hf⟩

/-- If `f` is locally Lipschitz on a separable set `s` in an extended pseudometric space (for
instance any set in a second-countable space, by `TopologicalSpace.IsSeparable.of_separableSpace`),
then `s` can be covered by countably many open sets `U n` such that `f` is Lipschitz on each
`s ∩ U n`. -/
theorem LocallyLipschitzOn.exists_open_cover_lipschitzOnWith {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {s : Set α} {f : α → β} (hf : LocallyLipschitzOn s f) (hs : TopologicalSpace.IsSeparable s) :
    ∃ (U : ℕ → Set α) (K : ℕ → ℝ≥0),
      (∀ n, IsOpen (U n)) ∧ s ⊆ ⋃ n, U n ∧ ∀ n, LipschitzOnWith (K n) f (s ∩ U n) := by
  -- The open sets on which `f` is Lipschitz on their intersection with `s`, each with a
  -- Lipschitz constant; the empty set shows that this index type is nonempty.
  let ι := {p : Set α × ℝ≥0 // IsOpen p.1 ∧ LipschitzOnWith p.2 f (s ∩ p.1)}
  have : Nonempty ι := ⟨⟨(∅, 0), isOpen_empty, by simp⟩⟩
  have hcov : s ⊆ ⋃ i : ι, i.val.1 := fun x hx ↦ by
    obtain ⟨K, t, ht, hK⟩ := hf hx
    obtain ⟨U, hU, hxU, hUt⟩ := mem_nhdsWithin.1 ht
    exact mem_iUnion.2 ⟨⟨(U, K), hU, hK.mono fun y hy ↦ hUt ⟨hy.2, hy.1⟩⟩, hxU⟩
  -- A separable set is Lindelöf, since its subtype is second countable.
  have : SecondCountableTopology s := hs.secondCountableTopology
  obtain ⟨g, hg⟩ := (isLindelof_iff_lindelofSpace.2 inferInstance).indexed_countable_subcover
    (fun i : ι ↦ i.val.1) (fun i ↦ i.property.1) hcov
  exact ⟨fun n ↦ (g n).val.1, fun n ↦ (g n).val.2, fun n ↦ (g n).property.1, hg,
    fun n ↦ (g n).property.2⟩

/-- Composing a function locally Lipschitz on `s` with a map locally Lipschitz on a set `t`
containing its image gives a function locally Lipschitz on `s`. -/
protected theorem LocallyLipschitzOn.comp {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {g : β → γ} {f : α → β} {s : Set α}
    {t : Set β} (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f) (hst : MapsTo f s t) :
    LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨Kf, u, hu, hKf⟩ := hf hx
  obtain ⟨Kg, v, hv, hKg⟩ := hg (hst hx)
  refine ⟨Kg * Kf, u ∩ f ⁻¹' v,
    inter_mem hu ((hf.continuousOn x hx).tendsto_nhdsWithin hst hv), ?_⟩
  exact hKg.comp (hKf.mono inter_subset_left) fun _ hy => hy.2

/-- `ENNReal.toReal` does not increase extended distances. Stated directly via `edist` because
`ℝ≥0∞` carries `WeakEMetricSpace` rather than `PseudoEMetricSpace`. -/
theorem ENNReal.edist_toReal_le (a b : ℝ≥0∞) : edist a.toReal b.toReal ≤ edist a b := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rcases eq_or_ne b ∞ with rfl | hb
    · simp
    · rw [(ENNReal.edist_eq_top_iff ∞ b).2 ⟨Ne.symm hb, Or.inl rfl⟩]
      exact le_top
  · rcases eq_or_ne b ∞ with rfl | hb
    · rw [(ENNReal.edist_eq_top_iff a ∞).2 ⟨ha, Or.inr rfl⟩]
      exact le_top
    · rw [← ENNReal.coe_toNNReal_eq_toReal a, ← ENNReal.coe_toNNReal_eq_toReal b,
        NNReal.isometry_coe.edist_eq, ← ENNReal.edist_coe,
        ENNReal.coe_toNNReal ha, ENNReal.coe_toNNReal hb]

/-- The extended distance between the images of two nonnegative reals under `ENNReal.ofReal` is the
absolute value of their difference. -/
theorem ENNReal.edist_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edist (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  rw [ENNReal.edist_eq_max, ← ENNReal.ofReal_sub a hb, ← ENNReal.ofReal_sub b ha,
    ← ENNReal.ofReal_max, abs_eq_max_neg, neg_sub]

/-- `ENNReal.ofReal` does not increase extended distances. Stated directly via `edist` because
`ℝ≥0∞` carries `WeakEMetricSpace` rather than `PseudoEMetricSpace`. -/
theorem ENNReal.edist_ofReal_le (a b : ℝ) :
    edist (ENNReal.ofReal a) (ENNReal.ofReal b) ≤ edist a b := by
  rw [← ENNReal.ofNNReal_toNNReal, ← ENNReal.ofNNReal_toNNReal, ENNReal.edist_coe]
  simpa only [ENNReal.coe_one, one_mul] using Real.lipschitzWith_toNNReal a b
