/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Order.Filter.Extr
import TauCeti.Topology.Semicontinuity.Hemicontinuity

/-!
# Berge's maximum theorem

When the feasible set varies with a parameter, the best attainable value can be continuous
even if no continuous choice of maximizers exists. `TauCeti.argmaxCorr` collects all maximizers
of a payoff in a preorder. For payoffs in a linear order, upper semicontinuity on a nonempty
compact fibre gives a nonempty compact set of maximizers.

For a real payoff continuous on the graph of a correspondence with nonempty compact values,
`TauCeti.berge_maximum_theorem` gives continuity of the value `fun x ↦ sSup (f x '' φ x)` and
upper hemicontinuity of the maximizers at any point of upper and lower hemicontinuity of the
correspondence. Neither space needs a separation axiom.

For payoffs in a conditionally complete linear order, we prove lower and upper semicontinuity
of the value, persistence of strict upper bounds and upper hemicontinuity of the argmax.
For continuity of the value we also assume the order topology. Only the fibre at the given
point needs to be compact, and continuity within the graph is needed only at points of that fibre
(`UpperHemicontinuousAt.continuousAt_sSup_image`). An empty fibre there forces all nearby
fibres to be empty by upper hemicontinuity.

## References

* C. Berge, *Espaces topologiques et fonctions multivoques* (1959).
* K. C. Border, *Introduction to Correspondences* (2016), Propositions 33 and 34 and the
  Berge Maximum Theorem, pp. 12–13, for the metric case.
-/

public section

open Set Filter Topology

namespace TauCeti

section

variable {α β γ : Type*} {φ : α → Set β} {f : α → β → γ} {x : α}
  [TopologicalSpace β] [LinearOrder γ]

/-- An upper semicontinuous payoff on a nonempty compact fibre has a maximizer. -/
theorem _root_.IsCompact.nonempty_argmaxCorr (hc : IsCompact (φ x)) (hne : (φ x).Nonempty)
    (hf : UpperSemicontinuousOn (f x) (φ x)) : (argmaxCorr φ f x).Nonempty := by
  simpa only [Set.Nonempty, mem_argmaxCorr_iff] using hf.exists_isMaxOn hne hc

/-- The maximizers of an upper semicontinuous payoff on a compact fibre form a compact set. -/
theorem _root_.IsCompact.argmaxCorr (hc : IsCompact (φ x))
    (hf : UpperSemicontinuousOn (f x) (φ x)) : IsCompact (argmaxCorr φ f x) := by
  rcases (φ x).eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨y, hy, hm⟩ := hf.exists_isMaxOn hne hc
  have hlevel := hm.dual.minimizers_eq_sublevel hy
  simp only [isMinOn_dual_iff, isMaxOn_iff, Function.comp_apply,
    OrderDual.toDual_le_toDual] at hlevel
  rw [argmaxCorr_def, hlevel]
  simpa only [Set.inter_def, mem_preimage, mem_Ici] using
    hf.isCompact_inter_preimage_Ici hc (f x y)

end

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
  {φ : α → Set β}

section

variable {γ : Type*} [ConditionallyCompleteLinearOrder γ] {f : α → β → γ} {x₀ : α}

/-- Suppose the correspondence is lower hemicontinuous at `x₀` with nonempty fibre there
and the payoffs are bounded above on each nearby fibre. Lower semicontinuity of the payoff
within the graph at each point above `x₀` gives lower semicontinuity of the value at `x₀`. -/
theorem _root_.LowerHemicontinuousAt.lowerSemicontinuousAt_sSup_image
    (hl : LowerHemicontinuousAt φ x₀) (hne : (φ x₀).Nonempty)
    (hb : ∀ᶠ x in 𝓝 x₀, BddAbove (f x '' φ x))
    (hf : ∀ y ∈ φ x₀, LowerSemicontinuousWithinAt (Function.uncurry f)
      {p : α × β | p.2 ∈ φ p.1} (x₀, y)) :
    LowerSemicontinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ := by
  intro c hc
  obtain ⟨_, ⟨y, hy, rfl⟩, hcy⟩ := exists_lt_of_lt_csSup (hne.image (f x₀)) hc
  filter_upwards [hb, hl.eventually_exists_mem hy (hf y hy c hcy)] with x hx hz
  obtain ⟨z, hz, hcz⟩ := hz
  exact hcz.trans_le (le_csSup hx (mem_image_of_mem _ hz))

/-- At a compact fibre of an upper hemicontinuous correspondence, a strict upper bound
on the value persists for every nearby feasible payoff if the payoff is upper semicontinuous
within the graph at each point of that fibre. -/
theorem _root_.UpperHemicontinuousAt.eventually_image_subset_Iio_of_sSup_lt
    (hu : UpperHemicontinuousAt φ x₀) (hc : IsCompact (φ x₀))
    (hf : ∀ y ∈ φ x₀, UpperSemicontinuousWithinAt (Function.uncurry f)
      {p : α × β | p.2 ∈ φ p.1} (x₀, y))
    {b : γ} (hb : sSup (f x₀ '' φ x₀) < b) : ∀ᶠ x in 𝓝 x₀, f x '' φ x ⊆ Iio b := by
  simp only [subset_def, forall_mem_image, mem_Iio]
  have hbd := (upperSemicontinuousOn_fiber hf).bddAbove_of_isCompact hc
  exact hu.eventually_forall_mem (P := fun p ↦ f p.1 p.2 < b) hc fun y hy ↦
    hf y hy b ((le_csSup hbd (mem_image_of_mem _ hy)).trans_lt hb)

/-- Suppose the correspondence is upper hemicontinuous at `x₀` with compact fibre there and
nonempty fibres nearby. Upper semicontinuity of the payoff within the graph at each point
above `x₀` gives upper semicontinuity of the value at `x₀`. -/
theorem _root_.UpperHemicontinuousAt.upperSemicontinuousAt_sSup_image
    (hu : UpperHemicontinuousAt φ x₀) (hc : IsCompact (φ x₀))
    (hne : ∀ᶠ x in 𝓝 x₀, (φ x).Nonempty)
    (hf : ∀ y ∈ φ x₀, UpperSemicontinuousWithinAt (Function.uncurry f)
      {p : α × β | p.2 ∈ φ p.1} (x₀, y)) :
    UpperSemicontinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ := by
  intro c h
  obtain ⟨b, hb, d, hdc, hsep⟩ := h.exists_disjoint_Iio_Ioi
  filter_upwards [hne, hu.eventually_image_subset_Iio_of_sSup_lt hc hf hb] with x hx hxb
  refine (csSup_le (hx.image (f x)) ?_).trans_lt hdc
  exact fun z hz ↦ le_of_forall_gt (hsep z (mem_Iio.mp (hxb hz)))

/-- If the correspondence is upper and lower hemicontinuous at `x₀` with a compact, possibly
empty fibre there, continuity of the payoff within the graph at each point above `x₀` implies
continuity of the value at `x₀`. -/
theorem _root_.UpperHemicontinuousAt.continuousAt_sSup_image
    [TopologicalSpace γ] [OrderTopology γ] (hu : UpperHemicontinuousAt φ x₀)
    (hl : LowerHemicontinuousAt φ x₀) (hc : IsCompact (φ x₀))
    (hf : ∀ y ∈ φ x₀, ContinuousWithinAt (Function.uncurry f)
      {p : α × β | p.2 ∈ φ p.1} (x₀, y)) :
    ContinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ := by
  rcases (φ x₀).eq_empty_or_nonempty with he | hne
  · refine EventuallyEq.continuousAt (y := sSup (∅ : Set γ)) ?_
    filter_upwards [hu.forall_isOpen ∅ isOpen_empty he.subset] with x hx
    simp [subset_empty_iff.mp hx]
  have hnear := lowerHemicontinuousAt_iff.mp hl univ isOpen_univ (by rwa [inter_univ])
  simp only [inter_univ] at hnear
  have hupper y hy := (hf y hy).upperSemicontinuousWithinAt
  have hbd : ∀ᶠ x in 𝓝 x₀, BddAbove (f x '' φ x) := by
    rcases isTop_or_exists_gt (sSup (f x₀ '' φ x₀)) with htop | ⟨b, hb⟩
    · exact Eventually.of_forall fun _ ↦ ⟨_, fun z _ ↦ htop z⟩
    · exact (hu.eventually_image_subset_Iio_of_sSup_lt hc hupper hb).mono
        fun _ hx ↦ bddAbove_Iio.mono hx
  exact continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨hl.lowerSemicontinuousAt_sSup_image hne hbd
      (fun y hy ↦ (hf y hy).lowerSemicontinuousWithinAt),
      hu.upperSemicontinuousAt_sSup_image hc hnear hupper⟩

/-- Upper hemicontinuity of the feasible set passes to the maximizers at a compact fibre
if the payoff is upper semicontinuous within the graph at each point of that fibre and
the value is lower semicontinuous at the given parameter. -/
theorem _root_.UpperHemicontinuousAt.argmaxCorr (hu : UpperHemicontinuousAt φ x₀)
    (hc : IsCompact (φ x₀))
    (hf : ∀ y ∈ φ x₀, UpperSemicontinuousWithinAt (Function.uncurry f)
      {p : α × β | p.2 ∈ φ p.1} (x₀, y))
    (hv : LowerSemicontinuousAt (fun x ↦ sSup (f x '' φ x)) x₀) :
    UpperHemicontinuousAt (argmaxCorr φ f) x₀ := by
  refine .of_forall_isOpen fun G hG hsub ↦ ?_
  rw [((upperSemicontinuousOn_fiber hf).bddAbove_of_isCompact hc).argmaxCorr_eq_setOf_sSup_le]
    at hsub
  suffices ∀ᶠ x in 𝓝 x₀, ∀ y ∈ φ x, y ∈ TauCeti.argmaxCorr φ f x → y ∈ G from
    this.mono fun x hx y hy ↦ hx y (argmaxCorr_subset hy) hy
  refine hu.eventually_forall_mem (P := fun p ↦ p.2 ∈ TauCeti.argmaxCorr φ f p.1 → p.2 ∈ G) hc
    fun y hy ↦ ?_
  by_cases hyG : y ∈ G
  · exact (continuousWithinAt_snd.tendsto.eventually (hG.mem_nhds hyG)).mono fun _ hp _ ↦ hp
  -- Outside G a strict gap separates the payoff from the value, and persists on the graph.
  have hlt : f x₀ y < sSup (f x₀ '' φ x₀) := lt_of_not_ge fun h ↦ hyG (hsub ⟨hy, h⟩)
  obtain ⟨b, hfb, c, hcv, hsep⟩ := hlt.exists_disjoint_Iio_Ioi
  filter_upwards [hf y hy b hfb, continuousWithinAt_fst.tendsto.eventually (hv c hcv)]
    with p hp hp' hm
  exact ((hsep _ hp _ hp').ne (sSup_image_eq_of_mem_argmaxCorr hm).symm).elim

end

variable {f : α → β → ℝ} {x₀ : α}

/-- **Berge's maximum theorem.** For nonempty compact feasible sets and a payoff continuous
on their graph, upper and lower hemicontinuity at a point imply continuity of the maximum
value and upper hemicontinuity of the argmax there, with a nonempty compact set of maximizers. -/
theorem berge_maximum_theorem (hne : ∀ x, (φ x).Nonempty) (hcpt : ∀ x, IsCompact (φ x))
    (hf : ContinuousOn (fun p : α × β ↦ f p.1 p.2) {p | p.2 ∈ φ p.1})
    (hu : UpperHemicontinuousAt φ x₀) (hl : LowerHemicontinuousAt φ x₀) :
    ContinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ ∧ UpperHemicontinuousAt (argmaxCorr φ f) x₀ ∧
      (argmaxCorr φ f x₀).Nonempty ∧ IsCompact (argmaxCorr φ f x₀) := by
  -- The payoff on pairs is `Function.uncurry f`. At `(x₀, y)` graph membership is `y ∈ φ x₀`.
  have hbase y hy := hf (x₀, y) hy
  have hv := hu.continuousAt_sSup_image hl (hcpt x₀) hbase
  have hupper y hy := (hbase y hy).upperSemicontinuousWithinAt
  have hslice := upperSemicontinuousOn_fiber hupper
  exact ⟨hv, hu.argmaxCorr (hcpt x₀) hupper hv.lowerSemicontinuousAt,
    (hcpt x₀).nonempty_argmaxCorr (hne x₀) hslice, (hcpt x₀).argmaxCorr hslice⟩

end TauCeti
