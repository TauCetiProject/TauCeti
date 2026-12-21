/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Topology.Semicontinuity.Hemicontinuity

/-!
# Berge's maximum theorem

When the feasible set varies with a parameter, the best attainable value can be continuous
even if no continuous choice of maximizers exists. `TauCeti.argmaxCorr` keeps all maximizers,
while `TauCeti.supValue` records the supremum of the feasible payoffs.
For a correspondence with nonempty compact values, `TauCeti.berge_maximum_theorem` gives
continuity of the value and upper hemicontinuity of the maximizers at any point of upper and
lower hemicontinuity. The real payoff need only be continuous on the graph. Neither space
needs a separation axiom.

For continuity of the value alone, only the fibre at the given point needs to be compact,
and continuity within the graph is needed only at points of that fibre
(`UpperHemicontinuousAt.continuousAt_supValue`). An empty fibre there forces all nearby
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

variable {α β : Type*} {φ : α → Set β} {f : α → β → ℝ} {x : α} {y : β}

/-- The feasible points at which the payoff attains its maximum at parameter `x`. -/
def argmaxCorr (φ : α → Set β) (f : α → β → ℝ) (x : α) : Set β :=
  {y ∈ φ x | ∀ z ∈ φ x, f x z ≤ f x y}

/-- The argmax consists of the feasible points whose payoffs dominate all feasible payoffs. -/
theorem argmaxCorr_def (φ : α → Set β) (f : α → β → ℝ) (x : α) :
    argmaxCorr φ f x = {y ∈ φ x | ∀ z ∈ φ x, f x z ≤ f x y} := (rfl)

/-- Membership requires feasibility as well as maximality. -/
@[simp] theorem mem_argmaxCorr_iff :
    y ∈ argmaxCorr φ f x ↔ y ∈ φ x ∧ IsMaxOn (f x) (φ x) y := by
  rw [argmaxCorr_def, mem_ofPred_eq, isMaxOn_iff]

/-- The argmax is empty exactly when there is no feasible maximizer. -/
theorem argmaxCorr_eq_empty_iff :
    argmaxCorr φ f x = ∅ ↔ ¬ ∃ y ∈ φ x, IsMaxOn (f x) (φ x) y := by
  simp only [← not_nonempty_iff_eq_empty, Set.Nonempty, mem_argmaxCorr_iff]

/-- An empty feasible set has no maximizers. -/
@[simp] theorem argmaxCorr_eq_empty (h : φ x = ∅) : argmaxCorr φ f x = ∅ := by
  simp [argmaxCorr_eq_empty_iff, h]

/-- The value function of a real payoff. It uses the real supremum, which is zero for an
empty or unbounded-above image. -/
noncomputable def supValue (φ : α → Set β) (f : α → β → ℝ) (x : α) : ℝ :=
  sSup (f x '' φ x)

/-- Evaluate the value function on the feasible set at `x`. -/
@[simp] theorem supValue_apply (φ : α → Set β) (f : α → β → ℝ) (x : α) :
    supValue φ f x = sSup (f x '' φ x) := (rfl)

/-- At a maximizer the supremum of the feasible payoffs is the payoff itself. -/
theorem sSup_image_eq_of_mem_argmaxCorr (hy : y ∈ argmaxCorr φ f x) :
    sSup (f x '' φ x) = f x y := by
  obtain ⟨hy, hm⟩ := mem_argmaxCorr_iff.mp hy
  exact (hm.isLUB hy).sSup_eq

/-- For bounded-above payoffs the argmax is the superlevel set at the supremum, even if the
supremum is not attained. -/
theorem _root_.BddAbove.argmaxCorr_eq_setOf_sSup_le (hb : BddAbove (f x '' φ x)) :
    argmaxCorr φ f x = {y ∈ φ x | sSup (f x '' φ x) ≤ f x y} := by
  ext y
  rw [mem_argmaxCorr_iff, mem_ofPred_eq]
  refine and_congr_right fun hy ↦ ?_
  rw [isMaxOn_iff, csSup_le_iff hb ((Set.nonempty_of_mem hy).image _), forall_mem_image]

variable [TopologicalSpace β]

/-- An upper semicontinuous payoff on a nonempty compact fibre has a maximizer. -/
theorem _root_.IsCompact.nonempty_argmaxCorr (hc : IsCompact (φ x)) (hne : (φ x).Nonempty)
    (hf : UpperSemicontinuousOn (f x) (φ x)) : (argmaxCorr φ f x).Nonempty := by
  simpa only [Set.Nonempty, mem_argmaxCorr_iff] using hf.exists_isMaxOn hne hc

/-- The maximizers of an upper semicontinuous payoff on a compact fibre form a compact set. -/
theorem _root_.IsCompact.argmaxCorr (hc : IsCompact (φ x))
    (hf : UpperSemicontinuousOn (f x) (φ x)) : IsCompact (argmaxCorr φ f x) := by
  rw [(hf.bddAbove_of_isCompact hc).argmaxCorr_eq_setOf_sSup_le]
  simpa only [Set.inter_def, mem_preimage, mem_Ici] using
    hf.isCompact_inter_preimage_Ici hc (sSup (f x '' φ x))

end

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
  {φ : α → Set β} {f : α → β → ℝ} {x₀ : α}

/-- Suppose the correspondence is lower hemicontinuous at `x₀` with nonempty fibre there
and the payoffs are bounded above on each nearby fibre. Lower semicontinuity of the payoff
within the graph at each point above `x₀` gives lower semicontinuity of the value at `x₀`. -/
theorem _root_.LowerHemicontinuousAt.lowerSemicontinuousAt_supValue
    (hl : LowerHemicontinuousAt φ x₀) (hne : (φ x₀).Nonempty)
    (hb : ∀ᶠ x in 𝓝 x₀, BddAbove (f x '' φ x))
    (hf : ∀ y ∈ φ x₀, LowerSemicontinuousWithinAt (Function.uncurry f) (corrGraph φ) (x₀, y)) :
    LowerSemicontinuousAt (supValue φ f) x₀ := by
  simp only [lowerSemicontinuousAt_iff, supValue_apply]
  intro c hc
  obtain ⟨_, ⟨y, hy, rfl⟩, hcy⟩ := exists_lt_of_lt_csSup (hne.image (f x₀)) hc
  filter_upwards [hb, hl.eventually_exists_mem hy (hf y hy c hcy)] with x hx hz
  obtain ⟨z, hz, hcz⟩ := hz
  exact hcz.trans_le (le_csSup hx (mem_image_of_mem _ hz))

/-- At a compact fibre of an upper hemicontinuous correspondence, a strict upper bound
on the value persists for every nearby feasible payoff if the payoff is upper semicontinuous
within the graph at each point of that fibre. -/
theorem _root_.UpperHemicontinuousAt.eventually_image_subset_Iio_of_supValue_lt
    (hu : UpperHemicontinuousAt φ x₀) (hc : IsCompact (φ x₀))
    (hf : ∀ y ∈ φ x₀, UpperSemicontinuousWithinAt (Function.uncurry f) (corrGraph φ) (x₀, y))
    {b : ℝ} (hb : supValue φ f x₀ < b) : ∀ᶠ x in 𝓝 x₀, f x '' φ x ⊆ Iio b := by
  simp only [subset_def, forall_mem_image, mem_Iio]
  rw [supValue_apply] at hb
  have hbd := (upperSemicontinuousOn_fiber hf).bddAbove_of_isCompact hc
  exact hu.eventually_forall_mem (P := fun p ↦ f p.1 p.2 < b) hc fun y hy ↦
    hf y hy b ((le_csSup hbd (mem_image_of_mem _ hy)).trans_lt hb)

/-- Suppose the correspondence is upper hemicontinuous at `x₀` with compact fibre there and
nonempty fibres nearby. Upper semicontinuity of the payoff within the graph at each point
above `x₀` gives upper semicontinuity of the value at `x₀`. -/
theorem _root_.UpperHemicontinuousAt.upperSemicontinuousAt_supValue
    (hu : UpperHemicontinuousAt φ x₀) (hc : IsCompact (φ x₀))
    (hne : ∀ᶠ x in 𝓝 x₀, (φ x).Nonempty)
    (hf : ∀ y ∈ φ x₀, UpperSemicontinuousWithinAt (Function.uncurry f) (corrGraph φ) (x₀, y)) :
    UpperSemicontinuousAt (supValue φ f) x₀ := by
  intro c h
  obtain ⟨b, hb, hbc⟩ := exists_between h
  filter_upwards [hne, hu.eventually_image_subset_Iio_of_supValue_lt hc hf hb] with x hx hxb
  rw [supValue_apply]
  exact (csSup_le (hx.image (f x)) (hxb.trans Iio_subset_Iic_self)).trans_lt hbc

/-- If the correspondence is upper and lower hemicontinuous at `x₀` with a compact, possibly
empty fibre there, continuity of the payoff within the graph at each point above `x₀` implies
continuity of the value at `x₀`. -/
theorem _root_.UpperHemicontinuousAt.continuousAt_supValue (hu : UpperHemicontinuousAt φ x₀)
    (hl : LowerHemicontinuousAt φ x₀) (hc : IsCompact (φ x₀))
    (hf : ∀ y ∈ φ x₀, ContinuousWithinAt (Function.uncurry f) (corrGraph φ) (x₀, y)) :
    ContinuousAt (supValue φ f) x₀ := by
  rcases (φ x₀).eq_empty_or_nonempty with he | hne
  · refine EventuallyEq.continuousAt (y := 0) ?_
    filter_upwards [hu.forall_isOpen ∅ isOpen_empty he.subset] with x hx
    simp [subset_empty_iff.mp hx]
  have hnear := lowerHemicontinuousAt_iff.mp hl univ isOpen_univ (by rwa [inter_univ])
  simp only [inter_univ] at hnear
  have hupper y hy := (hf y hy).upperSemicontinuousWithinAt
  -- Any strict upper bound at the base point bounds all nearby images.
  obtain ⟨b, hb⟩ := exists_gt (supValue φ f x₀)
  have hbd := (hu.eventually_image_subset_Iio_of_supValue_lt hc hupper hb).mono
    fun _ hx ↦ bddAbove_Iio.mono hx
  exact continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨hl.lowerSemicontinuousAt_supValue hne hbd (fun y hy ↦ (hf y hy).lowerSemicontinuousWithinAt),
      hu.upperSemicontinuousAt_supValue hc hnear hupper⟩

/-- Upper hemicontinuity of the feasible set passes to the maximizers at a compact fibre
if the payoff is upper semicontinuous within the graph at each point of that fibre and
the value is lower semicontinuous at the given parameter. -/
theorem _root_.UpperHemicontinuousAt.argmaxCorr (hu : UpperHemicontinuousAt φ x₀)
    (hc : IsCompact (φ x₀))
    (hf : ∀ y ∈ φ x₀, UpperSemicontinuousWithinAt (Function.uncurry f) (corrGraph φ) (x₀, y))
    (hv : LowerSemicontinuousAt (supValue φ f) x₀) :
    UpperHemicontinuousAt (argmaxCorr φ f) x₀ := by
  refine .of_forall_isOpen fun G hG hsub ↦ ?_
  rw [((upperSemicontinuousOn_fiber hf).bddAbove_of_isCompact hc).argmaxCorr_eq_setOf_sSup_le]
    at hsub
  suffices ∀ᶠ x in 𝓝 x₀, ∀ y ∈ φ x, y ∈ TauCeti.argmaxCorr φ f x → y ∈ G from
    this.mono fun x hx y hy ↦ hx y (mem_argmaxCorr_iff.mp hy).1 hy
  refine hu.eventually_forall_mem (P := fun p ↦ p.2 ∈ TauCeti.argmaxCorr φ f p.1 → p.2 ∈ G) hc
    fun y hy ↦ ?_
  by_cases hyG : y ∈ G
  · exact (continuousWithinAt_snd.tendsto.eventually (hG.mem_nhds hyG)).mono fun _ hp _ ↦ hp
  -- Outside G a strict gap separates the payoff from the value, and persists on the graph.
  simp only [lowerSemicontinuousAt_iff, supValue_apply] at hv
  have hlt : f x₀ y < sSup (f x₀ '' φ x₀) := lt_of_not_ge fun h ↦ hyG (hsub ⟨hy, h⟩)
  obtain ⟨c, hfc, hcv⟩ := exists_between hlt
  filter_upwards [hf y hy c hfc, continuousWithinAt_fst.tendsto.eventually (hv c hcv)]
    with p hp hp' hm
  exact ((hp.trans hp').ne (sSup_image_eq_of_mem_argmaxCorr hm).symm).elim

/-- **Berge's maximum theorem.** For nonempty compact feasible sets and a payoff continuous
on their graph, upper and lower hemicontinuity at a point imply continuity of the maximum
value and upper hemicontinuity of the argmax there, with a nonempty compact set of maximizers. -/
theorem berge_maximum_theorem (hne : ∀ x, (φ x).Nonempty) (hcpt : ∀ x, IsCompact (φ x))
    (hf : ContinuousOn (fun p : α × β ↦ f p.1 p.2) {p | p.2 ∈ φ p.1})
    (hu : UpperHemicontinuousAt φ x₀) (hl : LowerHemicontinuousAt φ x₀) :
    ContinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ ∧ UpperHemicontinuousAt (argmaxCorr φ f) x₀ ∧
      (argmaxCorr φ f x₀).Nonempty ∧ IsCompact (argmaxCorr φ f x₀) := by
  rw [← Function.uncurry_def f, ← corrGraph_def] at hf
  have hbase y hy := hf (x₀, y) (mem_corrGraph_iff.mpr hy)
  have hv := hu.continuousAt_supValue hl (hcpt x₀) hbase
  have hupper y hy := (hbase y hy).upperSemicontinuousWithinAt
  have hslice := upperSemicontinuousOn_fiber hupper
  simp only [← supValue_apply]
  exact ⟨hv, hu.argmaxCorr (hcpt x₀) hupper hv.lowerSemicontinuousAt,
    (hcpt x₀).nonempty_argmaxCorr (hne x₀) hslice, (hcpt x₀).argmaxCorr hslice⟩

end TauCeti
