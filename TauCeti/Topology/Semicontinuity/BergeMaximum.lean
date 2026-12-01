/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import TauCeti.Order.Filter.Extr

/-!
# The argmax correspondence and Berge's maximum theorem

Given a correspondence `φ : α → Set β` and an objective function `f : α → β → γ`, the
argmax correspondence `TauCeti.argmaxCorr φ f x` is the set of maximizers of `f x` over `φ x`.
When `φ x₀` is nonempty and compact, `f` is continuous on `{p : α × β | p.2 ∈ φ p.1}`,
and `φ` is both upper and lower hemicontinuous at `x₀`, **Berge's maximum theorem**
(`TauCeti.berge_maximum_theorem`) states that the value function `x ↦ sSup (f x '' φ x)` is
continuous at `x₀` and `TauCeti.argmaxCorr φ f` is upper hemicontinuous at `x₀` with a nonempty
compact value at `x₀`.

## Main definitions

* `TauCeti.argmaxCorr φ f x`: the set `{y ∈ φ x | ∀ z ∈ φ x, f x z ≤ f x y}` of
  maximizers of `f x` on `φ x`.

## Main results

* `TauCeti.argmaxCorr_eq_sep_le_sSup_of_bddAbove`, `TauCeti.argmaxCorr_eq_sep_sSup_of_bddAbove`:
  when `f x '' φ x` is bounded above, `argmaxCorr φ f x` consists of the points of `φ x` where
  `f x` attains the supremum `sSup (f x '' φ x)`.
* `TauCeti.isCompact_argmaxCorr`, `TauCeti.isClosed_argmaxCorr`: pointwise compactness and
  closedness of `argmaxCorr φ f x`.
* `LowerHemicontinuousAt.lowerSemicontinuousAt_sSup_image`: lower hemicontinuity of `φ` and
  lower semicontinuity of `f` on the graph make the value function lower semicontinuous.
* `UpperHemicontinuousAt.upperSemicontinuousAt_sSup_image`: upper hemicontinuity of `φ` and
  upper semicontinuity of `f` on the graph make the value function upper semicontinuous.
* `UpperHemicontinuousAt.argmaxCorr_of_lowerSemicontinuousAt_sSup`: upper hemicontinuity of `φ`
  together with upper semicontinuity of `f` on the graph and lower semicontinuity of the value
  function at `x₀` makes `argmaxCorr φ f` upper hemicontinuous at `x₀`.
* `TauCeti.berge_maximum_theorem`: **Berge's maximum theorem** at a point `x₀`, with global
  corollaries `UpperHemicontinuous.continuous_sSup_image` and `UpperHemicontinuous.argmaxCorr`.

## Remarks on hypotheses

Each hypothesis in Berge's theorem is necessary:
* Lower hemicontinuity of `φ` is needed for continuity of the value function: with `f x y = y`,
  `φ 0 = [0, 1]` and `φ x = {0}` for `x ≠ 0` is upper hemicontinuous with nonempty compact
  values, but its value jumps from `1` at `0` to `0` away from `0`.
* Upper hemicontinuity of `φ` is needed for continuity of the value function: `φ 0 = {0}` and
  `φ x = [0, 1]` for `x ≠ 0` is lower hemicontinuous, with value jumping from `0` to `1`.
* Compactness of `φ x₀` is needed for `argmaxCorr φ f x₀` to be nonempty (`φ x = [0, 1)` with
  `f x y = y` has empty argmax).
* Even for a constant correspondence `φ x = [0, 1]` with `f x y = x * y`, `argmaxCorr φ f` jumps
  from `{0}` through `[0, 1]` to `{1}` at `x = 0`, so it need not be lower hemicontinuous.

## References

* Kim C. Border, *Introduction to Correspondences*, lecture notes, Caltech, 2016: Propositions 33
  and 34 and the Berge Maximum Theorem (pp. 12–13), stated there for metric spaces.
* Claude Berge, *Espaces topologiques et fonctions multivoques*, Dunod, 1959.
-/

public section

open Set Filter Topology

section Argmax

variable {α β γ : Type*}

namespace TauCeti

section LE

variable [LE γ] {φ ψ : α → Set β} {f g : α → β → γ} {x : α} {y : β}

/-- The argmax correspondence: for a correspondence `φ : α → Set β` and an objective
`f : α → β → γ`, `argmaxCorr φ f x` is the set of points `y ∈ φ x` maximizing `f x` on
`φ x`. -/
def argmaxCorr (φ : α → Set β) (f : α → β → γ) (x : α) : Set β :=
  {y ∈ φ x | ∀ z ∈ φ x, f x z ≤ f x y}

/-- Unfolded definition of `argmaxCorr`. -/
theorem argmaxCorr_def (φ : α → Set β) (f : α → β → γ) (x : α) :
    argmaxCorr φ f x = {y ∈ φ x | ∀ z ∈ φ x, f x z ≤ f x y} :=
  (rfl)

/-- Membership in `argmaxCorr φ f x`. -/
@[simp]
theorem mem_argmaxCorr :
    y ∈ argmaxCorr φ f x ↔ y ∈ φ x ∧ ∀ z ∈ φ x, f x z ≤ f x y :=
  Iff.rfl

/-- Every maximizer belongs to the feasible set `φ x`. -/
theorem argmaxCorr_subset : argmaxCorr φ f x ⊆ φ x :=
  fun _ hy ↦ hy.1

/-- If the feasible set `φ x` is empty, then `argmaxCorr φ f x` is empty. -/
theorem argmaxCorr_eq_empty (h : φ x = ∅) : argmaxCorr φ f x = ∅ :=
  subset_empty_iff.1 (argmaxCorr_subset.trans h.subset)

/-- The argmax correspondence of the everywhere-empty correspondence is empty. -/
@[simp]
theorem argmaxCorr_empty (f : α → β → γ) (x : α) :
    argmaxCorr (fun _ ↦ (∅ : Set β)) f x = ∅ :=
  argmaxCorr_eq_empty rfl

/-- Congruence of `argmaxCorr` in the feasible set and the objective on that set. -/
theorem argmaxCorr_congr (hφ : φ x = ψ x) (hf : EqOn (f x) (g x) (φ x)) :
    argmaxCorr φ f x = argmaxCorr ψ g x := by
  ext y
  simp only [mem_argmaxCorr, ← hφ]
  refine and_congr_right fun hy ↦ forall₂_congr fun z hz ↦ ?_
  rw [hf hz, hf hy]

end LE

section Preorder

variable [Preorder γ] {φ : α → Set β} {f : α → β → γ} {x : α} {y : β}

/-- Membership in `argmaxCorr φ f x` in terms of `IsMaxOn`. -/
theorem mem_argmaxCorr_iff_isMaxOn :
    y ∈ argmaxCorr φ f x ↔ y ∈ φ x ∧ IsMaxOn (f x) (φ x) y := by
  simp only [mem_argmaxCorr, isMaxOn_iff]

end Preorder

section ConditionallyCompleteLattice

variable [ConditionallyCompleteLattice γ] {φ : α → Set β} {f : α → β → γ}
  {x : α} {y : β}

/-- When `f x '' φ x` is bounded above, `argmaxCorr φ f x` is the superlevel set at the
supremum `sSup (f x '' φ x)`. -/
theorem argmaxCorr_eq_sep_le_sSup_of_bddAbove (hbdd : BddAbove (f x '' φ x)) :
    argmaxCorr φ f x = {y ∈ φ x | sSup (f x '' φ x) ≤ f x y} := by
  ext y
  refine and_congr_right fun hy ↦ ?_
  rw [csSup_le_iff hbdd ⟨_, mem_image_of_mem _ hy⟩, Set.forall_mem_image]

/-- When `f x '' φ x` is bounded above, `argmaxCorr φ f x` is the level set where `f x` equals
`sSup (f x '' φ x)`. -/
theorem argmaxCorr_eq_sep_sSup_of_bddAbove (hbdd : BddAbove (f x '' φ x)) :
    argmaxCorr φ f x = {y ∈ φ x | f x y = sSup (f x '' φ x)} := by
  ext y
  rw [mem_argmaxCorr_iff_isMaxOn]
  exact and_congr_right fun hy ↦ TauCeti.isMaxOn_iff_eq_csSup hy hbdd

end ConditionallyCompleteLattice

section Topological

variable [TopologicalSpace β] [LinearOrder γ] {φ : α → Set β} {f : α → β → γ} {x : α}

private lemma exists_isClosed_iInter_eq_argmaxCorr
    (hf : UpperSemicontinuousOn (f x) (φ x)) :
    ∃ v : φ x → Set β, (∀ z, IsClosed (v z)) ∧ argmaxCorr φ f x = φ x ∩ ⋂ z, v z := by
  choose v hv hveq using fun z : φ x ↦ upperSemicontinuousOn_iff_preimage_Ici.1 hf (f x z.val)
  refine ⟨v, hv, ?_⟩
  ext y
  simp only [mem_argmaxCorr, mem_inter_iff, mem_iInter, Subtype.forall]
  refine and_congr_right fun hy ↦ forall₂_congr fun z hz ↦ ?_
  have hmem : y ∈ φ x ∩ f x ⁻¹' Ici (f x z) ↔ y ∈ φ x ∩ v ⟨z, hz⟩ := by rw [hveq ⟨z, hz⟩]
  simpa [hy] using hmem

/-- If `φ x` is closed and `f x` is upper semicontinuous on `φ x`, then `argmaxCorr φ f x` is
closed. -/
theorem isClosed_argmaxCorr (hcl : IsClosed (φ x)) (hf : UpperSemicontinuousOn (f x) (φ x)) :
    IsClosed (argmaxCorr φ f x) := by
  obtain ⟨v, hv, heq⟩ := exists_isClosed_iInter_eq_argmaxCorr hf
  exact heq ▸ hcl.inter (isClosed_iInter hv)

/-- If `φ x` is compact and `f x` is upper semicontinuous on `φ x`, then `argmaxCorr φ f x` is
compact. -/
theorem isCompact_argmaxCorr (hcpt : IsCompact (φ x)) (hf : UpperSemicontinuousOn (f x) (φ x)) :
    IsCompact (argmaxCorr φ f x) := by
  obtain ⟨v, hv, heq⟩ := exists_isClosed_iInter_eq_argmaxCorr hf
  exact heq ▸ hcpt.inter_right (isClosed_iInter hv)

end Topological

end TauCeti

end Argmax

/-! ### Berge's maximum theorem -/

private lemma upperSemicontinuousOn_slice {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [Preorder γ] {φ : α → Set β} {f : α → β → γ}
    (hf : UpperSemicontinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1}) (x : α) :
    UpperSemicontinuousOn (f x) (φ x) :=
  hf.comp (Continuous.prodMk_right x).continuousOn fun _ hy ↦ hy

/-- If `φ` is lower hemicontinuous at `x₀` and `φ x₀` is nonempty, then `φ x` is nonempty
for `x` near `x₀`. -/
theorem LowerHemicontinuousAt.eventually_nonempty {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {φ : α → Set β} {x₀ : α}
    (hl : LowerHemicontinuousAt φ x₀) (hne₀ : (φ x₀).Nonempty) :
    ∀ᶠ x in 𝓝 x₀, (φ x).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hne₀
  exact (lowerHemicontinuousAt_iff.1 hl univ isOpen_univ ⟨y₀, hy₀, trivial⟩).mono
    fun _ ⟨y, hy, _⟩ ↦ ⟨y, hy⟩

private lemma exists_isOpen_prod_subset_of_mem_nhdsWithin {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {φ : α → Set β} {x₀ : α}
    {K : Set β} {P : Set (α × β)} (hK : IsCompact K)
    (hP : ∀ y ∈ K, P ∈ 𝓝[{p : α × β | p.2 ∈ φ p.1}] (x₀, y)) :
    ∃ U H, IsOpen U ∧ IsOpen H ∧ x₀ ∈ U ∧ K ⊆ H ∧
      ∀ p ∈ U ×ˢ H, p.2 ∈ φ p.1 → p ∈ P := by
  have hP' : P ∈ 𝓝ˢ[{p : α × β | p.2 ∈ φ p.1}] ({x₀} ×ˢ K) :=
    mem_nhdsSetWithin_iff_forall.2 <| by
      rintro ⟨x, y⟩ ⟨rfl : x = x₀, hy⟩
      exact hP y hy
  obtain ⟨W, hWopen, hsub, hWP⟩ := mem_nhdsSetWithin.1 hP'
  obtain ⟨U, H, hUopen, hHopen, hx₀U, hKH, hUH⟩ :=
    generalized_tube_lemma isCompact_singleton hK hWopen hsub
  exact ⟨U, H, hUopen, hHopen, hx₀U rfl, hKH, fun p hpU hpφ ↦ hWP ⟨hUH hpU, hpφ⟩⟩

private lemma eventually_forall_mem_lt {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Preorder γ] {φ : α → Set β} {f : α → β → γ} {x₀ : α} {c : γ}
    (hu : UpperHemicontinuousAt φ x₀) (hcpt₀ : IsCompact (φ x₀))
    (hf : UpperSemicontinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1})
    (hlt : ∀ y ∈ φ x₀, f x₀ y < c) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ φ x, f x y < c := by
  obtain ⟨U, H, hUopen, hHopen, hx₀U, hφH, hUH⟩ :=
    exists_isOpen_prod_subset_of_mem_nhdsWithin hcpt₀ fun y hy ↦ hf (x₀, y) hy c (hlt y hy)
  filter_upwards [hUopen.mem_nhds hx₀U, hu.forall_isOpen H hHopen hφH] with x hxU hxH y hyφ
  exact hUH (x, y) (mk_mem_prod hxU (hxH hyφ)) hyφ

/-- If `φ` is upper hemicontinuous at `x₀` with `φ x₀` compact and `f` is upper semicontinuous
on the graph of `φ`, then `f x '' φ x` is bounded above for `x` near `x₀`. -/
theorem UpperHemicontinuousAt.eventually_bddAbove_image {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [LinearOrder γ] [Nonempty γ]
    {φ : α → Set β} {f : α → β → γ} {x₀ : α}
    (hu : UpperHemicontinuousAt φ x₀) (hcpt₀ : IsCompact (φ x₀))
    (hf : UpperSemicontinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1}) :
    ∀ᶠ x in 𝓝 x₀, BddAbove (f x '' φ x) := by
  obtain ⟨b, hb⟩ := (upperSemicontinuousOn_slice hf x₀).bddAbove_of_isCompact hcpt₀
  by_cases hgt : ∃ c : γ, b < c
  · obtain ⟨c, hc⟩ := hgt
    have hlt₀ : ∀ y ∈ φ x₀, f x₀ y < c := fun y hy ↦ (hb (mem_image_of_mem _ hy)).trans_lt hc
    exact (eventually_forall_mem_lt hu hcpt₀ hf hlt₀).mono fun x hx ↦
      ⟨c, forall_mem_image.2 fun y hy ↦ (hx y hy).le⟩
  · refine .of_forall fun x ↦ ⟨b, fun z _ ↦ ?_⟩
    exact not_lt.1 fun hz ↦ hgt ⟨z, hz⟩

section Berge

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
  [ConditionallyCompleteLinearOrder γ] {φ : α → Set β} {f : α → β → γ}

section Local

variable {x₀ : α}

/-- If `φ` is lower hemicontinuous at `x₀` with `φ x₀` nonempty, `f` is lower semicontinuous
on the graph of `φ`, and `f x '' φ x` is bounded above near `x₀`, then the value function
`x ↦ sSup (f x '' φ x)` is lower semicontinuous at `x₀`. -/
theorem LowerHemicontinuousAt.lowerSemicontinuousAt_sSup_image
    (hl : LowerHemicontinuousAt φ x₀) (hne₀ : (φ x₀).Nonempty)
    (hbdd : ∀ᶠ x in 𝓝 x₀, BddAbove (f x '' φ x))
    (hf : LowerSemicontinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1}) :
    LowerSemicontinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ := by
  intro c hc
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hcy₀⟩ :=
    (lt_csSup_iff hbdd.self_of_nhds (hne₀.image _)).1 hc
  have hmem : {p : α × β | c < f p.1 p.2} ∈
      𝓝[{p : α × β | p.2 ∈ φ p.1}] (x₀, y₀) :=
    hf (x₀, y₀) hy₀ c hcy₀
  obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨V', hV'sub, hV'open, hy₀V'⟩ := mem_nhds_iff.1 hV
  have hmeet : ∀ᶠ x in 𝓝 x₀, (φ x ∩ V').Nonempty :=
    lowerHemicontinuousAt_iff.1 hl V' hV'open ⟨y₀, hy₀, hy₀V'⟩
  filter_upwards [hU, hmeet, hbdd] with x hxU ⟨y, hyφ, hyV'⟩ hx_bdd
  have hlt : c < f x y := hWsub ⟨hUV (mk_mem_prod hxU (hV'sub hyV')), hyφ⟩
  exact hlt.trans_le (le_csSup hx_bdd (mem_image_of_mem _ hyφ))

/-- If `φ` is upper hemicontinuous at `x₀` with `φ x₀` compact and `φ x` nonempty near `x₀`,
and `f` is upper semicontinuous on the graph of `φ`, then `x ↦ sSup (f x '' φ x)` is upper
semicontinuous at `x₀`. -/
theorem UpperHemicontinuousAt.upperSemicontinuousAt_sSup_image
    (hu : UpperHemicontinuousAt φ x₀) (hne : ∀ᶠ x in 𝓝 x₀, (φ x).Nonempty)
    (hcpt₀ : IsCompact (φ x₀))
    (hf : UpperSemicontinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1}) :
    UpperSemicontinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ := by
  intro c hc
  have hlt₀ : ∀ y ∈ φ x₀, f x₀ y ≤ sSup (f x₀ '' φ x₀) := fun y hy ↦
    le_csSup ((upperSemicontinuousOn_slice hf x₀).bddAbove_of_isCompact hcpt₀)
      (mem_image_of_mem _ hy)
  obtain ⟨c', hc'c, hev⟩ : ∃ c' < c, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ φ x, f x y ≤ c' := by
    by_cases hbetween : ∃ c', sSup (f x₀ '' φ x₀) < c' ∧ c' < c
    · obtain ⟨c', hmc', hc'c⟩ := hbetween
      exact ⟨c', hc'c, (eventually_forall_mem_lt hu hcpt₀ hf
        fun y hy ↦ (hlt₀ y hy).trans_lt hmc').mono fun _ hx y hy ↦ (hx y hy).le⟩
    · refine ⟨sSup (f x₀ '' φ x₀), hc, ?_⟩
      exact (eventually_forall_mem_lt hu hcpt₀ hf fun y hy ↦ (hlt₀ y hy).trans_lt hc).mono
        fun _ hx y hy ↦ not_lt.1 fun hm ↦ hbetween ⟨_, hm, hx y hy⟩
  filter_upwards [hev, hne] with x hx hne_x
  exact (csSup_le (hne_x.image _) (forall_mem_image.2 hx)).trans_lt hc'c

/-- If `φ` is both upper and lower hemicontinuous at `x₀` with `φ x₀` nonempty and compact, and
`f` is continuous on the graph of `φ`, then `x ↦ sSup (f x '' φ x)` is continuous at `x₀`. -/
theorem UpperHemicontinuousAt.continuousAt_sSup_image [TopologicalSpace γ] [OrderTopology γ]
    (hu : UpperHemicontinuousAt φ x₀) (hl : LowerHemicontinuousAt φ x₀)
    (hne₀ : (φ x₀).Nonempty) (hcpt₀ : IsCompact (φ x₀))
    (hf : ContinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1}) :
    ContinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ :=
  continuousAt_iff_lower_upperSemicontinuousAt.2
    ⟨hl.lowerSemicontinuousAt_sSup_image hne₀
        (hu.eventually_bddAbove_image hcpt₀ hf.upperSemicontinuousOn) hf.lowerSemicontinuousOn,
      hu.upperSemicontinuousAt_sSup_image (hl.eventually_nonempty hne₀) hcpt₀
        hf.upperSemicontinuousOn⟩

/-- If `φ` is upper hemicontinuous at `x₀` with `φ x₀` compact, `f` is upper semicontinuous on
the graph of `φ`, and the value function `x ↦ sSup (f x '' φ x)` is lower semicontinuous at
`x₀`, then `TauCeti.argmaxCorr φ f` is upper hemicontinuous at `x₀`. -/
theorem UpperHemicontinuousAt.argmaxCorr_of_lowerSemicontinuousAt_sSup
    (hu : UpperHemicontinuousAt φ x₀) (hcpt₀ : IsCompact (φ x₀))
    (hf : UpperSemicontinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1})
    (hV : LowerSemicontinuousAt (fun x ↦ sSup (f x '' φ x)) x₀) :
    UpperHemicontinuousAt (TauCeti.argmaxCorr φ f) x₀ := by
  refine upperHemicontinuousAt_iff_forall_isOpen.2 fun G hG hmaxG ↦ ?_
  have hbdd₀ : BddAbove (f x₀ '' φ x₀) :=
    (upperSemicontinuousOn_slice hf x₀).bddAbove_of_isCompact hcpt₀
  obtain ⟨U, H, hUopen, hHopen, hx₀U, hKH, hUH⟩ :=
    exists_isOpen_prod_subset_of_mem_nhdsWithin (hcpt₀.diff hG)
      (P := {p | f p.1 p.2 < sSup (f p.1 '' φ p.1)}) fun y ⟨hyφ, hyG⟩ ↦ by
    have hlt : f x₀ y < sSup (f x₀ '' φ x₀) := by
      refine lt_of_le_of_ne (le_csSup hbdd₀ (mem_image_of_mem _ hyφ)) fun heq ↦ hyG (hmaxG ?_)
      rw [TauCeti.argmaxCorr_eq_sep_sSup_of_bddAbove hbdd₀]
      exact ⟨hyφ, heq⟩
    have hVf : ∀ c < sSup (f x₀ '' φ x₀),
        {p : α × β | c < sSup (f p.1 '' φ p.1)} ∈ 𝓝[{p : α × β | p.2 ∈ φ p.1}] (x₀, y) :=
      fun c hc ↦ nhdsWithin_le_nhds (continuous_fst.continuousAt (x := (x₀, y)) (hV c hc))
    by_cases hbetween : ∃ c, f x₀ y < c ∧ c < sSup (f x₀ '' φ x₀)
    · obtain ⟨c, hyc, hcV⟩ := hbetween
      filter_upwards [hf (x₀, y) hyφ c hyc, hVf c hcV] with p hfc hcV'
      exact lt_trans hfc hcV'
    · filter_upwards [hf (x₀, y) hyφ (sSup (f x₀ '' φ x₀)) hlt, hVf (f x₀ y) hlt] with p hfV hyV'
      exact lt_of_le_of_lt (not_lt.1 fun h ↦ hbetween ⟨f p.1 p.2, h, hfV⟩) hyV'
  have hφGH : ∀ᶠ x in 𝓝 x₀, φ x \ G ⊆ H :=
    (hu.inter hG.isClosed_compl).forall_isOpen H hHopen hKH
  filter_upwards [hUopen.mem_nhds hx₀U, hφGH] with x hxU hxH y hy_max
  by_contra hyG
  have hmax : y ∈ φ x ∧ IsMaxOn (f x) (φ x) y := TauCeti.mem_argmaxCorr_iff_isMaxOn.1 hy_max
  exact (hUH (x, y) (mk_mem_prod hxU (hxH ⟨hmax.1, hyG⟩)) hmax.1).not_ge
    (hmax.2.csSup_eq hmax.1).le

namespace TauCeti

/-- **Berge's maximum theorem.** If `φ : α → Set β` has `φ x₀` nonempty and compact,
`f : α → β → γ` is continuous on `{p : α × β | p.2 ∈ φ p.1}`, and `φ` is both upper and
lower hemicontinuous at `x₀`, then `x ↦ sSup (f x '' φ x)` is continuous at `x₀`, and
`TauCeti.argmaxCorr φ f` is upper hemicontinuous at `x₀` with a nonempty compact value at
`x₀`. -/
theorem berge_maximum_theorem [TopologicalSpace γ] [OrderTopology γ]
    (hne₀ : (φ x₀).Nonempty) (hcpt₀ : IsCompact (φ x₀))
    (hf : ContinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1})
    (hu : UpperHemicontinuousAt φ x₀) (hl : LowerHemicontinuousAt φ x₀) :
    ContinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ ∧
      UpperHemicontinuousAt (argmaxCorr φ f) x₀ ∧
      (argmaxCorr φ f x₀).Nonempty ∧ IsCompact (argmaxCorr φ f x₀) := by
  have hV : ContinuousAt (fun x ↦ sSup (f x '' φ x)) x₀ :=
    hu.continuousAt_sSup_image hl hne₀ hcpt₀ hf
  have hfx₀ : UpperSemicontinuousOn (f x₀) (φ x₀) :=
    upperSemicontinuousOn_slice hf.upperSemicontinuousOn x₀
  obtain ⟨y, hy, hmax⟩ := hfx₀.exists_isMaxOn hne₀ hcpt₀
  exact ⟨hV, hu.argmaxCorr_of_lowerSemicontinuousAt_sSup hcpt₀ hf.upperSemicontinuousOn
      hV.lowerSemicontinuousAt,
    ⟨y, mem_argmaxCorr_iff_isMaxOn.2 ⟨hy, hmax⟩⟩, isCompact_argmaxCorr hcpt₀ hfx₀⟩

end TauCeti

end Local

/-- Global version of Berge's theorem for the value function: if `φ` is upper and lower
hemicontinuous with nonempty compact values and `f` is continuous on the graph of `φ`, then
`x ↦ sSup (f x '' φ x)` is continuous. -/
theorem UpperHemicontinuous.continuous_sSup_image [TopologicalSpace γ] [OrderTopology γ]
    (hu : UpperHemicontinuous φ) (hl : LowerHemicontinuous φ) (hne : ∀ x, (φ x).Nonempty)
    (hcpt : ∀ x, IsCompact (φ x))
    (hf : ContinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1}) :
    Continuous fun x ↦ sSup (f x '' φ x) :=
  continuous_iff_continuousAt.2 fun x ↦
    (hu.upperHemicontinuousAt x).continuousAt_sSup_image (hl.lowerHemicontinuousAt x)
      (hne x) (hcpt x) hf

/-- Global version of Berge's theorem for the argmax correspondence: if `φ` is upper and lower
hemicontinuous with nonempty compact values and `f` is continuous on the graph of `φ`, then
`TauCeti.argmaxCorr φ f` is upper hemicontinuous. -/
theorem UpperHemicontinuous.argmaxCorr [TopologicalSpace γ] [OrderTopology γ]
    (hu : UpperHemicontinuous φ) (hl : LowerHemicontinuous φ) (hne : ∀ x, (φ x).Nonempty)
    (hcpt : ∀ x, IsCompact (φ x))
    (hf : ContinuousOn (Function.uncurry f) {p : α × β | p.2 ∈ φ p.1}) :
    UpperHemicontinuous (TauCeti.argmaxCorr φ f) :=
  fun x ↦ (hu.upperHemicontinuousAt x).argmaxCorr_of_lowerSemicontinuousAt_sSup (hcpt x)
    hf.upperSemicontinuousOn
    (hu.continuous_sSup_image hl hne hcpt hf).continuousAt.lowerSemicontinuousAt

end Berge
