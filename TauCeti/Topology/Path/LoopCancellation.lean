/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
public import TauCeti.Order.Interval.Set.Collapsible
public import TauCeti.Topology.Order.LoopCancellation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Order.OpenInterval
import TauCeti.Topology.Path.Basic
import TauCeti.Topology.UnitInterval.Collapse

/-!
# Loop-cancellations and arcs from paths

This file develops the Zorn loop-cancellation argument of Brazas, *Constructing arcs from paths
using Zorn's Lemma* (arXiv:2207.07242), and derives from it the arc-extraction theorem for paths.

## Loop-cancellations of maps of the unit interval

The loop-cancellation argument uses only the loop-deletion property, not continuity or a topology on
`X`, so it is stated for a map `f : unitInterval → X`: a map *permits loop deletion*
(`TauCeti.PermitsLoopDeletion`) when loops whose ends come arbitrarily close to `s < t` from
inside `[s, t]` force `f s = f t`. Every continuous map into a Hausdorff space permits loop
deletion (`Continuous.permitsLoopDeletion`); continuity is not used elsewhere.

A loop-cancellation of `f` is an open set of parameters whose maximal intervals are loops of `f`.
Every map permitting loop deletion admits a maximal one (Lemma 3); in particular, every path in a
Hausdorff space does (`Path.exists_maximal_isLoopCancellation`). Maximal loop-cancellations are
collapsible (Remark 2): no two of their connected components share an endpoint, in the sense of
`Set.IsCollapsible` from `TauCeti/Order/Interval/Set/Collapsible.lean`.

## A path contains an arc

A path between two points may cross itself, retrace its steps or fill a square. If its ends are
distinct and the space is Hausdorff, there is nevertheless an *arc* between them inside the path,
that is, an injective path with the same ends. This file proves the statement, and extends it to
spaces, not necessarily Hausdorff, in which the range of every path is closed.

The self-intersections are cut out as follows. By `TauCeti.exists_isClosed_forall_eq_iff` there is
a closed set `A` of parameters, containing `0` and `1`, such that the path takes equal values at
two distinct points of `A` exactly when no point of `A` lies strictly between them. A monotone map
`q` of the unit interval onto itself that collapses the intervals between consecutive points of `A`
(`IsClosed.exists_collapsing_gaps`) then identifies two points of `A` exactly when the path does. So
the path, restricted to `A`, descends along `q` to an injective path. The closed-set formulation of
maximal loop cancellation is in `TauCeti.Topology.Order.LoopCancellation`; the open-set formulation
is the one developed in this file.

## Main declarations

Loop-cancellations:

* `TauCeti.PermitsLoopDeletion`: loops whose ends come arbitrarily close to `s < t` from inside
  `[s, t]` force `f s = f t`; `TauCeti.permitsLoopDeletion_def` and
  `TauCeti.PermitsLoopDeletion.eq` give its characteristic description and elimination rule.
* `Continuous.permitsLoopDeletion`: every continuous map into a Hausdorff space permits
  loop deletion.
* `TauCeti.IsLoopCancellation`: an open set of parameters whose maximal intervals are loops.
* `TauCeti.exists_maximal_isLoopCancellation`: every map permitting loop deletion has a maximal
  loop-cancellation; `Path.exists_maximal_isLoopCancellation` is the Hausdorff corollary for
  paths.
* `Maximal.isCollapsible`: a maximal loop-cancellation is collapsible.
* `Maximal.IccExtend_eq_iff`: for a maximal loop-cancellation `U` and `s < t` outside `U` in
  `[0, 1]`, the values of `Set.IccExtend zero_le_one f` at `s` and `t` agree exactly when
  `Ioo s t ⊆ U`.
* `Set.IsCollapsible`: collapsibility of a subset of a linear order, defined in
  `TauCeti/Order/Interval/Set/Collapsible.lean` and re-exported here.

Arcs:

* `Path.exists_injective_path_range_subset`: in a Hausdorff space, a path between distinct points
  contains an arc between them.
* `Path.exists_injective_path_range_subset_of_isClosed_range`: the same in a space in which the
  range of every path is closed.
* `Path.exists_injective_path_range_subset_of_loopDeletion`: the general form, for a path that
  permits loop deletion.

## References

* J. Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242, Remark 1,
  Remark 2, Proposition 2, Lemma 3, Lemma 5, Lemma 6 and Theorem 7.
* S. Willard, *General Topology*, Addison-Wesley, 1970, Corollary 31.6.
-/

public section

noncomputable section

open Filter Function Set Topology unitInterval
open scoped unitInterval

/-! ## Loop-cancellations of maps of the unit interval -/

namespace TauCeti

variable {X : Type*}

/-- A map `f` of the unit interval **permits loop deletion** when loops of `f` whose ends come
arbitrarily close to `s < t` from inside `[s, t]` force `f s = f t`: if for every `ε > 0` there
are `s ≤ s' < t' ≤ t` with `s' - s < ε`, `t - t' < ε` and `f s' = f t'`, then `f s = f t`. This
is the only property of `f` used by the loop-cancellation argument; no topology on `X` or
continuity of `f` is needed. -/
def PermitsLoopDeletion (f : unitInterval → X) : Prop :=
  ∀ s t : unitInterval, s < t →
    (∀ ε > (0 : ℝ), ∃ s' t' : unitInterval, s ≤ s' ∧ s' < t' ∧ t' ≤ t ∧
      (s' : ℝ) - s < ε ∧ (t : ℝ) - t' < ε ∧ f s' = f t') → f s = f t

/-- Characteristic description of `TauCeti.PermitsLoopDeletion`. -/
theorem permitsLoopDeletion_def {f : unitInterval → X} :
    PermitsLoopDeletion f ↔ ∀ s t : unitInterval, s < t →
      (∀ ε > (0 : ℝ), ∃ s' t' : unitInterval, s ≤ s' ∧ s' < t' ∧ t' ≤ t ∧
        (s' : ℝ) - s < ε ∧ (t : ℝ) - t' < ε ∧ f s' = f t') → f s = f t :=
  Iff.rfl

/-- Elimination rule for `TauCeti.PermitsLoopDeletion`. The hypothesis `s < t` is derived from
`hclose` with `ε = 1`. -/
theorem PermitsLoopDeletion.eq {f : unitInterval → X} (h : PermitsLoopDeletion f)
    {s t : unitInterval}
    (hclose : ∀ ε > (0 : ℝ), ∃ s' t' : unitInterval, s ≤ s' ∧ s' < t' ∧ t' ≤ t ∧
      (s' : ℝ) - s < ε ∧ (t : ℝ) - t' < ε ∧ f s' = f t') : f s = f t := by
  obtain ⟨s', t', hs', hs't', ht't, -⟩ := hclose 1 one_pos
  exact (permitsLoopDeletion_def.mp h) s t (hs'.trans_lt (hs't'.trans_le ht't)) hclose

/-- Every continuous map of the unit interval into a Hausdorff space permits loop deletion. This
is the loop-deletion statement of Brazas, Remark 1 and Lemma 5, used to derive the Hausdorff case
of maximal loop cancellation from the general loop-deletion case. -/
theorem _root_.Continuous.permitsLoopDeletion [TopologicalSpace X] [T2Space X]
    {f : unitInterval → X}
    (hf : Continuous f) : PermitsLoopDeletion f := by
  refine permitsLoopDeletion_def.mpr ?_
  intro s t _ hclose
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := by intro n; positivity
  let s' : ℕ → unitInterval := fun n => (hclose (ε n) (hε n)).choose
  let t' : ℕ → unitInterval := fun n => (hclose (ε n) (hε n)).choose_spec.choose
  have hspec : ∀ n, s ≤ s' n ∧ s' n < t' n ∧ t' n ≤ t ∧
      ((s' n : ℝ) - s) < ε n ∧ ((t : ℝ) - t' n) < ε n ∧ f (s' n) = f (t' n) :=
    fun n => (hclose (ε n) (hε n)).choose_spec.choose_spec
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs'_tend : Tendsto (fun n : ℕ => (s' n : ℝ)) atTop (𝓝 (s : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hε_tend.const_add (s : ℝ)) (fun n => (hspec n).1)
      (fun n => by linarith [(hspec n).2.2.2.1])
  have ht'_tend : Tendsto (fun n : ℕ => (t' n : ℝ)) atTop (𝓝 (t : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hε_tend.const_sub (t : ℝ)) tendsto_const_nhds
      (fun n => by linarith [(hspec n).2.2.2.2.1]) (fun n => (hspec n).2.2.1)
  have hs'' : Tendsto s' atTop (𝓝 s) := tendsto_subtype_rng.mpr hs'_tend
  have ht'' : Tendsto t' atTop (𝓝 t) := tendsto_subtype_rng.mpr ht'_tend
  have hfs : Tendsto (fun n => f (s' n)) atTop (𝓝 (f s)) := (hf.tendsto s).comp hs''
  have hft : Tendsto (fun n => f (t' n)) atTop (𝓝 (f t)) := (hf.tendsto t).comp ht''
  exact tendsto_nhds_unique_of_eventuallyEq hfs hft
    (Eventually.of_forall fun n => (hspec n).2.2.2.2.2)

/-! ## Loop-cancellations -/

/-- A **loop-cancellation** of a map `f` is an open set `U ⊆ (0, 1)` of parameters such that
every maximal open interval contained in `U` has endpoints with the same image under `f`,
extended to `ℝ` by `Set.IccExtend zero_le_one f`. -/
def IsLoopCancellation (f : unitInterval → X) (U : Set ℝ) : Prop :=
  IsOpen U ∧ U ⊆ Ioo 0 1 ∧
    ∀ a b : ℝ, a < b → Ioo a b ⊆ U → a ∉ U → b ∉ U →
      Set.IccExtend zero_le_one f a = Set.IccExtend zero_le_one f b

/-- Characteristic description of a loop-cancellation. -/
theorem isLoopCancellation_def {f : unitInterval → X} {U : Set ℝ} :
    IsLoopCancellation f U ↔ IsOpen U ∧ U ⊆ Ioo 0 1 ∧
      ∀ a b : ℝ, a < b → Ioo a b ⊆ U → a ∉ U → b ∉ U →
        Set.IccExtend zero_le_one f a = Set.IccExtend zero_le_one f b :=
  Iff.rfl

/-- The parameter set of a loop-cancellation is open. -/
lemma IsLoopCancellation.isOpen {f : unitInterval → X} {U : Set ℝ}
    (h : IsLoopCancellation f U) : IsOpen U :=
  (isLoopCancellation_def.mp h).1

/-- The parameter set of a loop-cancellation is contained in `(0, 1)`. -/
lemma IsLoopCancellation.subset {f : unitInterval → X} {U : Set ℝ}
    (h : IsLoopCancellation f U) : U ⊆ Ioo 0 1 :=
  (isLoopCancellation_def.mp h).2.1

/-- The endpoints of a maximal parameter interval of a loop-cancellation have the same image. -/
lemma IsLoopCancellation.IccExtend_eq {f : unitInterval → X} {U : Set ℝ}
    (h : IsLoopCancellation f U) {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ U)
    (ha : a ∉ U) (hb : b ∉ U) :
    Set.IccExtend zero_le_one f a = Set.IccExtend zero_le_one f b :=
  (isLoopCancellation_def.mp h).2.2 a b hab hsub ha hb

/-- The empty set is a loop-cancellation of every map. -/
@[simp] theorem isLoopCancellation_empty (f : unitInterval → X) :
    IsLoopCancellation f ∅ := by
  refine ⟨isOpen_empty, empty_subset _, fun a b hab hsub _ _ => ?_⟩
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hab
  exact absurd (hsub ht) (by simp)

/-- Adding an interval `(a, b) ⊆ (0, 1)` with equal images of its endpoints and both endpoints
outside `U` to a loop-cancellation `U` gives a loop-cancellation. -/
lemma IsLoopCancellation.union_Ioo {f : unitInterval → X} {U : Set ℝ}
    (hU : IsLoopCancellation f U) {a b : ℝ} (haU : a ∉ U) (hbU : b ∉ U)
    (habeq : Set.IccExtend zero_le_one f a = Set.IccExtend zero_le_one f b)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    IsLoopCancellation f (U ∪ Ioo a b) := by
  refine ⟨hU.isOpen.union isOpen_Ioo, union_subset hU.subset (Ioo_subset_Ioo ha0 hb1), ?_⟩
  intro c d hcd hsub hcU' hdU'
  by_cases hcdU : Ioo c d ⊆ U
  · exact hU.IccExtend_eq hcd hcdU (fun hc => hcU' (Or.inl hc)) (fun hd => hdU' (Or.inl hd))
  · obtain ⟨x, hxcd, hxU⟩ := Set.not_subset.mp hcdU
    have hxab : x ∈ Ioo a b := by
      rcases hsub hxcd with hxU' | hxab
      · exact absurd hxU' hxU
      · exact hxab
    have hcat : c ≤ a := by
      by_contra hca
      have hca' : a < c := lt_of_not_ge hca
      exact hcU' (Or.inr ⟨hca', lt_trans hxcd.1 hxab.2⟩)
    have hbd : b ≤ d := by
      by_contra hbd
      have hbd' : d < b := lt_of_not_ge hbd
      exact hdU' (Or.inr ⟨lt_trans hxab.1 hxcd.2, hbd'⟩)
    have hca_eq : Set.IccExtend zero_le_one f c = Set.IccExtend zero_le_one f a := by
      rcases eq_or_lt_of_le hcat with rfl | hca
      · rfl
      have hsub_ca : Ioo c a ⊆ U := by
        intro y hy
        have hycd : y ∈ Ioo c d := ⟨hy.1, lt_trans (lt_trans hy.2 hxab.1) hxcd.2⟩
        rcases hsub hycd with hyU | hyab
        · exact hyU
        · exact absurd hyab.1 (not_lt_of_ge hy.2.le)
      exact hU.IccExtend_eq hca hsub_ca (fun hc => hcU' (Or.inl hc)) haU
    have hbd_eq : Set.IccExtend zero_le_one f b = Set.IccExtend zero_le_one f d := by
      rcases eq_or_lt_of_le hbd with rfl | hbd'
      · rfl
      have hsub_bd : Ioo b d ⊆ U := by
        intro y hy
        have hycd : y ∈ Ioo c d := ⟨lt_trans (lt_trans hxcd.1 hxab.2) hy.1, hy.2⟩
        rcases hsub hycd with hyU | hyab
        · exact hyU
        · exact absurd hyab.2 (not_lt_of_ge hy.1.le)
      exact hU.IccExtend_eq hbd' hsub_bd hbU (fun hd => hdU' (Or.inl hd))
    exact hca_eq.trans (habeq.trans hbd_eq)

/-- **Endpoint characterization of a maximal loop-cancellation.** For a maximal loop-cancellation
`U` of `f` and `s < t` outside `U` in `[0, 1]`, the values of the extension of `f` at `s` and `t`
agree exactly when `Ioo s t ⊆ U`. -/
theorem _root_.Maximal.IccExtend_eq_iff {f : unitInterval → X} {U : Set ℝ}
    (hU : Maximal (IsLoopCancellation f) U) {s t : ℝ} (hst : s < t) (hs0 : 0 ≤ s) (ht1 : t ≤ 1)
    (hsU : s ∉ U) (htU : t ∉ U) :
    Set.IccExtend zero_le_one f s = Set.IccExtend zero_le_one f t ↔ Ioo s t ⊆ U := by
  constructor
  · intro heq
    have h := hU.le_of_ge (hU.prop.union_Ioo hsU htU heq hs0 ht1) subset_union_left
    exact fun x hx => h (Or.inr hx)
  · intro hsub
    exact hU.prop.IccExtend_eq hst hsub hsU htU

/-- If `x` lies in a loop-cancellation `U`, then some open interval `(c, d) ⊆ U` around `x` has
both endpoints outside `U`; moreover `c = sInf C` and `d = sSup C` for the component `C` of `x`
in `U`. -/
private lemma exists_component_endpoints_of_mem {f : unitInterval → X} {U : Set ℝ}
    (hU : IsLoopCancellation f U) {x : ℝ} (hx : x ∈ U) :
    ∃ c d : ℝ, x ∈ Ioo c d ∧ Ioo c d ⊆ U ∧ c ∉ U ∧ d ∉ U ∧
      c = sInf (connectedComponentIn U x) ∧ d = sSup (connectedComponentIn U x) := by
  have hbdd : BddBelow U := ⟨0, fun _ hy => (hU.subset hy).1.le⟩
  have habdd : BddAbove U := ⟨1, fun _ hy => (hU.subset hy).2.le⟩
  have hbC : BddBelow (connectedComponentIn U x) :=
    hbdd.mono (connectedComponentIn_subset U x)
  have haC : BddAbove (connectedComponentIn U x) :=
    habdd.mono (connectedComponentIn_subset U x)
  have hCeq := hU.isOpen.connectedComponentIn_eq_Ioo hx hbC haC
  have hxIoo : x ∈ Ioo (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) := by
    rw [← hCeq]
    exact mem_connectedComponentIn hx
  refine ⟨sInf (connectedComponentIn U x), sSup (connectedComponentIn U x), hxIoo, ?_, ?_, ?_, rfl,
    rfl⟩
  · rw [← hCeq]
    exact connectedComponentIn_subset U x
  · exact hU.isOpen.sInf_connectedComponentIn_notMem hx hbC
  · exact hU.isOpen.sSup_connectedComponentIn_notMem hx haC

/-- If `W` is a loop-cancellation, `a < t ≤ u < b`, `Icc t u ⊆ W` and `a, b ∉ W`, then there are
`c ∈ [a, t]` and `d ∈ [u, b]` at which the extension of `f` agrees (the endpoints of the component
of `t` in `W`). -/
private lemma exists_component_endpoints {f : unitInterval → X} {W : Set ℝ}
    (hW : IsLoopCancellation f W) {a b t u : ℝ} (hat : a < t) (htu : t ≤ u) (hub : u < b)
    (htuW : Icc t u ⊆ W) (haW : a ∉ W) (hbW : b ∉ W) :
    ∃ c d : ℝ, a ≤ c ∧ c ≤ t ∧ u ≤ d ∧ d ≤ b ∧
      Set.IccExtend zero_le_one f c = Set.IccExtend zero_le_one f d := by
  obtain ⟨c, d, htIoo, hIoo_sub, hcW, hdW, -, -⟩ :=
    exists_component_endpoints_of_mem hW (htuW ⟨le_rfl, htu⟩)
  have hcd : c < d := htIoo.1.trans htIoo.2
  have hac : a ≤ c := le_of_not_gt fun hca => haW (hIoo_sub ⟨hca, hat.trans htIoo.2⟩)
  have hud : u ≤ d := le_of_not_gt fun hdu => hdW (htuW ⟨htIoo.2.le, hdu.le⟩)
  have hdb : d ≤ b := le_of_not_gt fun hbd =>
    hbW (hIoo_sub ⟨htIoo.1.trans (htu.trans_lt hub), hbd⟩)
  exact ⟨c, d, hac, htIoo.1.le, hud, hdb, hW.IccExtend_eq hcd hIoo_sub hcW hdW⟩

/-- If `f` permits loop deletion and there are loops with ends `l n ∈ [a, p n]` and
`r n ∈ [q n, b]`, where `p n → a` and `q n → b`, then the extension of `f` agrees at `a` and `b`. -/
private lemma eq_of_close_loops {f : unitInterval → X} (hld : PermitsLoopDeletion f) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) {p q : ℕ → ℝ}
    (hp_mem : ∀ n, p n ∈ Ioo a b) (hq_mem : ∀ n, q n ∈ Ioo a b) (hpq : ∀ k l, p k < q l)
    (hplim : Tendsto p atTop (𝓝 a)) (hqlim : Tendsto q atTop (𝓝 b)) {l r : ℕ → ℝ}
    (hl : ∀ n, a ≤ l n) (hlp : ∀ n, l n ≤ p n) (hqr : ∀ n, q n ≤ r n) (hrb : ∀ n, r n ≤ b)
    (hlr : ∀ n, Set.IccExtend zero_le_one f (l n) = Set.IccExtend zero_le_one f (r n)) :
    Set.IccExtend zero_le_one f a = Set.IccExtend zero_le_one f b := by
  have hab : a < b := (hp_mem 0).1.trans (hp_mem 0).2
  have ha1 : a ≤ 1 := hab.le.trans hb1
  have hb0 : 0 ≤ b := ha0.trans hab.le
  let s : unitInterval := ⟨a, ha0, ha1⟩
  let t : unitInterval := ⟨b, hb0, hb1⟩
  let s' : ℕ → unitInterval := fun n =>
    ⟨l n, ha0.trans (hl n), (hlp n).trans ((hp_mem n).2.le.trans hb1)⟩
  let t' : ℕ → unitInterval := fun n =>
    ⟨r n, ha0.trans ((hq_mem n).1.le.trans (hqr n)), (hrb n).trans hb1⟩
  have hclose : ∀ ε > (0 : ℝ), ∃ s' t' : unitInterval, s ≤ s' ∧ s' < t' ∧ t' ≤ t ∧
      (s' : ℝ) - s < ε ∧ (t : ℝ) - t' < ε ∧ f s' = f t' := by
    intro ε hε
    have hev : ∀ᶠ n in atTop, p n - a < ε ∧ b - q n < ε :=
      (((tendsto_order.1 hplim).2 (a + ε) (by linarith)).and
        ((tendsto_order.1 hqlim).1 (b - ε) (by linarith))).mono fun n hn =>
          ⟨by linarith [hn.1], by linarith [hn.2]⟩
    obtain ⟨n, hpn, hqn⟩ := hev.exists
    refine ⟨s' n, t' n, hl n, ?_, hrb n, ?_, ?_, ?_⟩
    · exact (hlp n).trans_lt ((hpq n n).trans_le (hqr n))
    · dsimp only [s', s]; have := hlp n; linarith
    · dsimp only [t', t]; have := hqr n; linarith
    · have hfr : Set.IccExtend zero_le_one f (s' n : ℝ) =
          Set.IccExtend zero_le_one f (t' n : ℝ) := hlr n
      simpa only [Set.IccExtend_val] using hfr
  have hfg : f s = f t := hld.eq hclose
  rw [Set.IccExtend_of_mem zero_le_one f ⟨ha0, ha1⟩,
    Set.IccExtend_of_mem zero_le_one f ⟨hb0, hb1⟩]
  exact hfg

/-- The union of a chain of loop-cancellations is a loop-cancellation when `f` permits loop
deletion. -/
private lemma isLoopCancellation_sUnion {f : unitInterval → X} (hld : PermitsLoopDeletion f)
    {c : Set (Set ℝ)} (hc : c ⊆ {U | IsLoopCancellation f U})
    (hchain : IsChain (· ⊆ ·) c) :
    IsLoopCancellation f (⋃₀ c) := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · simp
  refine ⟨isOpen_sUnion (fun W hW => (hc hW).isOpen),
    sUnion_subset (fun W hW => (hc hW).subset), ?_⟩
  intro a b hab hsub haV hbV
  obtain ⟨ha0, hb1⟩ := (Ioo_subset_Ioo_iff hab).mp
    (hsub.trans (sUnion_subset fun W hW => (hc hW).subset))
  obtain ⟨p, q, _, _, hp_mem, hq_mem, hpq, hplim, hqlim⟩ :=
    exists_seq_strictAnti_strictMono_tendsto hab
  have hcover : ∀ n : ℕ, ∃ W ∈ c, Icc (p n) (q n) ⊆ W := by
    intro n
    refine (isCompact_Icc (a := p n) (b := q n)).elim_directedOn_cover c
      (fun W hW => (hc hW).isOpen) ?_ hchain.directedOn hne
    intro z hz
    exact hsub ⟨(hp_mem n).1.trans_le hz.1, hz.2.trans_lt (hq_mem n).2⟩
  choose W hWc hWsub using hcover
  have hend : ∀ n : ℕ, ∃ c d : ℝ, a ≤ c ∧ c ≤ p n ∧ q n ≤ d ∧ d ≤ b ∧
      Set.IccExtend zero_le_one f c = Set.IccExtend zero_le_one f d := by
    intro n
    refine exists_component_endpoints (hc (hWc n)) (hp_mem n).1 (hpq n n).le (hq_mem n).2
      (hWsub n) ?_ ?_
    · intro ha
      exact haV (mem_sUnion.mpr ⟨W n, hWc n, ha⟩)
    · intro hb
      exact hbV (mem_sUnion.mpr ⟨W n, hWc n, hb⟩)
  choose l r hl hlp hqr hrb hlr using hend
  exact eq_of_close_loops hld ha0 hb1 hp_mem hq_mem hpq hplim hqlim hl hlp hqr hrb hlr

/-- **Maximal loop-cancellation.** Every map of the unit interval that permits loop deletion
admits a loop-cancellation maximal under inclusion. This is Lemma 3 of Brazas
(arXiv:2207.07242). -/
theorem exists_maximal_isLoopCancellation {f : unitInterval → X} (hld : PermitsLoopDeletion f) :
    ∃ U : Set ℝ, Maximal (IsLoopCancellation f) U := by
  obtain ⟨U, -, hUmax⟩ := zorn_subset_nonempty {U : Set ℝ | IsLoopCancellation f U}
    (fun c hc hchain _ =>
      ⟨⋃₀ c, isLoopCancellation_sUnion hld hc hchain, fun s hs => subset_sUnion_of_mem hs⟩)
    ∅ (isLoopCancellation_empty f)
  exact ⟨U, hUmax⟩

/-- **A maximal loop-cancellation is collapsible.** If a loop-cancellation is maximal under
inclusion, then no two of its connected components share an endpoint, in the sense of
`Set.IsCollapsible`. This is Remark 2 of Brazas (arXiv:2207.07242). -/
theorem _root_.Maximal.isCollapsible {f : unitInterval → X} {U : Set ℝ}
    (hmax : Maximal (IsLoopCancellation f) U) : Set.IsCollapsible U := by
  rw [Set.isCollapsible_def]
  intro a b c hab hbc habU hbcU
  by_contra hbU
  have hU : IsLoopCancellation f U := hmax.prop
  obtain ⟨x, hxab⟩ := nonempty_Ioo.mpr hab
  obtain ⟨y, hybc⟩ := nonempty_Ioo.mpr hbc
  -- Extend the two intervals to the components of `U` on either side of `b`.
  obtain ⟨c₁, d₁, hxIoo, hIoo₁U, hc₁U, hd₁U, -, hd₁_def⟩ :=
    exists_component_endpoints_of_mem hU (habU hxab)
  obtain ⟨c₂, d₂, hyIoo, hIoo₂U, hc₂U, hd₂U, hc₂_def, -⟩ :=
    exists_component_endpoints_of_mem hU (hbcU hybc)
  have hc₁b : c₁ < b := hxIoo.1.trans hxab.2
  have hbd₂ : b < d₂ := hybc.1.trans hyIoo.2
  -- The component of `x` ends at `b`, and the component of `y` starts at `b`.
  have hbd₁ : b ≤ d₁ := by
    by_contra h
    exact hd₁U (habU ⟨hxab.1.trans hxIoo.2, lt_of_not_ge h⟩)
  have hd₁b : d₁ ≤ b := by
    rw [hd₁_def]
    exact sSup_connectedComponentIn_le hbU hxab.2 (habU hxab)
  have hd₁_eq : d₁ = b := le_antisymm hd₁b hbd₁
  have hbc₂ : b ≤ c₂ := by
    rw [hc₂_def]
    exact le_sInf_connectedComponentIn hbU hybc.1 (hbcU hybc)
  have hc₂b : c₂ ≤ b := by
    by_contra h
    exact hc₂U (hbcU ⟨lt_of_not_ge h, hyIoo.1.trans hybc.2⟩)
  have hc₂_eq : c₂ = b := le_antisymm hc₂b hbc₂
  have hIoo₁b : Ioo c₁ b ⊆ U := by rw [← hd₁_eq]; exact hIoo₁U
  have hIoo₂b : Ioo b d₂ ⊆ U := by rw [← hc₂_eq]; exact hIoo₂U
  have hloop : Set.IccExtend zero_le_one f c₁ = Set.IccExtend zero_le_one f d₂ :=
    (hU.IccExtend_eq hc₁b hIoo₁b hc₁U hbU).trans (hU.IccExtend_eq hbd₂ hIoo₂b hbU hd₂U)
  have hc₁0 : 0 ≤ c₁ := ((Ioo_subset_Ioo_iff hc₁b).mp (hIoo₁b.trans hU.subset)).1
  have hd₂1 : d₂ ≤ 1 := ((Ioo_subset_Ioo_iff hbd₂).mp (hIoo₂b.trans hU.subset)).2
  exact hbU ((hmax.IccExtend_eq_iff (hc₁b.trans hbd₂) hc₁0 hd₂1 hc₁U hd₂U).mp hloop
    ⟨hc₁b, hbd₂⟩)

end TauCeti

namespace Path

/-- **Maximal loop-cancellation.** Every path in a Hausdorff space admits a loop-cancellation
maximal under inclusion. This is Lemma 3 of Brazas (arXiv:2207.07242), derived from
`TauCeti.exists_maximal_isLoopCancellation` and `Continuous.permitsLoopDeletion`. -/
theorem exists_maximal_isLoopCancellation {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X}
    (γ : Path x y) :
    ∃ U : Set ℝ, Maximal (TauCeti.IsLoopCancellation γ) U :=
  TauCeti.exists_maximal_isLoopCancellation γ.continuous.permitsLoopDeletion

end Path

/-! ## A path contains an arc -/

section Arc

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- If the range of every path in `X` is closed, every continuous map from the unit interval to `X`
permits loop deletion: if it takes equal values at points arbitrarily close to `s` from the right
and to `t` from the left, it takes equal values at `s` and `t`. -/
theorem Continuous.eq_of_frequently_nhdsGE_prod_nhdsLE_of_isClosed_range
    (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ)) {f : I → X} (hf : Continuous f) {s t : I}
    (h : ∃ᶠ p in 𝓝[≥] s ×ˢ 𝓝[≤] t, f p.1 = f p.2) : f s = f t := by
  by_contra hne
  -- `f` avoids `f t` on some interval `[s, u]`, so near `t` it avoids the closed set `f '' [s, u]`.
  have hct : IsClosed {f t} := by simpa using hf.isClosed_image_Icc_of_isClosed_range hX t t
  obtain ⟨u, -, hu, hsub⟩ := exists_Icc_mem_subset_of_mem_nhdsGE
    (mem_nhdsWithin_of_mem_nhds ((hct.isOpen_compl.preimage hf).mem_nhds hne))
  have ht : ∀ᶠ r in 𝓝[≤] t, f r ∉ f '' Icc s u :=
    mem_nhdsWithin_of_mem_nhds
      (((hf.isClosed_image_Icc_of_isClosed_range hX s u).isOpen_compl.preimage hf).mem_nhds
        fun ⟨r, hr, hrt⟩ ↦ hsub hr hrt)
  exact h (((eventually_mem_set.2 hu).prod_mk ht).mono fun p hp hfp ↦
    hp.2 ⟨p.1, hp.1, hfp⟩)

namespace Path

/-- **A path contains an arc**, general form. Suppose that a path between distinct points permits
loop deletion: if `s < t` and the path takes equal values at points arbitrarily close to `s` from
the right and to `t` from the left, then it takes equal values at `s` and `t`. Then there is an
injective path between the same points inside the range of the given one. -/
theorem exists_injective_path_range_subset_of_loopDeletion (γ : Path x y)
    (hγ : ∀ s t, s < t → (∃ᶠ p in 𝓝[≥] s ×ˢ 𝓝[≤] t, γ p.1 = γ p.2) → γ s = γ t) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ := by
  obtain ⟨A, hA, h0, h1, hloop⟩ := TauCeti.exists_isClosed_forall_eq_iff hγ
  obtain ⟨q, hq, -, hq0, hq1, hsurj, hqA⟩ := hA.exists_collapsing_gaps h0 h1
    (TauCeti.pairwiseDisjoint_Icc_of_forall_eq_iff hloop)
    (ne_empty_iff_nonempty.1 fun h ↦ hxy <| by simpa using (hloop 0 h0 1 h1 zero_lt_one).2 h)
  -- On `A` the collapsing map identifies the same points as the path.
  have hiff (s t : A) : q s = q t ↔ γ s = γ t := by
    rcases lt_trichotomy (s : I) t with h | h | h
    · rw [hqA s s.property t t.property h, hloop s s.property t t.property h]
    · simp [h]
    · rw [eq_comm, hqA t t.property s s.property h, @eq_comm _ (γ s),
        hloop t t.property s s.property h]
  -- Since `A` is compact, the path restricted to `A` descends along the collapsing map.
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  let p : C(A, I) := ⟨fun s ↦ q s, hq.continuous.comp continuous_subtypeVal⟩
  have hp : Surjective p := fun z ↦ (hsurj (mem_univ z)).elim fun s hs ↦ ⟨⟨s, hs.1⟩, hs.2⟩
  let γA : C(A, X) := ⟨fun s ↦ γ s, by fun_prop⟩
  have hpγ : FactorsThrough γA p := fun s t h ↦ (hiff s t).1 h
  have hpq : IsQuotientMap p := .of_surjective_continuous hp p.continuous
  let g : C(I, X) := hpq.lift γA hpγ
  have hg (s : A) : g (q s) = γ s := DFunLike.congr_fun (hpq.lift_comp γA hpγ) s
  refine ⟨⟨g, ?_, ?_⟩, fun a b hab ↦ ?_, ?_⟩
  · simpa [hq0] using hg ⟨0, h0⟩
  · simpa [hq1] using hg ⟨1, h1⟩
  · obtain ⟨s, rfl⟩ := hp a
    obtain ⟨t, rfl⟩ := hp b
    exact (hiff s t).2 (((hg s).symm.trans hab).trans (hg t))
  · rintro _ ⟨a, rfl⟩
    obtain ⟨s, rfl⟩ := hp a
    exact ⟨s, (hg s).symm⟩

/-- **A path contains an arc.** In a Hausdorff space, the range of every path between distinct
points contains the range of an injective path between them. -/
theorem exists_injective_path_range_subset [T2Space X] (γ : Path x y) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ :=
  γ.exists_injective_path_range_subset_of_loopDeletion
    (fun _ _ _ ↦ γ.continuous.eq_of_frequently_nhdsGE_prod_nhdsLE) hxy

/-- **A path contains an arc**, for spaces that need not be Hausdorff. If the range of every path in
`X` is closed, the range of every path between distinct points contains the range of an injective
path between them. -/
theorem exists_injective_path_range_subset_of_isClosed_range
    (hX : ∀ (a b : X) (γ : Path a b), IsClosed (range γ)) (γ : Path x y) (hxy : x ≠ y) :
    ∃ γ' : Path x y, Injective γ' ∧ range γ' ⊆ range γ :=
  γ.exists_injective_path_range_subset_of_loopDeletion
    (fun _ _ _ ↦ γ.continuous.eq_of_frequently_nhdsGE_prod_nhdsLE_of_isClosed_range hX) hxy

end Path

end Arc

end

end
