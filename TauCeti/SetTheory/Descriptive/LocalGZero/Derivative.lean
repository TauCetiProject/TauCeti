/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.LocalGZero.Approximation
import Mathlib.Data.Fintype.Vector
import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.SetTheory.Descriptive.InvariantSeparation

/-!
# The derivative in the local G₀ dichotomy

A stage of Miller's construction consists of a smooth equivalence relation `F` containing `E`
and a Borel set `Y`. The complement of `Y` is covered by countably many Borel sets independent
for the part of `G` inside the classes of `F`.

For Miller's even/odd data, the first points of a terminal approximation at an even level
form an independent analytic set. Remove a Borel independent superset from `Y`. At an odd
level an invariant Borel set separates the two analytic sets of points. Split the classes
of `F` along that set. Doing this for all terminal approximations at once eliminates their
compatible local approximations and makes their predecessors terminal when all one-step
extensions were terminal.

Countable intersections preserve the cover condition. Iterating the derivative below `ω₁`
therefore gives a decreasing sequence of stages. Since there are only countably many global
approximations, the terminal set stabilizes. At that point the level-zero approximation
either gives a coloring or starts a chain of approximations for fusion.

## Main results

* `TauCeti.LocalGZero.Data.exists_stage_localApproximations_eq_empty` constructs a refinement
  eliminating all terminal approximations.
* `TauCeti.LocalGZero.Data.exists_extends_not_isTerminal` gives Miller's Lemma 10 in
  contrapositive form.
* `TauCeti.LocalGZero.Stage.exists_forall_le_terminalSet_eq` gives a countable stage beyond
  which the terminal set is constant.
* `TauCeti.LocalGZero.Data.exists_stage_hasCountableBorelColoring_or_exists_extends` gives
  the coloring alternative or the chain needed to build the continuous homomorphism.

## References

* B. D. Miller, *Forceless, ineffective, powerless proofs of descriptive dichotomy theorems.
  Lecture III: the Harrington–Kechris–Louveau theorem* (2009), Lemmas 6–10, pp. 4–5.
-/

public section

open Set MeasureTheory

namespace TauCeti.LocalGZero

variable {X : Type*} {n : ℕ} {S : Data X}

namespace Data

/-! ### The compatible local approximations form a Borel set -/

section Analytic

variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {p : GlobalApproximation n} {F : Setoid X} {Y : Set X}

/-- In a Hausdorff space, for continuous parametrizations, a Borel equivalence relation `F` and a
Borel set `Y`, the local approximations compatible with `p`, `F` and `Y` form a Borel set. -/
theorem measurableSet_localApproximations (hpoint : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k)) (hF : MeasurableSet {q : X × X | F q.1 q.2})
    (hY : MeasurableSet Y) : MeasurableSet (S.localApproximations p F Y) := by
  have hpt (s : List.Vector Bool n) : Continuous
      fun l : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ) => S.point (l.1 s) := by
    fun_prop
  have hlocal : IsClosed {l : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ) |
      S.IsLocalApproximation l.1 l.2} := by
    simp only [isLocalApproximation_iff, ofPred_forall]
    exact isClosed_iInter fun e => isClosed_eq (by have := hedge e.index; fun_prop)
      ((hpt _).prodMk (hpt _))
  have htrunc : IsClosed {l : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ) |
      GlobalApproximation.truncate l.1 l.2 = p} := by
    have hvec (y : ℕ → ℕ) (v : List.Vector ℕ n) :
        (List.ofFn fun j : Fin n => y j) = v.toList ↔ ∀ j : Fin n, y j = v.get j := by
      conv_lhs => rw [← List.Vector.ofFn_get v, List.Vector.toList_ofFn, List.ofFn_inj, funext_iff]
    simp only [GlobalApproximation.ext_iff, funext_iff, ← List.Vector.toList_injective.eq_iff,
      GlobalApproximation.toList_point_truncate, GlobalApproximation.toList_edge_truncate, hvec]
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun s => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun e => isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const)
  have hrel : MeasurableSet {l : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ) |
      ∀ s s', F (S.point (l.1 s)) (S.point (l.1 s'))} := by
    simp only [ofPred_forall]
    exact .iInter fun s => .iInter fun s' => ((hpt s).measurable.prodMk (hpt s').measurable) hF
  have hmem : MeasurableSet {l : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ) |
      ∀ s, S.point (l.1 s) ∈ Y} := by
    simp only [ofPred_forall]
    exact .iInter fun s => (hpt s).measurable hY
  convert hlocal.measurableSet.inter (htrunc.measurableSet.inter (hrel.inter hmem))
  ext l
  exact mem_localApproximations_iff

private theorem analyticSet_image_localApproximations (hpoint : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k)) (hF : MeasurableSet {q : X × X | F q.1 q.2})
    (hY : MeasurableSet Y) (s : List.Vector Bool n) :
    AnalyticSet ((fun l => S.point (l.1 s)) '' S.localApproximations p F Y) := by
  -- instance search does not find these two on its own
  have : PolishSpace ((List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)) := {}
  have : BorelSpace ((List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)) := Prod.borelSpace
  exact (measurableSet_localApproximations hpoint hedge hF hY).analyticSet.image_of_continuous
    (by fun_prop)

/-- In a Hausdorff space, for continuous parametrizations and Borel `F` and `Y`, the points at the
first word of index `n` of the compatible local approximations form an analytic set. -/
theorem analyticSet_fstPoints (hpoint : Continuous S.point) (hedge : ∀ k, Continuous (S.edge k))
    (hF : MeasurableSet {q : X × X | F q.1 q.2}) (hY : MeasurableSet Y) :
    AnalyticSet (S.fstPoints p F Y) := by
  convert analyticSet_image_localApproximations hpoint hedge hF hY (S.word n).1
  exact Set.ext fun _ => mem_fstPoints_iff

/-- In a Hausdorff space, for continuous parametrizations and Borel `F` and `Y`, the points at the
second word of index `n` of the compatible local approximations form an analytic set. -/
theorem analyticSet_sndPoints (hpoint : Continuous S.point) (hedge : ∀ k, Continuous (S.edge k))
    (hF : MeasurableSet {q : X × X | F q.1 q.2}) (hY : MeasurableSet Y) :
    AnalyticSet (S.sndPoints p F Y) := by
  convert analyticSet_image_localApproximations hpoint hedge hF hY (S.word n).2
  exact Set.ext fun _ => mem_sndPoints_iff

end Analytic

end Data

variable {E F : Setoid X} {Y : Set X} {G : SetRel X X}

/-! ### Stages of the derivative -/

section Stages

variable [MeasurableSpace X]

/-- The pairs `(F, Y)` of Miller's recursion, called *stages* here: `F` is a smooth equivalence
relation above `E`, and `Y` is a Borel set whose complement is covered by countably many Borel sets
independent for `F ∩ G`. -/
structure IsStage (E : Setoid X) (G : SetRel X X) (F : Setoid X) (Y : Set X) : Prop where
  /-- Every class of `E` stays in one class of `F`. -/
  le : E ≤ F
  /-- The current equivalence relation is smooth. -/
  isSmooth : F.IsSmooth
  /-- The remaining set is measurable. -/
  measurableSet : MeasurableSet Y
  /-- The removed points admit a countable cover by measurable independent sets. -/
  exists_cover : ∃ 𝓑 : Set (Set X), 𝓑.Countable ∧
    (∀ B ∈ 𝓑, MeasurableSet B ∧ SetRel.IsIndependent {q ∈ G | F q.1 q.2} B) ∧ Yᶜ ⊆ ⋃₀ 𝓑

/-- Miller's initial stage uses the universal relation and retains every point. -/
@[simp]
theorem isStage_top_univ : IsStage E G ⊤ univ :=
  ⟨le_top, Setoid.isSmooth_top, .univ, ∅, countable_empty, by simp, by simp⟩

omit [MeasurableSpace X] in
private theorem sep_subset_sep {F' : Setoid X} (hF : F' ≤ F) :
    {q ∈ G | F' q.1 q.2} ⊆ {q ∈ G | F q.1 q.2} :=
  fun _ hq => ⟨hq.1, hF hq.2⟩

/-- Shrinking `F` to a smooth equivalence relation above `E` keeps a stage. -/
theorem IsStage.of_le {F' : Setoid X} (h : IsStage E G F Y) (hE : E ≤ F')
    (hF : F' ≤ F) (hs : F'.IsSmooth) : IsStage E G F' Y := by
  obtain ⟨𝓑, hc, hB, hcov⟩ := h.exists_cover
  exact ⟨hE, hs, h.measurableSet, 𝓑, hc,
    fun B hB' => ⟨(hB B hB').1, (hB B hB').2.mono_left (sep_subset_sep hF)⟩, hcov⟩

/-- Stages are closed under countable intersections. -/
theorem isStage_iInf {ι : Type*} [Countable ι] {F : ι → Setoid X} {Y : ι → Set X}
    (h : ∀ i, IsStage E G (F i) (Y i)) : IsStage E G (⨅ i, F i) (⋂ i, Y i) := by
  choose 𝓑 hc hB hcov using fun i => (h i).exists_cover
  refine ⟨le_iInf fun i => (h i).le, Setoid.isSmooth_iInf fun i => (h i).isSmooth,
    .iInter fun i => (h i).measurableSet, ⋃ i, 𝓑 i, countable_iUnion hc, fun B hB' => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hB'
    exact ⟨(hB i B hi).1, (hB i B hi).2.mono_left (sep_subset_sep (iInf_le F i))⟩
  · rw [compl_iInter, sUnion_iUnion]
    exact iUnion_mono hcov

/-- Removing from `Y` a Borel set independent for `F ∩ G` keeps a stage. -/
theorem IsStage.sdiff (h : IsStage E G F Y) {B : Set X} (hB : MeasurableSet B)
    (hBi : SetRel.IsIndependent {q ∈ G | F q.1 q.2} B) : IsStage E G F (Y \ B) := by
  obtain ⟨𝓑, hc, h𝓑, hcov⟩ := h.exists_cover
  refine ⟨h.le, h.isSmooth, h.measurableSet.diff hB, insert B 𝓑, hc.insert B, ?_, ?_⟩
  · rintro C (rfl | hC)
    exacts [⟨hB, hBi⟩, h𝓑 C hC]
  · rw [sdiff_eq, compl_inter, compl_compl, sUnion_insert, union_comm]
    exact union_subset_union_right B hcov

/-- A stage `(F, ∅)` gives a countable Borel coloring of `F ∩ G`. -/
theorem IsStage.hasCountableBorelColoring (h : IsStage E G F ∅) :
    SetRel.HasCountableBorelColoring {q ∈ G | F q.1 q.2} := by
  obtain ⟨𝓑, hc, h𝓑, hcov⟩ := h.exists_cover
  rw [compl_empty, univ_subset_iff] at hcov
  exact SetRel.hasCountableBorelColoring_iff_exists_countable.2 ⟨𝓑, hc, h𝓑, hcov⟩

end Stages

/-- A stage of the derivative for the equivalence relation `E` and graph `G`. -/
@[ext]
structure Stage [MeasurableSpace X] (E : Setoid X) (G : SetRel X X) where
  /-- The current smooth equivalence relation. -/
  F : Setoid X
  /-- The remaining points. -/
  Y : Set X
  /-- The relation and remaining set satisfy the stage conditions. -/
  isStage : IsStage E G F Y

/-- At a countable limit take both intersections. The empty intersection gives the
initial stage `(⊤, univ)`. -/
private noncomputable def Stage.intersect [MeasurableSpace X] {ι : Type*} [Countable ι]
    (s : ι → Stage E G) : Stage E G where
  F := ⨅ i, (s i).F
  Y := ⋂ i, (s i).Y
  isStage := isStage_iInf fun i => (s i).isStage

/-! ### Refutable approximations -/

section Refutable

open Data

variable [MeasurableSpace X]

/-- A global approximation is *refutable* when some stage leaves it without a compatible local
approximation. -/
private def Data.IsRefutable (S : Data X) (E : Setoid X) (G : SetRel X X)
    (p : GlobalApproximation n) : Prop :=
  ∃ F Y, IsStage E G F Y ∧ S.localApproximations p F Y = ∅

variable [TopologicalSpace X] [T2Space X] [BorelSpace X] {p : GlobalApproximation n}

/-- Let `X` be a Hausdorff space, `S.point` continuous, every `S.edge k` continuous,
and `G` analytic. At an index whose two words agree and whose edges cover `G`, an approximation
that is terminal for some stage is refutable. -/
private theorem IsStage.isRefutable_of_word_eq (h : IsStage E G F Y) (hpoint : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k))
    (hG : AnalyticSet G) (hp : S.IsTerminal p F Y) (hw : (S.word n).2 = (S.word n).1)
    (hGn : G ⊆ range (S.edge n)) : S.IsRefutable E G p := by
  have hF := h.isSmooth.measurableSet_setOf
  have hFG : AnalyticSet {q ∈ G | F q.1 q.2} := by
    have hm : MeasurableSet[borel (X × X)] {q : X × X | F q.1 q.2} :=
      prod_le_borel_prod _ hF
    borelize (X × X)
    exact hG.inter_measurableSet hm
  obtain ⟨B, hBm, hAB, hB⟩ := SetRel.exists_measurableSet_isIndependent_superset hFG
    (analyticSet_fstPoints hpoint hedge hF h.measurableSet) (hp.isIndependent_fstPoints hw hGn)
  refine ⟨F, Y \ B, h.sdiff hBm hB, eq_empty_of_forall_notMem fun l hl => ?_⟩
  exact ((mem_localApproximations_iff.1 hl).2.2.2 _).2 (hAB (mem_fstPoints_iff.2
    ⟨l, localApproximations_mono le_rfl sdiff_subset hl, rfl⟩))

/-- Let `X` be a Hausdorff space, `S.point` and every `S.edge k` continuous, and `E` analytic. At an
index whose edges cover the graph of `E`, an approximation that is terminal for some stage is
refutable. -/
private theorem IsStage.isRefutable_of_subset_range (h : IsStage E G F Y)
    (hpoint : Continuous S.point) (hedge : ∀ k, Continuous (S.edge k))
    (hE : AnalyticSet {q : X × X | E q.1 q.2}) (hp : S.IsTerminal p F Y)
    (hEn : {q : X × X | E q.1 q.2} ⊆ range (S.edge n)) : S.IsRefutable E G p := by
  have hF := h.isSmooth.measurableSet_setOf
  obtain ⟨C, hCm, hCinv, hAC, hBC⟩ := E.exists_invariant_measurableSet_separating hE
    (analyticSet_fstPoints hpoint hedge hF h.measurableSet)
    (analyticSet_sndPoints hpoint hedge hF h.measurableSet) (hp.disjoint_image_quotientMk hEn h.le)
  have hEC : E ≤ Setoid.ker (· ∈ C) := fun x y hxy => Setoid.ker_def.2 <| propext <| by
    rw [← hCinv, mem_preimage, mem_preimage, Quotient.sound hxy]
  refine ⟨F ⊓ Setoid.ker (· ∈ C), Y, h.of_le (le_inf h.le hEC) inf_le_left
    (h.isSmooth.inf_ker (measurable_mem.2 hCm)), eq_empty_of_forall_notMem fun l hl => ?_⟩
  -- the points of `l` at the two words of index `n` are separated by `C`
  have hl' := localApproximations_mono (F' := F) inf_le_left Subset.rfl hl
  have hrel := (mem_localApproximations_iff.1 hl).2.2.1 (S.word n).1 (S.word n).2
  have hiff := Setoid.ker_def.1 hrel.2
  exact disjoint_left.1 hBC (hiff ▸ hAC (mem_fstPoints_iff.2 ⟨l, hl', rfl⟩))
    (mem_sndPoints_iff.2 ⟨l, hl', rfl⟩)

end Refutable

namespace Data

section Derivative

variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **Miller's derivative step** (Lemmas 7 and 9). Suppose `E` and `G` are analytic and the
parametrizations are continuous. At each index suppose either the two words agree and the
edges cover `G`, or the edges cover the graph of `E`. Then every stage has a refinement at
which no previously terminal approximation has a compatible local approximation. -/
theorem exists_stage_localApproximations_eq_empty (hX : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k))
    (hE : AnalyticSet {q : X × X | E q.1 q.2}) (hG : AnalyticSet G)
    (hS : ∀ k, ((S.word k).2 = (S.word k).1 ∧ G ⊆ range (S.edge k)) ∨
      {q : X × X | E q.1 q.2} ⊆ range (S.edge k))
    (s : Stage E G) :
    ∃ t : Stage E G, t.F ≤ s.F ∧ t.Y ⊆ s.Y ∧
      ∀ {n} (p : GlobalApproximation n), S.IsTerminal p s.F s.Y →
        S.localApproximations p t.F t.Y = ∅ := by
  let P := ↥(S.terminalSet s.F s.Y)
  have href (p : P) : S.IsRefutable E G p.val.2 := by
    have hp := mem_terminalSet_iff.1 p.property
    rcases hS p.val.1 with ⟨hw, hGn⟩ | hEn
    · exact s.isStage.isRefutable_of_word_eq hX hedge hG hp hw hGn
    · exact s.isStage.isRefutable_of_subset_range hX hedge hE hp hEn
  choose F Y hFY hempty using href
  -- Include the input stage even when there are no terminal approximations.
  let t : Option P → Stage E G := fun i => i.elim s fun p => ⟨F p, Y p, hFY p⟩
  refine ⟨Stage.intersect t, iInf_le (fun i => (t i).F) none,
    iInter_subset (fun i => (t i).Y) none, ?_⟩
  intro n p hp
  let i : P := ⟨⟨n, p⟩, mem_terminalSet_iff.2 hp⟩
  exact subset_empty_iff.1 <| (localApproximations_mono
    (iInf_le (fun j => (t j).F) (some i))
    (iInter_subset (fun j => (t j).Y) (some i))).trans (hempty i).subset

end Derivative

/-- **Miller's Lemma 10**, contrapositively. Suppose the derivative eliminates all terminal
approximations. If `p` is nonterminal after the step, it has a one-step extension which was
nonterminal before the step and still has a compatible local approximation. -/
theorem exists_extends_not_isTerminal {F' : Setoid X} {Y' : Set X}
    {p : GlobalApproximation n}
    (hkill : ∀ q : GlobalApproximation (n + 1), S.IsTerminal q F Y →
      S.localApproximations q F' Y' = ∅)
    (hp : ¬ S.IsTerminal p F' Y') :
    ∃ q : GlobalApproximation (n + 1), q.Extends p ∧ ¬ S.IsTerminal q F Y ∧
      (S.localApproximations q F' Y').Nonempty := by
  rw [isTerminal_iff] at hp
  push Not at hp
  obtain ⟨q, hq, hne⟩ := hp
  exact ⟨q, hq, fun ht => hne.ne_empty (hkill q ht), hne⟩

end Data

/-! ## Iterating the derivative -/

open Ordinal Cardinal Order

namespace Stage

variable [MeasurableSpace X]

variable (d : Stage E G → Stage E G)

/-- Transfinite iteration of a choice of derivative below the first uncountable ordinal. -/
noncomputable def stages (a : Ordinal.{0}) : a < ω₁ → Stage E G :=
  limitRecOn (motive := fun a => a < ω₁ → Stage E G) a
    (fun _ => ⟨⊤, univ, isStage_top_univ⟩)
    (fun _ prev ha => d (prev (lt_trans (lt_add_one _) ha)))
    (fun a _ prev ha =>
      have : Countable (Iio a) := (countable_Iio_of_lt_omega_one ha).to_subtype
      intersect fun i : Iio a => prev i i.property (i.property.trans ha))

/-- The initial stage relates all points and retains the entire space. -/
@[simp]
theorem stages_zero : stages d 0 (omega_pos 1) = ⟨⊤, univ, isStage_top_univ⟩ := by
  rw [stages, limitRecOn_zero]

/-- At a successor ordinal the chosen derivative acts on the preceding stage. -/
@[simp]
theorem stages_add_one {a : Ordinal.{0}} (ha : a + 1 < ω₁) :
    stages d (a + 1) ha = d (stages d a (lt_trans (lt_add_one _) ha)) := by
  rw [stages, limitRecOn_add_one]
  rfl

/-- At a countable limit, both coordinates are intersections of all earlier coordinates. -/
theorem stages_limit {a : Ordinal.{0}} (ha : a < ω₁) (hlim : IsSuccLimit a) :
    (stages d a ha).F = ⨅ i : Iio a, (stages d i (i.property.trans ha)).F ∧
    (stages d a ha).Y = ⋂ i : Iio a, (stages d i (i.property.trans ha)).Y := by
  rw [stages, limitRecOn_limit _ _ _ _ hlim]
  exact ⟨rfl, rfl⟩

/-- If the derivative shrinks both coordinates, so does passage to any later stage. -/
theorem stages_anti (hd : ∀ s, (d s).F ≤ s.F ∧ (d s).Y ⊆ s.Y)
    {a b : Ordinal.{0}} (ha : a < ω₁) (hb : b < ω₁) (hab : a ≤ b) :
    (stages d b hb).F ≤ (stages d a ha).F ∧ (stages d b hb).Y ⊆ (stages d a ha).Y := by
  induction b using limitRecOn with
  | zero =>
    obtain rfl := nonpos_iff_eq_zero.1 hab
    exact ⟨le_rfl, Subset.rfl⟩
  | add_one b ih =>
    rcases hab.eq_or_lt with rfl | h
    · exact ⟨le_rfl, Subset.rfl⟩
    rw [stages_add_one]
    have hb' := lt_trans (lt_add_one b) hb
    obtain ⟨hF, hY⟩ := ih hb' (lt_add_one_iff.1 h)
    exact ⟨(hd _).1.trans hF, (hd _).2.trans hY⟩
  | limit b hlim _ =>
    rcases hab.eq_or_lt with rfl | h
    · exact ⟨le_rfl, Subset.rfl⟩
    obtain ⟨hF, hY⟩ := stages_limit d hb hlim
    rw [hF, hY]
    exact ⟨iInf_le _ (⟨a, h⟩ : Iio b), iInter_subset _ (⟨a, h⟩ : Iio b)⟩

/-- If the derivative shrinks both coordinates, the terminal set stays constant from some
countable stage onward. -/
theorem exists_forall_le_terminalSet_eq (S : Data X)
    (hd : ∀ s, (d s).F ≤ s.F ∧ (d s).Y ⊆ s.Y) :
    ∃ a : Iio (ω₁ : Ordinal.{0}), ∀ b : Iio (ω₁ : Ordinal.{0}), a ≤ b →
      S.terminalSet (stages d a a.property).F (stages d a a.property).Y =
        S.terminalSet (stages d b b.property).F (stages d b b.property).Y := by
  let T (a : Iio (ω₁ : Ordinal.{0})) :=
    S.terminalSet (stages d a a.property).F (stages d a a.property).Y
  have hT : Monotone T := by
    intro a b hab
    obtain ⟨hF, hY⟩ := stages_anti d hd a.property b.property hab
    exact Data.terminalSet_anti hF hY
  -- Choose one witnessing stage for each approximation that ever becomes terminal.
  choose r hr using fun p : ↥(⋃ a, T a) => mem_iUnion.1 p.property
  let a : Iio (ω₁ : Ordinal.{0}) := ⟨⨆ p, (r p).val, iSup_lt_omega_one fun p => (r p).property⟩
  refine ⟨a, fun b hab => Subset.antisymm (hT hab) ?_⟩
  intro p hp
  let q : ↥(⋃ a, T a) := ⟨p, mem_iUnion.2 ⟨b, hp⟩⟩
  have hqa : r q ≤ a := Ordinal.le_iSup (fun p => (r p).val) q
  exact hT hqa (hr q)

end Stage

namespace Data

/-- The nonterminal branch of the stable stage. Miller's Lemma 10 ensures that a
nonterminal approximation has a nonterminal one-step extension. -/
private theorem exists_approximations_of_not_isTerminal
    (hzero : ¬ S.IsTerminal (n := 0) default F Y)
    (hkill : ∀ {n} (p : GlobalApproximation n), S.IsTerminal p F Y →
      S.localApproximations p F Y = ∅) :
    ∃ p : ∀ n, GlobalApproximation n, (∀ n, (p (n + 1)).Extends (p n)) ∧
      ∀ n, (S.localApproximations (p n) F Y).Nonempty := by
  let P (n : ℕ) := {p : GlobalApproximation n // ¬ S.IsTerminal p F Y}
  have step (n : ℕ) (p : P n) :
      ∃ q : P (n + 1), q.val.Extends p.val ∧ (S.localApproximations q.val F Y).Nonempty := by
    obtain ⟨q, hq, ht, hl⟩ := exists_extends_not_isTerminal hkill p.property
    exact ⟨⟨q, ht⟩, hq, hl⟩
  choose next hnext hlocal using step
  let p (n : ℕ) : P n := Nat.rec (motive := P) ⟨default, hzero⟩ next n
  refine ⟨fun n => (p n).val, fun n => hnext n (p n), ?_⟩
  rintro (_ | n)
  · -- Any point of the first extension supplies the single point at level zero.
    obtain ⟨l, hl⟩ := hlocal 0 (p 0)
    exact ⟨(fun _ => l.1 (S.word 1).1, isEmptyElim),
      mem_localApproximations_zero_iff.2 ((mem_localApproximations_iff.1 hl).2.2.2 _)⟩
  · exact hlocal n (p n)

/-- **The coloring alternative and the input to fusion** in Miller's local G₀ dichotomy.
Suppose `X` is Hausdorff with its Borel σ-algebra, `E` and `G` are analytic, and the point
and edge parametrizations are continuous with `S.point` surjective. At each index either the
two words agree and the edges cover `G`, or the edges cover the graph of `E`.
In `Data.ofEvenOdd` these cases occur at even and odd indices respectively.

At a single stage either the part of `G` inside the smooth classes has a countable Borel
coloring, or there is a chain of successive global approximations, each admitting a
compatible local approximation at that stage. -/
theorem exists_stage_hasCountableBorelColoring_or_exists_extends
    [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (hX : Continuous S.point)
    (hsurj : Function.Surjective S.point) (hedge : ∀ k, Continuous (S.edge k))
    (hE : AnalyticSet {q : X × X | E q.1 q.2}) (hG : AnalyticSet G)
    (hS : ∀ k, ((S.word k).2 = (S.word k).1 ∧ G ⊆ range (S.edge k)) ∨
      {q : X × X | E q.1 q.2} ⊆ range (S.edge k)) :
    ∃ s : Stage E G, SetRel.HasCountableBorelColoring {q ∈ G | s.F q.1 q.2} ∨
      ∃ p : ∀ n, GlobalApproximation n, (∀ n, (p (n + 1)).Extends (p n)) ∧
        ∀ n, (S.localApproximations (p n) s.F s.Y).Nonempty := by
  choose d hF hY hkill using exists_stage_localApproximations_eq_empty hX hedge hE hG hS
  obtain ⟨a, ha⟩ := Stage.exists_forall_le_terminalSet_eq d S fun s => ⟨hF s, hY s⟩
  let s := Stage.stages d a a.property
  -- At the successor of the bound, every terminal approximation has already been removed.
  have hsucc : a.val + 1 < ω₁ := (isSuccLimit_omega 1).succ_lt a.property
  have heq : S.terminalSet s.F s.Y = S.terminalSet (d s).F (d s).Y := by
    rw [← Stage.stages_add_one d hsucc]
    exact ha ⟨_, hsucc⟩ (lt_add_one a.val).le
  have hempty {n} (p : GlobalApproximation n) (hp : S.IsTerminal p (d s).F (d s).Y) :
      S.localApproximations p (d s).F (d s).Y = ∅ :=
    hkill s p ((mem_terminalSet_iff (p := ⟨n, p⟩)).1 (heq.symm.subset (mem_terminalSet_iff.2 hp)))
  refine ⟨d s, ?_⟩
  by_cases ht : S.IsTerminal (n := 0) default (d s).F (d s).Y
  · -- Refuting the empty approximation leaves no points, even if edge zero only covers E.
    have hrem : (d s).Y = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨z, rfl⟩ := hsurj x
      exact (hempty _ ht).subset ((mem_localApproximations_zero_iff
        (l := (fun _ => z, isEmptyElim))).2 hx)
    have hstage := (d s).isStage
    rw [hrem] at hstage
    exact Or.inl hstage.hasCountableBorelColoring
  · exact Or.inr (exists_approximations_of_not_isTerminal ht hempty)

end Data

end TauCeti.LocalGZero
