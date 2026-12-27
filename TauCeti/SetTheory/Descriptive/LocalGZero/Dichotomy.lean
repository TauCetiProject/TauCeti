/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.LocalGZero.Approximation
import Mathlib.Data.Fintype.Vector
import TauCeti.Data.List.OfFn
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.SetTheory.Descriptive.InvariantSeparation

/-!
# The local G₀ dichotomy

Let `E` be an analytic equivalence relation and `G` an analytic relation on a Hausdorff space `X`,
and let `(I, J)` be an even/odd choice of words (`TauCeti.IsEvenOdd`). Miller's local G₀ dichotomy
says that one of the following holds:

* for some smooth equivalence relation `F ≥ E`, the pairs of `G` related by `F` have a countable
  Borel coloring;
* some continuous map of Cantor space into `X` sends the edges of `orientedGS I` into `G` and the
  edges of `orientedHJ J` into `E`.

The two alternatives exclude each other (`TauCeti.local_g0_dichotomy_exclusive`). Applied to the
complement of `E`, the dichotomy is the main step of the Glimm–Effros dichotomy.

## The proof

Miller derives the dichotomy from a transfinite recursion of countable length on pairs `(F, Y)` of
a smooth `F ≥ E` and a Borel set `Y` whose complement is covered by countably many Borel sets
independent for `F ∩ G`. Such pairs are closed under countable intersections, which makes the
recursion unnecessary. Call a global approximation *refutable* when it has no compatible local
approximation for some such pair. If all one-step extensions of `p` are refutable, then, since there
are countably many of them, one pair refutes them all, and `p` is terminal for it. Miller's Lemmas 6
and 8 then give a smaller pair refuting `p` itself: remove from `Y` a Borel independent superset of
the points of the approximations compatible with `p`, or refine `F` by an `E`-invariant Borel set
separating their points at the two words of the next edge.

So if the empty approximation is refutable, it is refuted by a pair `(F, ∅)`, which is the coloring
alternative. Otherwise there is an infinite sequence of one-step extensions, all with local
approximations, and these converge to a continuous map.

## Main results

* `TauCeti.LocalGZero.Data.exists_continuous_forall_mem_range_edge`: the limit of a coherent
  sequence of local approximations.
* `TauCeti.LocalGZero.Data.exists_isSmooth_hasCountableBorelColoring_or_exists_continuous`: the
  dichotomy for arbitrary parametrizing data.
* `TauCeti.local_g0_dichotomy`: the local G₀ dichotomy for an even/odd choice.

## References

* B. D. Miller, *Forceless, ineffective, powerless proofs of descriptive dichotomy theorems.
  Lecture III: the Harrington–Kechris–Louveau theorem* (2009), Theorem 5 and Lemmas 6–10,
  pp. 2–6.
-/

public section

open Filter MeasureTheory PiNat Set Topology

namespace TauCeti

namespace LocalGZero.Data

variable {X : Type*} {S : Data X} {n : ℕ}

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

/-! ### The limit of a coherent sequence of local approximations -/

section Fusion

/-- For each `n` let `l n` consist of streams at the words of length `n` and at the edge positions
of level `n`, such that the initial segments of `l (n + 1)` extend those of `l n`. Then the streams
at the words of the first letters of a point `x` converge, to a limit depending continuously on
`x`. -/
private theorem exists_continuous_tendsto_point
    {l : ∀ n, (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)}
    (hext : ∀ n, (GlobalApproximation.truncate (l (n + 1)).1 (l (n + 1)).2).Extends
      (GlobalApproximation.truncate (l n).1 (l n).2)) :
    ∃ π : (ℕ → Bool) → ℕ → ℕ, Continuous π ∧ ∀ x : ℕ → Bool,
      Tendsto (fun n => (l n).1 (List.Vector.ofFn fun i => x i)) atTop (𝓝 (π x)) := by
  have hext' {m n : ℕ} (hmn : m ≤ n) : (GlobalApproximation.truncate (l n).1 (l n).2).Extends
      (GlobalApproximation.truncate (l m).1 (l m).2) := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n _ ih => exact (hext n).trans ih
  -- the stream at the word of the first `n` letters of `x`
  let a (x : ℕ → Bool) (n : ℕ) : ℕ → ℕ := (l n).1 (List.Vector.ofFn fun i => x i)
  -- its `j`-th term no longer changes from level `j + 1` on
  have ha (x : ℕ → Bool) {j n : ℕ} (hjn : j < n) : a x n j = a x (j + 1) j := by
    have hpre := (hext' (Nat.succ_le_of_lt hjn)).point_prefix
      (s := List.Vector.ofFn fun i => x i) (s' := List.Vector.ofFn fun i => x i) (by
        simpa only [List.Vector.toList_ofFn] using List.ofFn_prefix_ofFn x hjn)
    simp only [GlobalApproximation.toList_point_truncate] at hpre
    have := hpre.getElem (i := j) (by rw [List.length_ofFn]; exact j.lt_succ_self)
    rw [List.getElem_ofFn, List.getElem_ofFn] at this
    exact this.symm
  -- so the `j`-th term of the limit depends only on the first `j + 1` letters of `x`
  refine ⟨fun x j => a x (j + 1) j, continuous_pi fun j =>
    (continuous_of_discreteTopology (f := fun u : Fin (j + 1) → Bool =>
      (l (j + 1)).1 (List.Vector.ofFn u) j)).comp (by fun_prop : Continuous
        fun (x : ℕ → Bool) (i : Fin (j + 1)) => x i), fun x => ?_⟩
  exact tendsto_pi_nhds.2 fun j => tendsto_const_nhds.congr' <|
    (eventually_gt_atTop j).mono fun n hn => (ha x hn).symm

/-- **The limit of a coherent sequence of local approximations** (Miller, pp. 5–6). Let `X` be a
Hausdorff space and let the parametrizations `S.point` and `S.edge k` be continuous. Let `l n` be a
local `n`-approximation for each `n`, such that the initial segments of `l (n + 1)` extend those of
`l n`. Then some continuous map of Cantor space sends the ends of every edge built along the words
of index `k` to a pair parametrized by `S.edge k`. -/
theorem exists_continuous_forall_mem_range_edge [TopologicalSpace X] [T2Space X]
    (hpoint : Continuous S.point) (hedge : ∀ k, Continuous (S.edge k))
    {l : ∀ n, (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)}
    (hl : ∀ n, S.IsLocalApproximation (l n).1 (l n).2)
    (hext : ∀ n, (GlobalApproximation.truncate (l (n + 1)).1 (l (n + 1)).2).Extends
      (GlobalApproximation.truncate (l n).1 (l n).2)) :
    ∃ φ : (ℕ → Bool) → X, Continuous φ ∧ ∀ k x,
      (φ (prependWord ((S.word k).1.toList ++ [false]) x),
        φ (prependWord ((S.word k).2.toList ++ [true]) x)) ∈ range (S.edge k) := by
  obtain ⟨π, hπ, hlim⟩ := exists_continuous_tendsto_point hext
  refine ⟨S.point ∘ π, hpoint.comp hπ, fun k x => ?_⟩
  -- the edge positions of index `k` along the tail `x`, and the streams there
  let e (m : ℕ) : EdgeIndex (k + m + 1) := ⟨k, List.ofFn fun i : Fin m => x i, by simp⟩
  have hlevel : Tendsto (fun m => k + m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => (by omega : m ≤ k + m + 1)) tendsto_id
  obtain ⟨ρ, hρ⟩ := exists_tendsto_of_mem_wordCylinder (γ := fun m => (l (k + m + 1)).2 (e m))
    (c := fun m => List.ofFn fun j : Fin (k + m + 1) => (l (k + m + 1)).2 (e m) j)
    (fun m => by
      have hpre := (hext (k + m + 1)).edge_prefix (e := e m) (e' := e (m + 1)) rfl
        (List.ofFn_prefix_ofFn x m.le_succ)
      simp only [GlobalApproximation.toList_edge_truncate] at hpre
      exact hpre)
    (by simpa using hlevel)
    fun m => mem_wordCylinder_ofFn_iff.2 rfl
  -- the words of these edges consist of the first letters of the two points
  have hword (w : List.Vector Bool k) (b : Bool) (m : ℕ) :
      (List.Vector.ofFn fun i : Fin (k + m + 1) => prependWord (w.toList ++ [b]) x i).toList =
        w.toList ++ b :: List.ofFn fun i : Fin m => x i := by
    rw [List.Vector.toList_ofFn, ofFn_prependWord _ x (m := m) (by simp; omega)]
    simp
  have hfst (m : ℕ) : S.edgeWordFst (e m) = List.Vector.ofFn fun i =>
      prependWord ((S.word k).1.toList ++ [false]) x i :=
    List.Vector.toList_injective <| by rw [hword]; simp [e]
  have hsnd (m : ℕ) : S.edgeWordSnd (e m) = List.Vector.ofFn fun i =>
      prependWord ((S.word k).2.toList ++ [true]) x i :=
    List.Vector.toList_injective <| by rw [hword]; simp [e]
  -- pass to the limit in the defining equation of a local approximation
  refine ⟨ρ, tendsto_nhds_unique (((hedge k).tendsto ρ).comp hρ) ?_⟩
  refine ((((hpoint.tendsto _).comp (hlim _)).comp hlevel).prodMk_nhds
    (((hpoint.tendsto _).comp (hlim _)).comp hlevel)).congr fun m => ?_
  have := (S.isLocalApproximation_iff.1 (hl _)) (e m)
  rw [hfst, hsnd] at this
  exact this.symm

end Fusion

/-! ### Refutable approximations -/

section Refutable

variable [MeasurableSpace X] {E F : Setoid X} {G : SetRel X X} {Y : Set X}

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

private theorem isStage_top_univ : IsStage E G ⊤ univ :=
  ⟨le_top, Setoid.isSmooth_top, .univ, ∅, countable_empty, by simp, by simp⟩

omit [MeasurableSpace X] in
private theorem sep_subset_sep {F' : Setoid X} (hF : F' ≤ F) :
    {q ∈ G | F' q.1 q.2} ⊆ {q ∈ G | F q.1 q.2} :=
  fun _ hq => ⟨hq.1, hF hq.2⟩

/-- Shrinking `F` to a smooth equivalence relation above `E` keeps a stage. -/
private theorem IsStage.mono_left {F' : Setoid X} (h : IsStage E G F Y) (hE : E ≤ F')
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
theorem IsStage.diff (h : IsStage E G F Y) {B : Set X} (hB : MeasurableSet B)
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

/-- A global approximation is *refutable* when some stage leaves it without a compatible local
approximation. -/
def IsRefutable (S : Data X) (E : Setoid X) (G : SetRel X X)
    (p : GlobalApproximation n) : Prop :=
  ∃ F Y, IsStage E G F Y ∧ S.localApproximations p F Y = ∅

variable {p : GlobalApproximation n}

/-- Refutability is witnessed by a stage with no compatible local approximation. -/
theorem isRefutable_iff :
    S.IsRefutable E G p ↔ ∃ F Y, IsStage E G F Y ∧ S.localApproximations p F Y = ∅ :=
  Iff.rfl

variable [TopologicalSpace X] [T2Space X] [BorelSpace X]

/-- Let `X` be a Hausdorff space, `S.point` continuous, every `S.edge k` continuous,
and `G` analytic. At an index whose two words agree and whose edges cover `G`, an approximation
that is terminal for some stage is refutable. -/
theorem IsStage.isRefutable_of_word_eq (h : IsStage E G F Y) (hpoint : Continuous S.point)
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
  refine ⟨F, Y \ B, h.diff hBm hB, eq_empty_of_forall_notMem fun l hl => ?_⟩
  exact ((mem_localApproximations_iff.1 hl).2.2.2 _).2 (hAB (mem_fstPoints_iff.2
    ⟨l, localApproximations_mono le_rfl sdiff_subset hl, rfl⟩))

/-- Let `X` be a Hausdorff space, `S.point` and every `S.edge k` continuous, and `E` analytic. At an
index whose edges cover the graph of `E`, an approximation that is terminal for some stage is
refutable. -/
theorem IsStage.isRefutable_of_subset_range (h : IsStage E G F Y)
    (hpoint : Continuous S.point) (hedge : ∀ k, Continuous (S.edge k))
    (hE : AnalyticSet {q : X × X | E q.1 q.2}) (hp : S.IsTerminal p F Y)
    (hEn : {q : X × X | E q.1 q.2} ⊆ range (S.edge n)) : S.IsRefutable E G p := by
  have hF := h.isSmooth.measurableSet_setOf
  obtain ⟨C, hCm, hCinv, hAC, hBC⟩ := E.exists_invariant_measurableSet_separating hE
    (analyticSet_fstPoints hpoint hedge hF h.measurableSet)
    (analyticSet_sndPoints hpoint hedge hF h.measurableSet) (hp.disjoint_image_quotientMk hEn h.le)
  obtain ⟨F', hEF', hF', hs, hrel⟩ := h.isSmooth.exists_refinement_of_invariant h.le
    (fun _ : Unit => hCm) (fun _ => hCinv)
  refine ⟨F', Y, h.mono_left hEF' hF' hs, eq_empty_of_forall_notMem fun l hl => ?_⟩
  -- The points of `l` at the two words of index `n` are separated by `C`.
  have hl' := localApproximations_mono hF' Subset.rfl hl
  have hxy := (mem_localApproximations_iff.1 hl).2.2.1 (S.word n).1 (S.word n).2
  have hiff := ((hrel _ _).1 hxy).2 ()
  exact disjoint_left.1 hBC (hiff.mp (hAC (mem_fstPoints_iff.2 ⟨l, hl', rfl⟩)))
    (mem_sndPoints_iff.2 ⟨l, hl', rfl⟩)

/-- Let `X` be a Hausdorff space, `S.point` continuous, every `S.edge k` continuous,
and `E` and `G` analytic. Suppose that at every index either the two words agree and the edges cover
`G`, or the edges cover the graph of `E`. Then an approximation all of whose one-step extensions are
refutable is refutable. -/
private theorem isRefutable_of_forall_extends (hpoint : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k))
    (hE : AnalyticSet {q : X × X | E q.1 q.2}) (hG : AnalyticSet G)
    (hS : ∀ n, ((S.word n).2 = (S.word n).1 ∧ G ⊆ range (S.edge n)) ∨
      {q : X × X | E q.1 q.2} ⊆ range (S.edge n))
    (h : ∀ q : GlobalApproximation (n + 1), q.Extends p → S.IsRefutable E G q) :
    S.IsRefutable E G p := by
  -- `p` is terminal for the intersection of the stages refuting its countably many extensions
  choose F Y hFY hempty using fun q : {q : GlobalApproximation (n + 1) // q.Extends p} =>
    h q.val q.property
  have hstage := isStage_iInf hFY
  have hterm : S.IsTerminal p (⨅ q, F q) (⋂ q, Y q) := isTerminal_iff.2 fun q hq =>
    subset_empty_iff.1 <| hempty ⟨q, hq⟩ ▸
      localApproximations_mono (iInf_le F ⟨q, hq⟩) (iInter_subset Y ⟨q, hq⟩)
  rcases hS n with ⟨hw, hGn⟩ | hEn
  · exact hstage.isRefutable_of_word_eq hpoint hedge hG hterm hw hGn
  · exact hstage.isRefutable_of_subset_range hpoint hedge hE hterm hEn

/-- **The local G₀ dichotomy for parametrizing data.** Let `E` be an analytic equivalence relation
and `G` an analytic relation on a Hausdorff space, and let `S` consist of continuous
parametrizations, that of the points being surjective. Suppose that at every index `k` either the
two words agree and the edges cover `G`, or the edges cover the graph of `E`. Then the pairs of `G`
related by some smooth `F ≥ E` have a countable Borel coloring, or some continuous map of Cantor
space sends the ends of every edge built along the words of index `k` to a pair parametrized by
`S.edge k`. -/
theorem exists_isSmooth_hasCountableBorelColoring_or_exists_continuous
    (hpoint : Continuous S.point) (hsurj : Function.Surjective S.point)
    (hedge : ∀ k, Continuous (S.edge k)) (hE : AnalyticSet {q : X × X | E q.1 q.2})
    (hG : AnalyticSet G)
    (hS : ∀ k, ((S.word k).2 = (S.word k).1 ∧ G ⊆ range (S.edge k)) ∨
      {q : X × X | E q.1 q.2} ⊆ range (S.edge k)) :
    (∃ F : Setoid X, E ≤ F ∧ F.IsSmooth ∧ SetRel.HasCountableBorelColoring {q ∈ G | F q.1 q.2}) ∨
      ∃ φ : (ℕ → Bool) → X, Continuous φ ∧ ∀ k x,
        (φ (prependWord ((S.word k).1.toList ++ [false]) x),
          φ (prependWord ((S.word k).2.toList ++ [true]) x)) ∈ range (S.edge k) := by
  by_cases h₀ : S.IsRefutable E G (default : GlobalApproximation 0)
  · -- a stage refuting the empty approximation has `Y = ∅`
    obtain ⟨F, Y, hFY, hempty⟩ := h₀
    obtain rfl : Y = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have hx' : x ∈ S.fstPoints (default : GlobalApproximation 0) F Y := by
        rw [fstPoints_zero]
        exact ⟨hx, hsurj x⟩
      obtain ⟨l, hl, -⟩ := mem_fstPoints_iff.1 hx'
      exact hempty.subset hl
    exact .inl ⟨F, hFY.le, hFY.isSmooth, hFY.hasCountableBorelColoring⟩
  · -- otherwise continue the empty approximation by one-step extensions that are not refutable
    right
    have hstep (n : ℕ) (p : {p : GlobalApproximation n // ¬ S.IsRefutable E G p}) :
        ∃ q : {q : GlobalApproximation (n + 1) // ¬ S.IsRefutable E G q},
          q.val.Extends p.val := by
      by_contra! h
      exact p.property (isRefutable_of_forall_extends hpoint hedge hE hG hS fun q hq =>
        by_contra fun hq' => h ⟨q, hq'⟩ hq)
    choose next hnext using hstep
    let p (n : ℕ) : {p : GlobalApproximation n // ¬ S.IsRefutable E G p} :=
      Nat.rec ⟨default, h₀⟩ next n
    have hne (n : ℕ) : ∃ l, l ∈ S.localApproximations (p n).val ⊤ univ :=
      ne_empty_iff_nonempty.1 fun h => (p n).property ⟨⊤, univ, isStage_top_univ, h⟩
    choose l hl using hne
    simp only [mem_localApproximations_iff] at hl
    refine exists_continuous_forall_mem_range_edge hpoint hedge (l := l) (fun n => (hl n).1)
      fun n => ?_
    rw [(hl n).2.1, (hl (n + 1)).2.1]
    exact hnext n (p n)

end Refutable

end LocalGZero.Data

/-! ### The local G₀ dichotomy -/

open LocalGZero in
/-- **The local G₀ dichotomy** (Miller, Lecture III, Theorem 5). Let `(I, J)` be an even/odd choice
of words, `E` an analytic equivalence relation and `G` an analytic relation on a Hausdorff space.
Then the pairs of `G` related by some smooth `F ≥ E` have a countable Borel coloring, or some
continuous map of Cantor space sends the edges of `orientedGS I` into `G` and the edges of
`orientedHJ J` into `E`. By `TauCeti.local_g0_dichotomy_exclusive` the two alternatives do not both
hold. Miller states it for graphs; neither symmetry nor irreflexivity of `G` is needed. -/
theorem local_g0_dichotomy {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {I : Set (List Bool)} {J : Set (List Bool × List Bool)} (hIJ : IsEvenOdd I J)
    (E : Setoid X) (hE : AnalyticSet {p : X × X | E p.1 p.2}) (G : SetRel X X)
    (hG : AnalyticSet G) :
    (∃ F : Setoid X, E ≤ F ∧ F.IsSmooth ∧ SetRel.HasCountableBorelColoring {p ∈ G | F p.1 p.2}) ∨
      ∃ φ : (ℕ → Bool) → X, Continuous φ ∧
        (∀ ⦃y z⦄, (y, z) ∈ orientedGS I → (φ y, φ z) ∈ G) ∧
        ∀ ⦃y z⦄, (y, z) ∈ orientedHJ J → E (φ y) (φ z) := by
  -- the empty relation is colored by a constant, with `F = ⊤`
  rcases G.eq_empty_or_nonempty with rfl | hG₀
  · exact .inl ⟨⊤, le_top, Setoid.isSmooth_top,
      SetRel.hasCountableBorelColoring_iff.2 ⟨fun _ => 0, measurable_const, by simp⟩⟩
  have ⟨⟨x₀, _⟩, _⟩ := hG₀
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨φX, hφX, hφXs⟩ := exists_nat_nat_continuous_surjective_of_analyticSet
    (R := fun x y => E x y) E.refl hE
  obtain ⟨φG, hφG, hφGr⟩ := hG.exists_nat_nat_continuous_range_eq hG₀
  obtain ⟨φE, hφE, hφEr⟩ := hE.exists_nat_nat_continuous_range_eq ⟨(x₀, x₀), E.refl x₀⟩
  let S := Data.ofEvenOdd hIJ φX φG φE
  refine (Data.exists_isSmooth_hasCountableBorelColoring_or_exists_continuous (S := S)
    (by simpa [S] using hφX) (by simpa [S] using hφXs) (fun k => ?_) hE hG fun k => ?_).imp_right
      fun ⟨φ, hφ, hφS⟩ => ⟨φ, hφ, ?_, ?_⟩
  · rcases Nat.even_or_odd k with hk | hk
    · rwa [Data.ofEvenOdd_edge_of_even _ _ _ _ hk]
    · rwa [Data.ofEvenOdd_edge_of_odd _ _ _ _ hk]
  · rcases Nat.even_or_odd k with hk | hk
    · exact .inl ⟨Data.ofEvenOdd_word_snd_eq_fst_of_even _ _ _ _ hk,
        by rw [Data.ofEvenOdd_edge_of_even _ _ _ _ hk, hφGr]⟩
    · exact .inr (by rw [Data.ofEvenOdd_edge_of_odd _ _ _ _ hk, hφEr])
  · intro y z hyz
    obtain ⟨s, hs, x, rfl, rfl⟩ := mem_orientedGS_iff.1 hyz
    have hk := hIJ.even_I s hs
    have := hφS s.length x
    rwa [Data.ofEvenOdd_word_snd_eq_fst_of_even _ _ _ _ hk,
      Data.ofEvenOdd_word_fst_of_mem_I _ _ _ _ hs, Data.ofEvenOdd_edge_of_even _ _ _ _ hk,
      hφGr] at this
  · intro y z hyz
    obtain ⟨s, hs, x, rfl, rfl⟩ := mem_orientedHJ_iff.1 hyz
    obtain ⟨hs₁, hs₂⟩ := Data.ofEvenOdd_word_of_mem_J hIJ φX φG φE hs
    have := hφS s.1.length x
    rwa [hs₁, hs₂, Data.ofEvenOdd_edge_of_odd _ _ _ _ (hIJ.odd_J s hs), hφEr] at this

end TauCeti
