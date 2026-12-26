/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.LocalGZero.Approximation
public import TauCeti.SetTheory.Descriptive.BorelReducibility
import Mathlib.Data.Fintype.Vector
import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.SetTheory.Descriptive.InvariantSeparation
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.MeasureTheory.Measure.BooleanPartition

/-!
# The derivative in the local G₀ dichotomy

A stage of Miller's construction consists of a smooth equivalence relation `F` containing `E`
and a Borel set `Y`. The complement of `Y` is covered by countably many Borel sets independent
for the part of `G` inside the classes of `F`.

At a terminal approximation of even level the first points form an independent analytic set.
Remove a Borel independent superset from `Y`. At an odd level the two analytic sets of points
can be separated by an invariant Borel set. Split the classes of `F` along that set. Doing this
for all terminal approximations at once eliminates their compatible local approximations
and makes their predecessors terminal when all one-step extensions were terminal.

Countable intersections preserve the cover condition. Iterating the derivative below `ω₁`
therefore gives a decreasing sequence of stages. Since there are only countably many global
approximations, the terminal set stabilizes. At that point the level-zero approximation
either gives a coloring or starts a chain of approximations for fusion.

## Main results

* `TauCeti.LocalGZero.Data.exists_derivative` constructs a refinement eliminating all
  terminal approximations.
* `TauCeti.LocalGZero.Data.exists_extends_not_isTerminal` gives Miller's Lemma 10 in
  contrapositive form.
* `TauCeti.LocalGZero.Data.exists_stage_coloring_or_approximations` gives the coloring
  alternative or the chain needed to build the continuous homomorphism.

## References

* B. D. Miller, *Forceless, ineffective, powerless proofs of descriptive dichotomy theorems.
  Lecture III: the Harrington–Kechris–Louveau theorem* (2009), Lemmas 6–10, pp. 4–5.
-/

public section

open Set MeasureTheory

namespace TauCeti.LocalGZero

variable {X : Type*} {n : ℕ} {S : Data X} {E F : Setoid X} {Y : Set X} {G : SetRel X X}

/-- A stage of the derivative for the equivalence relation `E` and graph `G`. -/
@[ext]
structure Stage [MeasurableSpace X] (E : Setoid X) (G : SetRel X X) where
  /-- The current smooth equivalence relation. -/
  F : Setoid X
  /-- The remaining points. -/
  Y : Set X
  /-- Every class of `E` stays in one class of `F`. -/
  le : E ≤ F
  /-- Smoothness of the current relation. -/
  smooth : F.IsSmooth
  /-- The remaining set is measurable. -/
  measurableSet : MeasurableSet Y
  /-- The points removed so far admit a countable cover by measurable independent sets. -/
  cover : ∃ B : Set (Set X), B.Countable ∧
    (∀ b ∈ B, MeasurableSet b ∧ SetRel.IsIndependent {q ∈ G | F q.1 q.2} b) ∧ Yᶜ ⊆ ⋃₀ B

namespace Data

private theorem isClosed_truncate_eq (p : GlobalApproximation n) :
    IsClosed {l : (List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ) |
      GlobalApproximation.truncate l.1 l.2 = p} := by
  have heq (f : Fin n → ℕ) (w : List.Vector ℕ n) : List.ofFn f = w.toList ↔ f = w.get := by
    rw [← List.ofFn_inj, ← List.Vector.toList_ofFn w.get, List.Vector.ofFn_get]
  simp only [GlobalApproximation.ext_iff, funext_iff, ← List.Vector.toList_injective.eq_iff,
    GlobalApproximation.toList_point_truncate, GlobalApproximation.toList_edge_truncate,
    heq, ofPred_and, ofPred_forall]
  exact IsClosed.inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)

section Derivative

variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Compatibility cuts out a Borel set of pairs of families of Baire streams. For the
relation `F`, measurability in the product σ-algebra suffices. -/
theorem measurableSet_localApproximations (hX : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k)) (p : GlobalApproximation n)
    (hF : MeasurableSet {q : X × X | F q.1 q.2}) (hY : MeasurableSet Y) :
    MeasurableSet (S.localApproximations p F Y) := by
  rw [← ofPred_mem_eq (s := S.localApproximations p F Y)]
  simp only [mem_localApproximations_iff, isLocalApproximation_iff, ofPred_and, ofPred_forall]
  refine MeasurableSet.inter ?_ ((isClosed_truncate_eq p).measurableSet.inter
    (MeasurableSet.inter ?_ ?_))
  · apply IsClosed.measurableSet
    refine isClosed_iInter fun e => isClosed_eq ?_ ?_
    · exact (hedge e.index).comp (by fun_prop)
    · fun_prop
  · refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => ?_
    exact hF.preimage (f := fun l : (_ → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ) =>
      (S.point (l.1 s), S.point (l.1 t))) (by have := hX.measurable; fun_prop)
  · refine MeasurableSet.iInter fun s => ?_
    exact hY.preimage (f := fun l : (_ → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ) =>
      S.point (l.1 s)) (by have := hX.measurable; fun_prop)

private theorem analyticSet_points (hX : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k)) (s : Stage E G) (p : GlobalApproximation n)
    (w : List.Vector Bool n) :
    AnalyticSet ((fun l => S.point (l.1 w)) '' S.localApproximations p s.F s.Y) := by
  -- Supply the factor instances separately to keep instance search small.
  have : PolishSpace ((List.Vector Bool n → ℕ → ℕ) × (EdgeIndex n → ℕ → ℕ)) := by
    constructor
  have : BorelSpace (List.Vector Bool n → ℕ → ℕ) := inferInstance
  have : BorelSpace (EdgeIndex n → ℕ → ℕ) := inferInstance
  exact (measurableSet_localApproximations hX hedge p s.smooth.measurableSet_setOf
    s.measurableSet).analyticSet.image_of_continuous (by fun_prop)

private theorem analyticSet_fstPoints (hX : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k)) (s : Stage E G) (p : GlobalApproximation n) :
    AnalyticSet (S.fstPoints p s.F s.Y) := by
  rw [← ofPred_mem_eq (s := S.fstPoints ..)]
  simp only [mem_fstPoints_iff]
  exact analyticSet_points hX hedge s p (S.word n).1

private theorem exists_even_removal (hX : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k)) (hG : AnalyticSet G)
    (heven : ∀ k, Even k → (S.word k).2 = (S.word k).1 ∧ G ⊆ range (S.edge k))
    (s : Stage E G) :
    ∃ B : Set (Set X), B.Countable ∧
      (∀ b ∈ B, MeasurableSet b ∧ SetRel.IsIndependent {q ∈ G | s.F q.1 q.2} b) ∧
      ∀ {n} (p : GlobalApproximation n), Even n → S.IsTerminal p s.F s.Y →
        S.fstPoints p s.F s.Y ⊆ ⋃₀ B := by
  -- The product σ-algebra is contained in the Borel σ-algebra of the product topology.
  have hFG : AnalyticSet {q ∈ G | s.F q.1 q.2} := by
    have hF : MeasurableSet[borel (X × X)] {q : X × X | s.F q.1 q.2} :=
      prod_le_borel_prod _ s.smooth.measurableSet_setOf
    borelize (X × X)
    exact hG.inter_measurableSet hF
  let P := {p : Σ n, GlobalApproximation n // Even p.1 ∧ S.IsTerminal p.2 s.F s.Y}
  choose B hBm hAB hBi using fun p : P =>
    SetRel.exists_measurableSet_isIndependent_superset hFG
      (analyticSet_fstPoints hX hedge s p.val.2)
      (p.property.2.isIndependent_fstPoints (heven _ p.property.1).1 (heven _ p.property.1).2)
  refine ⟨range B, countable_range B, forall_mem_range.2 fun p => ⟨hBm p, hBi p⟩, ?_⟩
  intro n p hn hp
  let i : P := ⟨⟨n, p⟩, hn, hp⟩
  exact (hAB i).trans (subset_sUnion_of_mem (mem_range_self i))

private theorem exists_odd_refinement (hX : Continuous S.point)
    (hedge : ∀ k, Continuous (S.edge k)) (hE : AnalyticSet {q : X × X | E q.1 q.2})
    (hodd : ∀ k, Odd k → {q : X × X | E q.1 q.2} ⊆ range (S.edge k))
    (s : Stage E G) :
    ∃ F' : Setoid X, E ≤ F' ∧ F' ≤ s.F ∧ F'.IsSmooth ∧
      ∀ {n} (p : GlobalApproximation n), Odd n → S.IsTerminal p s.F s.Y →
        ∀ x ∈ S.fstPoints p s.F s.Y, ∀ y ∈ S.sndPoints p s.F s.Y, ¬ F' x y := by
  classical
  let P := {p : Σ n, GlobalApproximation n // Odd p.1 ∧ S.IsTerminal p.2 s.F s.Y}
  have hsep (p : P) : ∃ C, MeasurableSet C ∧ Quotient.mk E ⁻¹' (Quotient.mk E '' C) = C ∧
      S.fstPoints p.val.2 s.F s.Y ⊆ C ∧ Disjoint C (S.sndPoints p.val.2 s.F s.Y) := by
    refine E.exists_invariant_measurableSet_separating hE ?_ ?_
      (p.property.2.disjoint_image_quotientMk (hodd _ p.property.1) s.le)
    · exact analyticSet_fstPoints hX hedge s p.val.2
    · rw [← ofPred_mem_eq (s := S.sndPoints ..)]
      simp only [mem_sndPoints_iff]
      exact analyticSet_points hX hedge s p.val.2 (S.word p.val.1).2
  choose C hCm hCi hAC hCB using hsep
  let ψ : X → P → Bool := fun x i => decide (x ∈ C i)
  refine ⟨s.F ⊓ Setoid.ker ψ, le_inf s.le ?_, inf_le_left,
    s.smooth.inf_ker (measurable_pi_decide_mem hCm), ?_⟩
  · intro x y hxy
    refine Setoid.ker_def.2 (funext fun i => decide_eq_decide.2 ?_)
    rw [← hCi i, mem_preimage, mem_preimage, Quotient.sound (s := E) hxy]
  · intro n p hn hp x hx y hy hxy
    let i : P := ⟨⟨n, p⟩, hn, hp⟩
    have he : x ∈ C i ↔ y ∈ C i := decide_eq_decide.1 (congrFun (Setoid.ker_def.1 hxy.2) i)
    exact disjoint_left.1 (hCB i) (he.1 (hAC i hx)) hy

/-- **Miller's derivative step** (Lemmas 7 and 9). There is a refinement at which no
previously terminal approximation has a compatible local approximation. The edge
parametrizations need only cover the prescribed relations. -/
theorem exists_derivative (hX : Continuous S.point) (hedge : ∀ k, Continuous (S.edge k))
    (hE : AnalyticSet {q : X × X | E q.1 q.2}) (hG : AnalyticSet G)
    (heven : ∀ k, Even k → (S.word k).2 = (S.word k).1 ∧ G ⊆ range (S.edge k))
    (hodd : ∀ k, Odd k → {q : X × X | E q.1 q.2} ⊆ range (S.edge k))
    (s : Stage E G) :
    ∃ t : Stage E G, t.F ≤ s.F ∧ t.Y ⊆ s.Y ∧
      ∀ {n} (p : GlobalApproximation n), S.IsTerminal p s.F s.Y →
        S.localApproximations p t.F t.Y = ∅ := by
  obtain ⟨B, hBc, hB, hrem⟩ := exists_even_removal hX hedge hG heven s
  obtain ⟨F', hEF', hF', hs, hsep⟩ := exists_odd_refinement hX hedge hE hodd s
  have hBm := MeasurableSet.sUnion hBc fun b hb => (hB b hb).1
  refine ⟨⟨F', s.Y \ ⋃₀ B, hEF', hs, s.measurableSet.diff hBm, ?_⟩, hF', sdiff_subset, ?_⟩
  · -- Keep every member of the old cover.
    obtain ⟨A, hAc, hA, hcov⟩ := s.cover
    refine ⟨A ∪ B, hAc.union hBc, fun b hb => ?_, ?_⟩
    · obtain ⟨hm, hi⟩ : MeasurableSet b ∧ SetRel.IsIndependent {q ∈ G | s.F q.1 q.2} b :=
        hb.elim (hA b) (hB b)
      refine ⟨hm, SetRel.IsIndependent.mono_left ?_ hi⟩
      exact fun _ h => ⟨h.1, hF' h.2⟩
    · rw [Set.compl_sdiff, sUnion_union, union_comm (⋃₀ B)]
      exact union_subset_union hcov Subset.rfl
  · intro n p hp
    refine eq_empty_iff_forall_notMem.2 fun l hl => ?_
    have hl' := localApproximations_mono hF' sdiff_subset hl
    have hx := mem_fstPoints_iff.2 ⟨l, hl', rfl⟩
    have hcompat := mem_localApproximations_iff.1 hl
    rcases Nat.even_or_odd n with hn | hn
    · exact (hcompat.2.2.2 _).2 (hrem p hn hp hx)
    · exact hsep p hn hp _ hx _ (mem_sndPoints_iff.2 ⟨l, hl', rfl⟩) (hcompat.2.2.1 _ _)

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

/-- At a countable limit take both intersections. The empty intersection gives the
initial stage `(⊤, univ)`. -/
private noncomputable def intersect {ι : Type*} [Countable ι] (s : ι → Stage E G) :
    Stage E G where
  F := ⨅ i, (s i).F
  Y := ⋂ i, (s i).Y
  le := le_iInf fun i => (s i).le
  smooth := Setoid.isSmooth_iInf fun i => (s i).smooth
  measurableSet := MeasurableSet.iInter fun i => (s i).measurableSet
  cover := by
    choose B hBc hB hcov using fun i => (s i).cover
    refine ⟨⋃ i, B i, countable_iUnion hBc, ?_, ?_⟩
    · intro b hb
      obtain ⟨i, hi⟩ := mem_iUnion.1 hb
      refine ⟨(hB i b hi).1, SetRel.IsIndependent.mono_left ?_ (hB i b hi).2⟩
      exact fun _ h => ⟨h.1, iInf_le (fun j => (s j).F) i h.2⟩
    · rw [compl_iInter, sUnion_iUnion]
      exact iUnion_mono hcov

variable (d : Stage E G → Stage E G)

/-- Transfinite iteration of a choice of derivative below the first uncountable ordinal. -/
private noncomputable def stages (a : Ordinal.{0}) : a < ω₁ → Stage E G :=
  limitRecOn (motive := fun a => a < ω₁ → Stage E G) a
    (fun _ => intersect (fun i : Empty => isEmptyElim i))
    (fun _ prev ha => d (prev (lt_trans (lt_add_one _) ha)))
    (fun a _ prev ha =>
      have : Countable (Iio a) := (countable_Iio_of_lt_omega_one ha).to_subtype
      intersect fun i : Iio a => prev i i.property (i.property.trans ha))

private theorem stages_add_one {a : Ordinal.{0}} (ha : a + 1 < ω₁) :
    stages d (a + 1) ha = d (stages d a (lt_trans (lt_add_one _) ha)) := by
  rw [stages, limitRecOn_add_one]
  rfl

private theorem stages_anti (hd : ∀ s, (d s).F ≤ s.F ∧ (d s).Y ⊆ s.Y)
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
    rw [stages, limitRecOn_limit _ _ _ _ hlim]
    exact ⟨iInf_le _ (⟨a, h⟩ : Iio b), iInter_subset _ (⟨a, h⟩ : Iio b)⟩

/-- Beyond a countable stage, the terminal set stays constant. -/
private theorem exists_stable (S : Data X) (hd : ∀ s, (d s).F ≤ s.F ∧ (d s).Y ⊆ s.Y) :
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

/-- If the unique level-zero approximation is terminal, the remaining set itself is
independent. Adding it to the cover gives a countable Borel coloring inside the classes
of the current relation. -/
theorem IsTerminal.hasCountableBorelColoring [MeasurableSpace X] {s : Stage E G}
    {p : GlobalApproximation 0} (h : S.IsTerminal p s.F s.Y)
    (hsurj : Function.Surjective S.point) (hG : G ⊆ range (S.edge 0)) :
    SetRel.HasCountableBorelColoring {q ∈ G | s.F q.1 q.2} := by
  have hi := h.isIndependent_fstPoints (Subsingleton.elim _ _) hG
  rw [fstPoints_zero, hsurj.range_eq, inter_univ] at hi
  obtain ⟨B, hBc, hB, hcov⟩ := s.cover
  rw [SetRel.hasCountableBorelColoring_iff_exists_cover,
    exists_seq_cover_iff_countable (p := fun b => MeasurableSet b ∧
      SetRel.IsIndependent {q ∈ G | s.F q.1 q.2} b)]
  · refine ⟨insert s.Y B, hBc.insert _, ?_, ?_⟩
    · rintro b (rfl | hb)
      · exact ⟨s.measurableSet, hi⟩
      · exact hB b hb
    · rw [sUnion_insert]
      exact eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => hcov hx
  · exact ⟨s.Y, s.measurableSet, hi⟩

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
At a single stage either the part of `G` inside the smooth classes has a countable Borel
coloring, or there is a chain of successive global approximations, each admitting a
compatible local approximation at that stage. -/
theorem exists_stage_coloring_or_approximations [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (hX : Continuous S.point)
    (hsurj : Function.Surjective S.point) (hedge : ∀ k, Continuous (S.edge k))
    (hE : AnalyticSet {q : X × X | E q.1 q.2}) (hG : AnalyticSet G)
    (heven : ∀ k, Even k → (S.word k).2 = (S.word k).1 ∧ G ⊆ range (S.edge k))
    (hodd : ∀ k, Odd k → {q : X × X | E q.1 q.2} ⊆ range (S.edge k)) :
    ∃ s : Stage E G, SetRel.HasCountableBorelColoring {q ∈ G | s.F q.1 q.2} ∨
      ∃ p : ∀ n, GlobalApproximation n, (∀ n, (p (n + 1)).Extends (p n)) ∧
        ∀ n, (S.localApproximations (p n) s.F s.Y).Nonempty := by
  choose d hF hY hkill using exists_derivative hX hedge hE hG heven hodd
  obtain ⟨a, ha⟩ := Stage.exists_stable d S fun s => ⟨hF s, hY s⟩
  let s := Stage.stages d a a.property
  -- At the successor of the bound, every terminal approximation has already been removed.
  have hsucc : a.val + 1 < ω₁ := (isSuccLimit_omega 1).succ_lt a.property
  have heq : S.terminalSet s.F s.Y = S.terminalSet (d s).F (d s).Y := by
    rw [← Stage.stages_add_one d hsucc]
    exact ha ⟨_, hsucc⟩ (lt_add_one a.val).le
  refine ⟨d s, ?_⟩
  by_cases ht : S.IsTerminal (n := 0) default (d s).F (d s).Y
  · exact Or.inl (ht.hasCountableBorelColoring hsurj (heven 0 (by simp)).2)
  · refine Or.inr (exists_approximations_of_not_isTerminal ht fun {n} p hp => hkill s p ?_)
    exact (mem_terminalSet_iff (p := ⟨n, p⟩)).1 (heq.symm.subset (mem_terminalSet_iff.2 hp))

end Data

end TauCeti.LocalGZero
