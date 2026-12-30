/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.LocalGZero.Derivative
import TauCeti.Data.List.OfFn
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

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

Miller's derivative refines a smooth relation and removes independent Borel sets until the
terminal approximations stabilize. At that stage
`TauCeti.LocalGZero.Data.exists_stage_hasCountableBorelColoring_or_exists_extends` gives a
coloring or a chain of global approximations. In the second case, choose compatible local
approximations and take their limit to obtain the continuous map.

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

variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {E : Setoid X} {G : SetRel X X}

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
  obtain ⟨s, hc | ⟨p, hext, hlocal⟩⟩ :=
    exists_stage_hasCountableBorelColoring_or_exists_extends hpoint hsurj hedge hE hG hS
  · exact .inl ⟨s.F, s.isStage.le, s.isStage.isSmooth, hc⟩
  · right
    choose l hl using hlocal
    simp only [mem_localApproximations_iff] at hl
    refine exists_continuous_forall_mem_range_edge hpoint hedge (l := l) (fun n => (hl n).1)
      fun n => ?_
    rw [(hl n).2.1, (hl (n + 1)).2.1]
    exact hext n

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
