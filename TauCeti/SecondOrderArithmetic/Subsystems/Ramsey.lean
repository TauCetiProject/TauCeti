/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Basic
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Coding.Sequence.Construction
import TauCeti.SecondOrderArithmetic.Subsystems.Bounding
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Internal Ramsey's theorem for singletons and Hirst's theorem

This file defines coded `k`-colorings of strictly increasing `n`-tuples, coded infinite
homogeneous sets, Ramsey's theorem `RTⁿ_k`, and quantified singleton Ramsey's theorem `RT¹`
inside extensional `L₂`-models [S, III.7.3; DM, §§6.5, 8.1].

It establishes two results over `RCA₀`:

* Every model of `RCA₀` satisfies `RT¹_k` for every standard `k : ℕ` (`modelsRT_one_numOfNat`),
  proved via finite-union boundedness of the `k` color fibers (coded using `Δ⁰₁` comprehension).
* **Hirst's theorem** (`modelsRT1_iff_models_sigma0kBound_two`): over `RCA₀`, quantified singleton
  Ramsey's theorem `RT¹` (`∀ k > 0, RT¹_k`) is equivalent to the `Σ⁰₂` bounding scheme `BΣ⁰₂`
  (`sigma0kBound 2`) [DM, Thm. 6.5.1].

For `BΣ⁰₂ → RT¹`, assuming no color has an infinite fiber yields a `Π⁰₁` failure bound for each
color; `BΠ⁰₁` (equivalent to `BΣ⁰₂` by `models_sigma0kBound_succ_iff_models_pi0kBound`) produces a
common bound above which no element can receive any color. For `RT¹ → BΣ⁰₂`, a `Π⁰₁` formula
`φ(i, y)` is contracted to `∀ z, θ(i, y, z)` and materialized as a coded set `A` of nested pairs
`((i, y), z)`. At each stage `x`, score each `i < k` by the least `y < x` with
`∀ z < x, ((i, y), z) ∈ A` (defaulting to `x` if no `y < x` passes), and color `x` by the least
`i < k` maximizing this score; `Σ⁰₁` bounding then forces every `j < k` to have a true witness
below `y₀ + 1`, where `y₀` is a true witness for the color of an infinite homogeneous set.

## Main definitions

* `TauCeti.SecondOrder.CodedSet.IsColoring`: coded `k`-colorings of strictly increasing `n`-tuples.
* `TauCeti.SecondOrder.CodedSet.IsHomogeneous`: coded infinite homogeneous sets for a coloring.
* `TauCeti.SecondOrder.Model.ModelsRT`: Ramsey's theorem `RTⁿ_k` in an extensional `L₂`-model.
* `TauCeti.SecondOrder.Model.ModelsRT1`: quantified singleton Ramsey's theorem `RT¹` in a model.

## Main results

* `TauCeti.SecondOrderArithmetic.modelsRT_one_numOfNat`: `RCA₀` proves `RT¹_k` for every standard
  `k : ℕ`.
* `TauCeti.SecondOrderArithmetic.modelsRT1_of_models_sigma0kBound_two`: over `RCA₀`, `BΣ⁰₂` implies
  `RT¹` [DM, Thm. 6.5.1].
* `TauCeti.SecondOrderArithmetic.models_sigma0kBound_two_of_modelsRT1`: over `basicAxioms`, `Σ⁰₁`
  induction, and `Σ⁰₀` comprehension, `RT¹` implies `BΣ⁰₂` [DM, Thm. 6.5.1].
* `TauCeti.SecondOrderArithmetic.modelsRT1_iff_models_sigma0kBound_two`: Hirst's equivalence
  `RT¹ ↔ BΣ⁰₂` over `RCA₀` [DM, Thm. 6.5.1].

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §III.7.3.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §6.5, Thm. 6.5.1, §8.1.
-/

public section

universe w

namespace TauCeti.SecondOrder.CodedSet

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- `c : CodedSet M` canonically codes a `k`-coloring of strictly increasing `n`-tuples via pairs
`(s, col)` with `col < k` [S, III.7.3; DM, §8.1]. -/
def IsColoring (c : CodedSet M) (n k : N) : Prop :=
  L2.lt L2.zero n ∧ L2.lt L2.zero k ∧
    (∀ s : N, L2.IsIncSeq s n → ∃! col : N, L2.lt col k ∧ L2.pair s col ∈ c) ∧
    ∀ p ∈ c, ∃ s col : N, L2.IsIncSeq s n ∧ L2.lt col k ∧ p = L2.pair s col

theorem isColoring_def (c : CodedSet M) (n k : N) :
    c.IsColoring n k ↔
      L2.lt L2.zero n ∧ L2.lt L2.zero k ∧
        (∀ s : N, L2.IsIncSeq s n → ∃! col : N, L2.lt col k ∧ L2.pair s col ∈ c) ∧
        ∀ p ∈ c, ∃ s col : N, L2.IsIncSeq s n ∧ L2.lt col k ∧ p = L2.pair s col :=
  (Iff.rfl)

theorem IsColoring.zero_lt_left {c : CodedSet M} {n k : N} (h : c.IsColoring n k) :
    L2.lt L2.zero n :=
  h.1

theorem IsColoring.zero_lt_right {c : CodedSet M} {n k : N} (h : c.IsColoring n k) :
    L2.lt L2.zero k :=
  h.2.1

theorem IsColoring.existsUnique_color {c : CodedSet M} {n k s : N} (h : c.IsColoring n k)
    (hs : L2.IsIncSeq s n) : ∃! col : N, L2.lt col k ∧ L2.pair s col ∈ c :=
  h.2.2.1 s hs

/-- Pair membership `(s, col) ∈ c` in a coded coloring recovers both `L2.IsIncSeq s n` and
`L2.lt col k`. -/
theorem IsColoring.isIncSeq_and_lt_of_pair_mem {c : CodedSet M} {n k s col : N}
    (h : c.IsColoring n k) (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hm : L2.pair s col ∈ c) : L2.IsIncSeq s n ∧ L2.lt col k := by
  obtain ⟨s', col', hs', hcol', hp⟩ := h.2.2.2 _ hm
  obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hp
  exact ⟨hs', hcol'⟩

/-- A coded coloring assigns a unique color to each tuple in its graph. -/
theorem IsColoring.eq_of_pair_mem {c : CodedSet M} {n k s col₁ col₂ : N}
    (h : c.IsColoring n k) (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (h₁ : L2.pair s col₁ ∈ c) (h₂ : L2.pair s col₂ ∈ c) : col₁ = col₂ := by
  obtain ⟨hs, hcol₁⟩ := h.isIncSeq_and_lt_of_pair_mem hB hI h₁
  obtain ⟨-, hcol₂⟩ := h.isIncSeq_and_lt_of_pair_mem hB hI h₂
  exact (h.existsUnique_color hs).unique ⟨hcol₁, h₁⟩ ⟨hcol₂, h₂⟩

/-- `H : CodedSet M` is an infinite homogeneous set for the coded `k`-coloring `c` of strictly
increasing `n`-tuples [S, III.7.3; DM, §8.1]. -/
def IsHomogeneous (H c : CodedSet M) (n k : N) : Prop :=
  H.Infinite ∧
    ∃ col : N, L2.lt col k ∧ ∀ s : N, L2.IsIncSeq s n →
      (∀ i y : N, L2.lt i n → L2.SeqAt s i y → y ∈ H) →
      L2.pair s col ∈ c

theorem isHomogeneous_def (H c : CodedSet M) (n k : N) :
    H.IsHomogeneous c n k ↔
      H.Infinite ∧
        ∃ col : N, L2.lt col k ∧ ∀ s : N, L2.IsIncSeq s n →
          (∀ i y : N, L2.lt i n → L2.SeqAt s i y → y ∈ H) →
          L2.pair s col ∈ c :=
  (Iff.rfl)

theorem IsHomogeneous.infinite {H c : CodedSet M} {n k : N} (h : H.IsHomogeneous c n k) :
    H.Infinite :=
  h.1

/-- Any infinite coded subset of a homogeneous set is homogeneous. -/
theorem IsHomogeneous.mono {H H' c : CodedSet M} {n k : N} (h : H.IsHomogeneous c n k)
    (hsub : (H' : Set N) ⊆ H) (hinf : H'.Infinite) : H'.IsHomogeneous c n k := by
  obtain ⟨-, col, hcol, hhom⟩ := h
  exact ⟨hinf, col, hcol, fun s hs hmem => hhom s hs fun i y hi hy => hsub (hmem i y hi hy)⟩

/-- A coded set is homogeneous for a singleton `k`-coloring iff it is infinite and every element
belongs to the singleton-tuple fiber of a single color `col < k`. -/
theorem isHomogeneous_one_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (H c : CodedSet M) (k : N) :
    H.IsHomogeneous c L2.one k ↔
      H.Infinite ∧ ∃ col : N, L2.lt col k ∧
        ∀ x ∈ H, ∃ s : N, L2.IsSeqCode s L2.one ∧ L2.SeqAt s L2.zero x ∧
          L2.pair s col ∈ c := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  refine and_congr_right fun _ => exists_congr fun col => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hhom x hx
    obtain ⟨s, ⟨hs, hsx⟩, -⟩ := L2.existsUnique_singletonSeq hB hI x
    refine ⟨s, hs, hsx, hhom s ((L2.isIncSeq_one_iff hB hI0).mpr hs) fun i y hi hy => ?_⟩
    rw [(L2.lt_one_iff_eq_zero hB hI0).mp hi] at hy
    exact hs.eq_of_seqAt hB hI0 hy hsx ▸ hx
  · intro hmem s hs hsub
    have hcode : L2.IsSeqCode s L2.one := (L2.isIncSeq_one_iff hB hI0).mp hs
    obtain ⟨x, hx, -⟩ := hcode.existsUnique_seqAt hB hI0 (L2.zero_lt_one hB hI0)
    obtain ⟨s', hs', hx', hm⟩ := hmem x (hsub L2.zero x (L2.zero_lt_one hB hI0) hx)
    have heq : s = s' := hcode.ext hB hI0 hs' fun i j hi => by
      rw [(L2.lt_one_iff_eq_zero hB hI0).mp hi]
      exact ⟨fun hj => hcode.eq_of_seqAt hB hI0 hj hx ▸ hx',
        fun hj => hs'.eq_of_seqAt hB hI0 hj hx' ▸ hx⟩
    exact heq ▸ hm

end TauCeti.SecondOrder.CodedSet

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N]

/-- Ramsey's theorem `RTⁿ_k` inside an extensional `L₂`-model `M` [S, III.7.3]. -/
def ModelsRT (M : Model N) (n k : N) : Prop :=
  ∀ c : CodedSet M, c.IsColoring n k → ∃ H : CodedSet M, H.IsHomogeneous c n k

theorem modelsRT_def (M : Model N) (n k : N) :
    M.ModelsRT n k ↔
      ∀ c : CodedSet M, c.IsColoring n k → ∃ H : CodedSet M, H.IsHomogeneous c n k :=
  (Iff.rfl)

/-- Quantified singleton Ramsey's theorem `RT¹` (`∀ k > 0, RT¹_k`) inside `M` [DM, §6.5]. -/
def ModelsRT1 (M : Model N) : Prop :=
  ∀ k : N, L2.lt L2.zero k → M.ModelsRT L2.one k

theorem modelsRT1_def (M : Model N) :
    M.ModelsRT1 ↔ ∀ k : N, L2.lt L2.zero k → M.ModelsRT L2.one k :=
  (Iff.rfl)

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-! ### Singleton color fibers -/

/-- In any model of `basicAxioms`, `Σ⁰₁` induction, and `Δ⁰₁` comprehension, the singleton-tuple
fiber `{x | (⟨x⟩, col) ∈ c}` of a coded relation `c` at color `col` exists as a coded set. -/
theorem exists_colorFiber_one (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hD : M ⊨ delta01CA) (c : CodedSet M) (col : N) :
    ∃ F : CodedSet M, ∀ x : N, x ∈ F ↔
      ∃ s : N, L2.IsSeqCode s L2.one ∧ L2.SeqAt s L2.zero x ∧ L2.pair s col ∈ c := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let body : BareFormula L2 3 1 :=
    L2.isSeqCodeFormula (&2) 1 ⊓ L2.seqAtFormula (&2) 0 (&1) ⊓ .bdMem (L2.pairTerm (&2) (&0)) 0
  let φ : BareFormula L2 2 1 := ∃ⁿ body
  let ψ : BareFormula L2 2 1 :=
    ∀ⁿ (L2.isSeqCodeFormula (&2) 1 ⟹ L2.seqAtFormula (&2) 0 (&1) ⟹
      .bdMem (L2.pairTerm (&2) (&0)) 0)
  have hφ : φ.IsSigma0 1 := .exN (.lift (.sigma00 (by simp [body])))
  have hψ : ψ.IsPi0 1 := .allN (.lift (.sigma00 (by simp)))
  have hiff : ∀ x : N, φ.Realize M (Fin.snoc ![col] x) ![c] ↔
      ψ.Realize M (Fin.snoc ![col] x) ![c] := fun x => by
    simp only [φ, ψ, body, BareFormula.Realize, BoundedFormula.realize_exN,
      BoundedFormula.realize_allN, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdMem, L2.realize_isSeqCodeFormula hB hI0,
      L2.realize_seqAtFormula hB hI0, L2.realize_pairTerm, L2.realize_zero, L2.realize_one,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr]
    obtain ⟨s₀, ⟨hs₀, h0⟩, huniq⟩ := L2.existsUnique_singletonSeq hB hI x
    exact ⟨fun ⟨s, ⟨hs, h⟩, hm⟩ s' hs' h' => by
        rw [huniq s' ⟨hs', h'⟩, ← huniq s ⟨hs, h⟩]; exact hm,
      fun hall => ⟨s₀, ⟨hs₀, h0⟩, hall s₀ hs₀ h0⟩⟩
  obtain ⟨F, hF⟩ := (M.satisfies_deltaCAInstance φ ψ).mp
    (models_delta0kCA_iff.mp hD 1 1 φ ψ hφ hψ) ![col] ![c] hiff
  refine ⟨F, fun x => (hF x).trans ?_⟩
  simp [φ, body, L2.realize_isSeqCodeFormula hB hI0, L2.realize_seqAtFormula hB hI0, and_assoc]

/-! ### Standard finite-color singleton Ramsey (`RCA₀ ⊢ RT¹_k`) -/

/-- Every model of `RCA₀` satisfies `RT¹_k` for every standard `k : ℕ` (vacuously for `k = 0`)
[DM, §6.5]. -/
theorem modelsRT_one_numOfNat (hM : M ⊨ RCA0) (k : ℕ) : M.ModelsRT L2.one (L2.numOfNat k) := by
  obtain ⟨hB, hI, hD⟩ := models_RCA0_iff.mp hM
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  let := L2.linearOrder hB hI0
  have : Nonempty N := M.nonempty_carrier
  have hfin : ∀ m : ℕ, {i : N | L2.lt i (L2.numOfNat m)}.Finite := by
    intro m
    induction m with
    | zero =>
      have : {i : N | L2.lt i (L2.numOfNat 0)} = ∅ := by
        ext i; simp [L2.numOfNat_zero, L2.not_lt_zero hB]
      rw [this]; exact Set.finite_empty
    | succ m ih =>
      cases m with
      | zero =>
        have : {i : N | L2.lt i (L2.numOfNat 1)} = {L2.zero} := by
          ext i; simp [L2.numOfNat_one, L2.lt_one_iff_eq_zero hB hI0]
        rw [this]; exact Set.finite_singleton _
      | succ m =>
        have hset : {i : N | L2.lt i (L2.numOfNat (m + 2))} =
            insert (L2.numOfNat (m + 1)) {i : N | L2.lt i (L2.numOfNat (m + 1))} := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, L2.numOfNat_add_two,
            L2.lt_add_one_iff hB, L2.le_def]
          exact or_comm
        rw [hset]
        exact ih.insert _
  intro c hc
  let fiber (col : N) : Set N :=
    {x : N | ∃ s : N, L2.IsSeqCode s L2.one ∧ L2.SeqAt s L2.zero x ∧ L2.pair s col ∈ c}
  have hcover : (⋃ col ∈ {i : N | L2.lt i (L2.numOfNat k)}, fiber col) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, fiber]
    obtain ⟨s, ⟨hs, hsx⟩, -⟩ := L2.existsUnique_singletonSeq hB hI x
    obtain ⟨col, ⟨hcol, hm⟩, -⟩ := hc.existsUnique_color ((L2.isIncSeq_one_iff hB hI0).mpr hs)
    exact ⟨col, hcol, s, hs, hsx, hm⟩
  have hunb_union : ¬ BddAbove (⋃ col ∈ {i : N | L2.lt i (L2.numOfNat k)}, fiber col) := by
    rw [hcover, not_bddAbove_iff]
    exact fun a => ⟨L2.add a L2.one, Set.mem_univ _, L2.lt_add_one hB a⟩
  rw [(hfin k).bddAbove_biUnion] at hunb_union
  push Not at hunb_union
  obtain ⟨col, hcol, hunb⟩ := hunb_union
  obtain ⟨F, hF⟩ := exists_colorFiber_one hB hI hD c col
  have hFinf : F.Infinite := F.infinite_def.mpr fun a => by
    obtain ⟨x, hx, hax⟩ := not_bddAbove_iff.mp hunb a
    exact ⟨x, (hF x).mpr hx, hax⟩
  exact ⟨F, (F.isHomogeneous_one_iff hB hI c _).mpr ⟨hFinf, col, hcol, fun x hx => (hF x).mp hx⟩⟩

/-! ### Hirst's theorem: `BΣ⁰₂ → RT¹` -/

/-- In every model of `RCA₀`, `Σ⁰₂` bounding implies quantified singleton Ramsey's theorem `RT¹`
[DM, Thm. 6.5.1]. -/
theorem modelsRT1_of_models_sigma0kBound_two (hM : M ⊨ RCA0) (hB2 : M ⊨ sigma0kBound 2) :
    M.ModelsRT1 := by
  obtain ⟨hB, hI, hD⟩ := models_RCA0_iff.mp hM
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hPi1 : M ⊨ pi0kBound 1 := models_pi0kBound_of_models_sigma0kBound_succ hB2
  intro k _ c hc
  by_contra hno
  let ψ : BareFormula L2 2 1 :=
    ∀ⁿ ∀ⁿ (L2.ltFormula (&1) (&2) ⟹
      L2.isSeqCodeFormula (&3) 1 ⟹ L2.seqAtFormula (&3) 0 (&2) ⟹
        ∼(.bdMem (L2.pairTerm (&3) (&0)) 0))
  have hψ : ψ.IsPi0 1 := .allN (.allN (.lift (.sigma00 (by simp))))
  have hreal (col b : N) : ψ.Realize M (Fin.snoc (Fin.snoc Fin.elim0 col) b) ![c] ↔
      ∀ x s : N, L2.lt b x → L2.IsSeqCode s L2.one → L2.SeqAt s L2.zero x →
        L2.pair s col ∉ c := by
    simp [ψ, L2.realize_isSeqCodeFormula hB hI0, L2.realize_seqAtFormula hB hI0, Fin.snoc]
  obtain ⟨w, hw⟩ := bounding_of_models_pi0kBound hPi1 hψ (xs := Fin.elim0) (Xs := ![c]) k
    fun col hcol => by
      obtain ⟨F, hF⟩ := exists_colorFiber_one hB hI hD c col
      have hfin : ¬ F.Infinite := fun hinf =>
        hno ⟨F, (F.isHomogeneous_one_iff hB hI c k).mpr
          ⟨hinf, col, hcol, fun x hx => (hF x).mp hx⟩⟩
      rw [CodedSet.infinite_def] at hfin
      push Not at hfin
      obtain ⟨b, hb⟩ := hfin
      refine ⟨b, (hreal col b).mpr fun x s hbx hs hx hm => ?_⟩
      exact hb x ((hF x).mpr ⟨s, hs, hx, hm⟩) hbx
  obtain ⟨s, ⟨hs, hx⟩, -⟩ := L2.existsUnique_singletonSeq hB hI w
  obtain ⟨col, ⟨hcol, hm⟩, -⟩ := hc.existsUnique_color ((L2.isIncSeq_one_iff hB hI0).mpr hs)
  obtain ⟨b, hbw, hb⟩ := hw col hcol
  exact (hreal col b).mp hb w s hbw hs hx hm

/-! ### Hirst's theorem: `RT¹ → BΣ⁰₂` -/

/-- `y` passes the stage-`x` check for index `i` in `A`: `((i, y), z) ∈ A` for all `z < x`. -/
private def GoodAt (A : CodedSet M) (x i y : N) : Prop :=
  ∀ z : N, L2.lt z x → L2.pair (L2.pair i y) z ∈ A

/-- Candidate scores at stage `x` for index `i`: a passing `y < x`, or the fallback `x`. -/
private def StageCand (A : CodedSet M) (x i y : N) : Prop :=
  (L2.lt y x ∧ GoodAt A x i y) ∨ y = x

/-- `y` is the least candidate score at stage `x` for index `i` in `A`. -/
private def StageWitness (A : CodedSet M) (x i y : N) : Prop :=
  StageCand A x i y ∧ ∀ y' : N, L2.lt y' y → ¬ StageCand A x i y'

private theorem StageWitness.le {A : CodedSet M} {x i y : N} (h : StageWitness A x i y) :
    L2.le y x :=
  h.1.elim (fun h => L2.le_of_lt h.1) (fun h => h ▸ L2.le_refl x)

private theorem StageWitness.unique (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {A : CodedSet M} {x i y₁ y₂ : N} (h₁ : StageWitness A x i y₁) (h₂ : StageWitness A x i y₂) :
    y₁ = y₂ := by
  let := L2.linearOrder hB hI0
  have hL (y : N) (hy : StageWitness A x i y) : IsLeast {z : N | StageCand A x i z} y :=
    minimal_iff_isLeast.mp (minimal_iff_forall_lt.mpr ⟨hy.1, fun _ h => hy.2 _ h⟩)
  exact (hL y₁ h₁).unique (hL y₂ h₂)

/-- `i < k` is the least color maximizing the stage-`x` witness value in `A`. -/
private def HirstColor (A : CodedSet M) (k x i : N) : Prop :=
  L2.lt i k ∧ ∃ y : N, StageWitness A x i y ∧
    (∀ j : N, L2.lt j k → ∀ y' : N, StageWitness A x j y' → L2.le y' y) ∧
    (∀ j : N, L2.lt j i → ∀ y' : N, StageWitness A x j y' → L2.lt y' y)

private theorem HirstColor.unique (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {A : CodedSet M} {k x i₁ i₂ : N} (h₁ : HirstColor A k x i₁) (h₂ : HirstColor A k x i₂) :
    i₁ = i₂ := by
  obtain ⟨hi₁, y₁, hw₁, hmax₁, hmin₁⟩ := h₁
  obtain ⟨hi₂, y₂, hw₂, hmax₂, hmin₂⟩ := h₂
  obtain rfl : y₁ = y₂ := L2.le_antisymm hB hI0 (hmax₂ i₁ hi₁ y₁ hw₁) (hmax₁ i₂ hi₂ y₂ hw₂)
  rcases L2.lt_trichotomy hB hI0 i₁ i₂ with hlt | heq | hgt
  · exact absurd (hmin₂ i₁ hlt y₁ hw₁) (L2.lt_irrefl hB hI0 y₁)
  · exact heq
  · exact absurd (hmin₁ i₂ hgt y₁ hw₂) (L2.lt_irrefl hB hI0 y₁)

private def goodAtFormula {n : ℕ} (tx ti ty : L2.Term (Empty ⊕ Fin n)) : BareFormula L2 n 1 :=
  L2.allLtN tx
    (.bdMem (L2.pairTerm (L2.pairTerm (ti.liftAt 1 n) (ty.liftAt 1 n)) (&(Fin.last n))) 0)

@[simp]
private theorem isSigma00_goodAtFormula {n : ℕ} (tx ti ty : L2.Term (Empty ⊕ Fin n)) :
    (goodAtFormula tx ti ty).IsSigma00 := by
  simp [goodAtFormula]

@[simp]
private theorem realize_goodAtFormula {n : ℕ} {xs : Fin n → N} {A : CodedSet M}
    (tx ti ty : L2.Term (Empty ⊕ Fin n)) :
    (goodAtFormula tx ti ty).Realize M xs ![A] ↔
      GoodAt A (tx.realize (Sum.elim Empty.elim xs)) (ti.realize (Sum.elim Empty.elim xs))
        (ty.realize (Sum.elim Empty.elim xs)) := by
  simp [goodAtFormula, GoodAt]

private def stageCandFormula {n : ℕ} (tx ti : L2.Term (Empty ⊕ Fin n)) :
    BareFormula L2 (n + 1) 1 :=
  (L2.ltFormula (&(Fin.last n)) (tx.liftAt 1 n) ⊓
    goodAtFormula (tx.liftAt 1 n) (ti.liftAt 1 n) (&(Fin.last n))) ⊔
  (&(Fin.last n) =' tx.liftAt 1 n)

@[simp]
private theorem isSigma00_stageCandFormula {n : ℕ} (tx ti : L2.Term (Empty ⊕ Fin n)) :
    (stageCandFormula tx ti).IsSigma00 := by
  simp [stageCandFormula]

@[simp]
private theorem realize_stageCandFormula {n : ℕ} {xs : Fin n → N} {y : N} {A : CodedSet M}
    (tx ti : L2.Term (Empty ⊕ Fin n)) :
    (stageCandFormula tx ti).Realize M (Fin.snoc xs y) ![A] ↔
      StageCand A (tx.realize (Sum.elim Empty.elim xs))
        (ti.realize (Sum.elim Empty.elim xs)) y := by
  simp [stageCandFormula, StageCand]

private def stageWitnessFormula {n : ℕ} (tx ti : L2.Term (Empty ⊕ Fin n)) :
    BareFormula L2 (n + 1) 1 :=
  (stageCandFormula tx ti).leastWitness

@[simp]
private theorem isSigma00_stageWitnessFormula {n : ℕ} (tx ti : L2.Term (Empty ⊕ Fin n)) :
    (stageWitnessFormula tx ti).IsSigma00 := by
  simp [stageWitnessFormula]

@[simp]
private theorem realize_stageWitnessFormula {n : ℕ} {xs : Fin n → N} {y : N} {A : CodedSet M}
    (tx ti : L2.Term (Empty ⊕ Fin n)) :
    (stageWitnessFormula tx ti).Realize M (Fin.snoc xs y) ![A] ↔
      StageWitness A (tx.realize (Sum.elim Empty.elim xs))
        (ti.realize (Sum.elim Empty.elim xs)) y := by
  simp only [stageWitnessFormula, StageWitness, BareFormula.Realize,
    BoundedFormula.realize_leastWitness, Fin.init_snoc, Fin.snoc_last]
  exact and_congr (realize_stageCandFormula tx ti)
    (forall₂_congr fun y' _ => not_congr (realize_stageCandFormula tx ti))

private def hirstColorFormula {n : ℕ} (tk tx ti : L2.Term (Empty ⊕ Fin n)) :
    BareFormula L2 n 1 :=
  L2.ltFormula ti tk ⊓
    L2.exLtN (tx + 1)
      (stageWitnessFormula tx ti ⊓
        L2.allLtN (tk.liftAt 1 n)
          (L2.allLtN (tx.liftAt 2 n + 1)
            (stageWitnessFormula (tx.liftAt 2 n) (&(Fin.last (n + 1))) ⟹
              L2.leFormula (&(Fin.last (n + 2))) (&(Fin.last n).castSucc.castSucc))) ⊓
        L2.allLtN (ti.liftAt 1 n)
          (L2.allLtN (tx.liftAt 2 n + 1)
            (stageWitnessFormula (tx.liftAt 2 n) (&(Fin.last (n + 1))) ⟹
              L2.ltFormula (&(Fin.last (n + 2))) (&(Fin.last n).castSucc.castSucc))))

@[simp]
private theorem isSigma00_hirstColorFormula {n : ℕ} (tk tx ti : L2.Term (Empty ⊕ Fin n)) :
    (hirstColorFormula tk tx ti).IsSigma00 := by
  simp [hirstColorFormula]

@[simp]
private theorem realize_hirstColorFormula (hB : M ⊨ basicAxioms)
    {n : ℕ} {xs : Fin n → N} {A : CodedSet M} (tk tx ti : L2.Term (Empty ⊕ Fin n)) :
    (hirstColorFormula tk tx ti).Realize M xs ![A] ↔
      HirstColor A (tk.realize (Sum.elim Empty.elim xs)) (tx.realize (Sum.elim Empty.elim xs))
        (ti.realize (Sum.elim Empty.elim xs)) := by
  simp only [hirstColorFormula, HirstColor, BareFormula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, L2.realize_exLtN, L2.realize_allLtN, L2.realize_ltFormula,
    L2.realize_leFormula, realize_stageWitnessFormula, L2.realize_add, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc,
    FirstOrder.Language.Term.realize_liftAt_self (k := 1),
    FirstOrder.Language.Term.realize_liftAt_self (k := 2),
    Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, -, ⟨hw, hmax⟩, hmin⟩
    exact ⟨y, hw,
      fun j hj y' hw' => hmax j hj y' ((L2.lt_add_one_iff hB).mpr hw'.le) hw',
      fun j hj y' hw' => hmin j hj y' ((L2.lt_add_one_iff hB).mpr hw'.le) hw'⟩
  · rintro ⟨y, hw, hmax, hmin⟩
    exact ⟨y, (L2.lt_add_one_iff hB).mpr hw.le,
      ⟨hw, fun j hj y' _ hw' => hmax j hj y' hw'⟩,
      fun j hj y' _ hw' => hmin j hj y' hw'⟩

private theorem exists_stageWitness (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (A : CodedSet M) (x i : N) : ∃ y : N, StageWitness A x i y :=
  exists_least_of_models_sigma0kInd hB hI0 (stageCandFormula (&0) (&1))
    (.of_isSigma00 (by simp)) ![x, i] ![A] (P := StageCand A x i)
    (fun y => by
      simpa using realize_stageCandFormula (xs := ![x, i]) (y := y) (A := A) (&0) (&1))
    ⟨x, .inr rfl⟩

private theorem exists_hirstColor (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (A : CodedSet M) {k : N} (hk : L2.lt L2.zero k) (x : N) :
    ∃ i : N, HirstColor A k x i := by
  have hk0 : k ≠ L2.zero := fun h => L2.not_lt_zero hB L2.zero (h ▸ hk)
  obtain ⟨r, -, rfl⟩ := L2.exists_eq_add_one_of_ne_zero hB hI0 hk0
  let φ : BareFormula L2 2 1 := L2.exLtN (&1 + 1) (hirstColorFormula (&1 + 1) (&0) (&2))
  have hreal (m : N) : φ.Realize M (Fin.snoc ![x] m) ![A] ↔
      ∃ i : N, HirstColor A (L2.add m L2.one) x i := by
    simp only [φ, BareFormula.Realize, L2.realize_exLtN, realize_hirstColorFormula hB,
      L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi.1, hi⟩⟩
  refine induction_of_models_sigma0kInd hI0 φ (.of_isSigma00 (by simp [φ])) ![x] ![A] hreal ?_ ?_ r
  · obtain ⟨y, hy⟩ := exists_stageWitness hB hI0 A x L2.zero
    refine ⟨L2.zero, by simpa [L2.zero_add hB hI0] using L2.zero_lt_one hB hI0, y, hy, ?_,
      fun j hj => absurd hj (L2.not_lt_zero hB j)⟩
    intro j hj y' hy'
    have hj0 : j = L2.zero :=
      (L2.lt_one_iff_eq_zero hB hI0).mp (by simpa [L2.zero_add hB hI0] using hj)
    rw [hj0] at hy'
    exact hy'.unique hB hI0 hy ▸ L2.le_refl y
  · intro m ⟨i, hi, y, hy, hmax, hmin⟩
    let M' := L2.add m L2.one
    obtain ⟨ym, hym⟩ := exists_stageWitness hB hI0 A x M'
    by_cases hlt : L2.lt y ym
    · refine ⟨M', L2.lt_add_one hB M', ym, hym, fun j hj y' hy' => ?_,
        fun j hj y' hy' => L2.lt_of_le_of_lt hB hI0 (hmax j hj y' hy') hlt⟩
      rcases (L2.le_def j M').mp ((L2.lt_add_one_iff hB).mp hj) with hj' | rfl
      · exact L2.le_of_lt (L2.lt_of_le_of_lt hB hI0 (hmax j hj' y' hy') hlt)
      · exact hy'.unique hB hI0 hym ▸ L2.le_refl ym
    · have hle : L2.le ym y := (L2.not_lt hB hI0).mp hlt
      refine ⟨i, L2.lt_trans hB hI0 hi (L2.lt_add_one hB M'), y, hy, fun j hj y' hy' => ?_, hmin⟩
      rcases (L2.le_def j M').mp ((L2.lt_add_one_iff hB).mp hj) with hj' | rfl
      · exact hmax j hj' y' hy'
      · exact hy'.unique hB hI0 hym ▸ hle

private theorem exists_hirstColoring (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (A : CodedSet M) {k : N} (hk : L2.lt L2.zero k) :
    ∃ c : CodedSet M, c.IsColoring L2.one k ∧
      ∀ s x col : N, L2.IsSeqCode s L2.one → L2.SeqAt s L2.zero x →
        (L2.pair s col ∈ c ↔ HirstColor A k x col) := by
  let φ : BareFormula L2 3 1 :=
    L2.isSeqCodeFormula (&1) 1 ⊓
      L2.exLtN (&1) (L2.seqAtFormula (&1) 0 (&3) ⊓ hirstColorFormula (&0) (&3) (&2))
  let R (s col : N) : Prop :=
    L2.IsSeqCode s L2.one ∧ ∃ x : N, L2.SeqAt s L2.zero x ∧ HirstColor A k x col
  obtain ⟨c, hc⟩ := L2.exists_codedSet_pair_rel hB hI0 hCA φ (by simp [φ])
    ![k] ![A] (R := R) fun s col => by
      simp only [φ, R, BareFormula.Realize, BoundedFormula.realize_inf, L2.realize_exLtN,
        L2.realize_isSeqCodeFormula hB hI0, L2.realize_seqAtFormula hB hI0,
        realize_hirstColorFormula hB, L2.realize_zero, L2.realize_one,
        FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr]
      exact and_congr_right fun _ =>
        ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx.lt_right hB hI0, hx, h⟩⟩
  have hpair (s col : N) : L2.pair s col ∈ c ↔ R s col := by
    rw [hc]
    exact ⟨fun ⟨s', col', heq, hr⟩ => by
        obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI0).mp heq; exact hr,
      fun hr => ⟨s, col, rfl, hr⟩⟩
  refine ⟨c, ⟨L2.zero_lt_one hB hI0, hk, fun s hs => ?_, fun p hp => ?_⟩,
    fun s x col hs hx => (hpair s col).trans
      ⟨fun ⟨_, x', hx', h⟩ => hs.eq_of_seqAt hB hI0 hx' hx ▸ h, fun h => ⟨hs, x, hx, h⟩⟩⟩
  · have hcode := (L2.isIncSeq_one_iff hB hI0).mp hs
    obtain ⟨x, hx, -⟩ := hcode.existsUnique_seqAt hB hI0 (L2.zero_lt_one hB hI0)
    obtain ⟨col, hcol⟩ := exists_hirstColor hB hI0 A hk x
    refine ⟨col, ⟨hcol.1, (hpair s col).mpr ⟨hcode, x, hx, hcol⟩⟩, fun col' ⟨_, hm'⟩ => ?_⟩
    obtain ⟨_, x', hx', hcol'⟩ := (hpair s col').mp hm'
    rw [hcode.eq_of_seqAt hB hI0 hx' hx] at hcol'
    exact hcol'.unique hB hI0 hcol
  · obtain ⟨s, col, rfl, hs, x, _, hcol⟩ := (hc p).mp hp
    exact ⟨s, col, (L2.isIncSeq_one_iff hB hI0).mpr hs, hcol.1, rfl⟩

private theorem exists_bound_of_modelsRT1_codedSet (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) (hRT : M.ModelsRT1) (A : CodedSet M) (k : N)
    (hall : ∀ i : N, L2.lt i k → ∃ y : N, ∀ z : N, L2.pair (L2.pair i y) z ∈ A) :
    ∃ w : N, ∀ i : N, L2.lt i k →
      ∃ y : N, L2.lt y w ∧ ∀ z : N, L2.pair (L2.pair i y) z ∈ A := by
  have hI0 := hI.mono (sigma0kInd_mono zero_le_one)
  by_cases hk0 : k = L2.zero
  · exact ⟨L2.zero, fun i hi => absurd (hk0 ▸ hi) (L2.not_lt_zero hB i)⟩
  have hk : L2.lt L2.zero k := L2.zero_lt_of_ne_zero hB hI0 hk0
  obtain ⟨c, hc, hcmem⟩ := exists_hirstColoring hB hI0 hCA A hk
  obtain ⟨H, hHinf, i₀, hi₀, hHhom⟩ := hRT k hk c hc
  obtain ⟨y₀, hy₀⟩ := hall i₀ hi₀
  let w : N := L2.add y₀ L2.one
  refine ⟨w, fun j hj => ?_⟩
  by_contra hno
  push Not at hno
  -- By `Σ⁰₁` bounding, a single stage `s₀` refutes every candidate `y < w` for `j`.
  let ψ : BareFormula L2 3 1 := ∼(.bdMem (L2.pairTerm (L2.pairTerm (&0) (&1)) (&2)) 0)
  have hB1 : M ⊨ sigma0kBound 1 := models_sigma0kBound_of_models_sigma0kInd hB hI
  obtain ⟨s₀, hs₀⟩ := bounding_of_models_sigma0kBound hB1 (ψ := ψ)
    (.of_isSigma00 (by simp [ψ])) (v := Empty.elim) (V := Empty.elim) (xs := ![j]) (Xs := ![A]) w
    fun y hy => by
      obtain ⟨z, hz⟩ := hno y hy
      exact ⟨z, by simpa [ψ] using hz⟩
  obtain ⟨x, hxH, hlt⟩ := H.infinite_def.mp hHinf (L2.add s₀ w)
  have hs₀x : L2.le s₀ x := L2.le_of_lt (L2.lt_of_le_of_lt hB hI0 (L2.le_add_right hB hI0 s₀ w) hlt)
  have hwx : L2.le w x := L2.le_of_lt (L2.lt_of_le_of_lt hB hI0 (L2.le_add_left hB hI0 s₀ w) hlt)
  obtain ⟨s, ⟨hs, hsx⟩, -⟩ := L2.existsUnique_singletonSeq hB hI x
  have hmemH : L2.pair s i₀ ∈ c := hHhom s ((L2.isIncSeq_one_iff hB hI0).mpr hs) fun i y hi hy => by
    rw [(L2.lt_one_iff_eq_zero hB hI0).mp hi] at hy
    exact hs.eq_of_seqAt hB hI0 hy hsx ▸ hxH
  obtain ⟨_, y₁, hy₁, hmax, -⟩ := (hcmem s x i₀ hs hsx).mp hmemH
  have hy₁le : L2.le y₁ y₀ := (L2.not_lt hB hI0).mp fun h =>
    hy₁.2 y₀ h (.inl ⟨L2.lt_of_lt_of_le hB hI0 h hy₁.le, fun z _ => hy₀ z⟩)
  obtain ⟨y₂, hy₂⟩ := exists_stageWitness hB hI0 A x j
  have hwy₂ : L2.le w y₂ := (L2.not_lt hB hI0).mp fun hy₂w => by
    obtain ⟨z, hzs₀, hz⟩ := hs₀ y₂ hy₂w
    have hz' : L2.pair (L2.pair j y₂) z ∉ A := by simpa [ψ] using hz
    rcases hy₂.1 with ⟨-, hgood⟩ | hy₂eq
    · exact hz' (hgood z (L2.lt_of_lt_of_le hB hI0 hzs₀ hs₀x))
    · exact absurd (L2.lt_of_lt_of_le hB hI0 (hy₂eq ▸ hy₂w) hwx) (L2.lt_irrefl hB hI0 x)
  exact (L2.not_lt hB hI0).mpr (hmax j hj y₂ hy₂)
    (L2.lt_of_le_of_lt hB hI0 hy₁le (L2.lt_of_lt_of_le hB hI0 (L2.lt_add_one hB y₀) hwy₂))

/-- Every binary `Π⁰₁` predicate is the universal projection `∀ z, ((i, y), z) ∈ A` of a coded
ternary relation `A`. -/
private theorem exists_codedSet_ternary_of_isPi0_one (hB : M ⊨ basicAxioms)
    (hI0 : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0) {n s : ℕ}
    (φ : BareFormula L2 (n + 2) s) (hφ : φ.IsPi0 1) (ρ : Fin n → N) (σ : Fin s → CodedSet M) :
    ∃ A : CodedSet M, ∀ i y : N,
      φ.Realize M (Fin.snoc (Fin.snoc ρ i) y) σ ↔ ∀ z : N, L2.pair (L2.pair i y) z ∈ A := by
  let θ : BareFormula L2 (n + 3) s := φ.contractAllN 0
  have hθ : θ.IsSigma00 := BoundedFormula.isArithLevel_zero_iff.mp hφ.contractAllN
  obtain ⟨A, hA⟩ := L2.exists_codedSet_pair_pair_rel hB hI0 hCA θ hθ ρ σ
    (fun _ _ _ => Iff.rfl)
  refine ⟨A, fun i y => ?_⟩
  have hc := BoundedFormula.realize_allN_contractAllN hB hI0 0 φ (v := Empty.elim)
    (xs := Fin.snoc (Fin.snoc ρ i) y) (V := Empty.elim) (Xs := σ)
  rw [BoundedFormula.realize_allN] at hc
  refine hc.symm.trans (forall_congr' fun z => ?_)
  simp [θ, hA, L2.pair_inj hB hI0, BareFormula.Realize]

/-- Over `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension (in particular over `RCA₀`),
quantified singleton Ramsey's theorem `RT¹` implies `Σ⁰₂` bounding `BΣ⁰₂` [DM, Thm. 6.5.1]. -/
theorem models_sigma0kBound_two_of_modelsRT1 (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) (hRT : M.ModelsRT1) : M ⊨ sigma0kBound 2 := by
  have hI0 := hI.mono (sigma0kInd_mono zero_le_one)
  refine (models_sigma0kBound_succ_iff_models_pi0kBound hB hI0 1).mpr ?_
  refine models_pi0kBound_iff.mpr fun n s φ hφ =>
    (M.satisfies_boundInstance φ).mpr fun ρ σ k hall => ?_
  obtain ⟨A, hA⟩ := exists_codedSet_ternary_of_isPi0_one hB hI0 hCA φ hφ ρ σ
  obtain ⟨w, hw⟩ := exists_bound_of_modelsRT1_codedSet hB hI hCA hRT A k
    fun i hi => let ⟨y, hy⟩ := hall i hi; ⟨y, (hA i y).mp hy⟩
  exact ⟨w, fun i hi => let ⟨y, hyw, hy⟩ := hw i hi; ⟨y, hyw, (hA i y).mpr hy⟩⟩

/-- **Hirst's theorem**: over `RCA₀`, quantified singleton Ramsey's theorem `RT¹` is equivalent
to `Σ⁰₂` bounding `BΣ⁰₂` [DM, Thm. 6.5.1]. -/
theorem modelsRT1_iff_models_sigma0kBound_two (hM : M ⊨ RCA0) :
    M.ModelsRT1 ↔ M ⊨ sigma0kBound 2 :=
  ⟨models_sigma0kBound_two_of_modelsRT1 (models_RCA0_iff.mp hM).1 (models_RCA0_iff.mp hM).2.1
    (models_sigma0kCA_zero_of_models_RCA0 hM),
   modelsRT1_of_models_sigma0kBound_two hM⟩

end TauCeti.SecondOrderArithmetic
