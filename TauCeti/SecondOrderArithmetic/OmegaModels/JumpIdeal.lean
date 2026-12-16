/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PiLex
public import TauCeti.Computability.Hierarchy.Post
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections

/-!
# Jump ideals and the arithmetical sets

A **jump ideal** is a Turing ideal `S : Set (Set ℕ)` closed under the Turing jump `Set.jump`.
Equivalently, jump ideals are the second-order parts of `ω`-models of `ACA₀`.

By Kleene's basis theorem relative to `X`, every infinite `X`-computable binary tree admits an
`X.jump`-computable leftmost infinite branch, so every jump ideal is a Scott set. The collection
`ARITH` of sets Turing reducible to some finite iterate `Set.jump^[n] ∅` coincides with the
arithmetical sets (`∃ n, IsSigma ∅ n (· ∈ X)`) by Post's theorem and is the unique minimum jump
ideal. We also record the standard non-closure checks: the `ω`-jump lies outside `ARITH`, and no
principal Turing ideal `{Y | Y ≤_T X}` is a jump ideal.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsJumpIdeal`: Turing ideals closed under `Set.jump`.
* `TauCeti.SecondOrderArithmetic.ARITH`: the collection of arithmetical subsets of `ℕ`.

## Main results

* `TauCeti.SecondOrderArithmetic.isPi_one_infinite_subAt`: extendible nodes of an
  `X`-computable binary tree form a `Π⁰₁(X)` predicate.
* `TauCeti.SecondOrderArithmetic.exists_leftmost_isBranch_turingReducible_jump`: Kleene's basis
  theorem relative to `X`—every infinite `X`-computable binary tree has an `X.jump`-computable
  leftmost infinite branch.
* `TauCeti.SecondOrderArithmetic.isScottSet_of_isJumpIdeal`: every jump ideal is a Scott set.
* `TauCeti.SecondOrderArithmetic.mem_ARITH_iff_exists_isSigma`: Post's characterization of `ARITH`.
* `TauCeti.SecondOrderArithmetic.isJumpIdeal_ARITH`,
  `TauCeti.SecondOrderArithmetic.ARITH_subset_of_isJumpIdeal`: `ARITH` is the unique minimum
  jump ideal.
* `TauCeti.SecondOrderArithmetic.omegaJump_empty_notMem_ARITH`,
  `TauCeti.SecondOrderArithmetic.not_isJumpIdeal_turingReducible`: separation witnesses.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §§III.1, VIII.1.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§2.8.17, 5.6.3–5.6.4, 5.6.9.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.ArithmeticalHierarchy

/-- A **jump ideal**: a Turing ideal closed under the Turing jump [S, VIII.1; DM, 5.6.3]. -/
structure IsJumpIdeal (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- A jump ideal is closed under the Turing jump. -/
  jump_mem : ∀ {X}, X ∈ S → X.jump ∈ S

/-- Every jump ideal is closed under all finite iterates of the Turing jump. -/
theorem IsJumpIdeal.iterate_jump_mem {S : Set (Set ℕ)} (hS : IsJumpIdeal S) {X : Set ℕ}
    (hX : X ∈ S) (n : ℕ) : Set.jump^[n] X ∈ S :=
  (show Set.MapsTo Set.jump S S from fun _ h => hS.jump_mem h).iterate n hX

/-! ### Kleene's basis theorem relative to an oracle -/

/-- For an `X`-computable binary tree `T`, the nodes with infinitely many extensions in `T` form
a `Π⁰₁(X)` predicate. -/
theorem isPi_one_infinite_subAt {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTX : TuringReducible (encodeTree T).oracle X.oracle) :
    IsPi X 1 fun σ : List Bool => (Descriptive.Tree.subAt T σ : Set (List Bool)).Infinite := by
  have hmem : IsSigma X 0 (fun p : List Bool × List Bool => p.1 ++ p.2 ∈ T) :=
    ((isSigma_zero_mem_iff_turingReducible.2 hTX).preimage
      (Primrec.encode.comp (Primrec.list_append.comp Primrec.fst Primrec.snd)).computableIn).of_eq
      fun _ => encode_mem_encodeTree_iff
  let binStrings (n : ℕ) : List (List Bool) := (List.replicate n [false, true]).sections
  have hbin : Primrec binStrings :=
    Primrec.list_sections.comp
      (Primrec.list_replicate.comp Primrec.id (Primrec.const [false, true]))
  have hmem_bin : ∀ n τ, τ ∈ binStrings n ↔ τ.length = n := fun n τ => by
    simp only [binStrings, List.mem_sections_replicate, and_iff_left_iff_imp]
    intro _ b _
    cases b <;> simp
  have hmem_idx : IsSigma X 0
      (fun p : (List Bool × ℕ) × ℕ => p.1.1 ++ (binStrings p.1.2).getD p.2 [] ∈ T) :=
    hmem.preimage ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.list_getD ([] : List Bool)).comp (hbin.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd)).computableIn
  have hlen :
      IsSigma X 0 (fun q : List Bool × ℕ => ∃ τ : List Bool, τ.length = q.2 ∧ q.1 ++ τ ∈ T) := by
    refine (hmem_idx.exists_lt
      (Primrec.list_length.comp (hbin.comp Primrec.snd)).computableIn).of_eq fun q => ?_
    constructor
    · rintro ⟨i, hi, hqi⟩
      refine ⟨(binStrings q.2)[i], (hmem_bin q.2 _).1 (List.getElem_mem hi), ?_⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hqi
    · rintro ⟨τ, hτlen, hqτ⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem_bin q.2 τ).2 hτlen)
      exact ⟨i, hi, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hqτ⟩
  exact (isPi_succ_iff.2 ⟨_, hlen, fun _ => Iff.rfl⟩).of_eq fun σ =>
    ((Descriptive.Tree.isFinitelyBranching_of_finite T).infinite_subAt_iff_forall_exists_length
      σ).symm

/-- **Kleene's basis theorem** relative to `X`: every infinite `X`-computable binary tree admits
an `X.jump`-computable leftmost infinite branch [DM, 2.8.17]. -/
theorem exists_leftmost_isBranch_turingReducible_jump {X : Set ℕ} {T : Descriptive.tree Bool}
    (hT : (T : Set (List Bool)).Infinite)
    (hTX : TuringReducible (encodeTree T).oracle X.oracle) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧
      (∀ g : ℕ → Bool, Descriptive.Tree.IsBranch T g → toLex f ≤ toLex g) ∧
      TuringReducible (pathSet f).oracle X.jump.oracle := by
  obtain ⟨ext, hext, hext_iff⟩ := isSigma_zero_iff.1
    (isDelta_two_iff_isSigma_zero_jump.1 (isPi_one_infinite_subAt hTX).delta_succ)
  let p : ℕ → List Bool :=
    Nat.rec [] fun _ σ => cond (ext (σ ++ [false])) (σ ++ [false]) (σ ++ [true])
  let f : ℕ → Bool := fun n => !(ext (p n ++ [false]))
  let mkStep (b : Bool) : ComputableIn₂ {X.jump.oracle}
      fun (_ : ℕ) (q : ℕ × List Bool) => q.2 ++ [b] :=
    Primrec.list_concat.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair (ComputableIn.const b))
  have hstep : ComputableIn₂ {X.jump.oracle}
      fun (_ : ℕ) (q : ℕ × List Bool) =>
        cond (ext (q.2 ++ [false])) (q.2 ++ [false]) (q.2 ++ [true]) :=
    (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).computableIn.comp
      ((hext.comp (mkStep false)).pair ((mkStep false).pair (mkStep true)))
  have hp_comp : ComputableIn {X.jump.oracle} p :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hstep
  have hf_comp : ComputableIn {X.jump.oracle} f :=
    Primrec.not.computableIn.comp
      (hext.comp (Primrec.list_concat.computableIn.comp (hp_comp.pair (ComputableIn.const false))))
  have hstep_eq (n : ℕ) : p (n + 1) = p n ++ [f n] := by
    dsimp [p, f]; cases ext (p n ++ [false]) <;> rfl
  have hinf : ∀ n, (Descriptive.Tree.subAt T (p n) : Set (List Bool)).Infinite := by
    intro n
    induction n with
    | zero => simpa [p, Descriptive.Tree.subAt_nil] using hT
    | succ n ih =>
      rw [hstep_eq]
      cases h0 : ext (p n ++ [false])
      · obtain ⟨b, hb⟩ :=
          (Descriptive.Tree.isFinitelyBranching_of_finite T).exists_infinite_subAt_concat ih
        cases b
        · exact absurd hb (by rw [← hext_iff, h0]; simp)
        · simpa [f, h0] using hb
      · simpa [f, h0] using (hext_iff _).1 h0
  refine ⟨f, Descriptive.Tree.isBranch_of_step rfl hstep_eq fun n =>
    Descriptive.Tree.mem_of_append ((Descriptive.Tree.mem_subAt T (p n) _).1
      (hinf n).nonempty.choose_spec), fun g hg => le_of_not_gt fun hlt => ?_,
    computableIn_iff_turingReducible_pathSet.1 hf_comp⟩
  obtain ⟨n, hagree, hn⟩ := (hlt : Pi.Lex (· < ·) (· < ·) g f)
  simp only [Pi.toLex_apply] at hagree hn
  obtain ⟨hgn, hfn⟩ := Bool.lt_iff.1 hn
  have hseg : Descriptive.Tree.initialSegment g (n + 1) = p n ++ [false] := by
    rw [Descriptive.Tree.initialSegment_succ,
      Descriptive.Tree.initialSegment_eq_initialSegment_iff.2 hagree,
      ← Descriptive.Tree.initialSegment_eq_of_step rfl hstep_eq n, hgn]
  have hext_false : ext (p n ++ [false]) = true :=
    (hext_iff _).2 (hseg ▸ hg.infinite_subAt_initialSegment (n + 1))
  simp [f, hext_false] at hfn

/-- Every jump ideal is a Scott set [DM, 5.6.3]. -/
theorem isScottSet_of_isJumpIdeal {S : Set (Set ℕ)} (hS : IsJumpIdeal S) : IsScottSet S where
  toIsTuringIdeal := hS.toIsTuringIdeal
  has_path _ hT hTS :=
    let ⟨f, hfT, _, hfJ⟩ := exists_leftmost_isBranch_turingReducible_jump hT .rfl
    ⟨f, hfT, hS.downward (hS.jump_mem hTS) hfJ⟩

/-! ### Constructions and the arithmetical sets `ARITH` -/

/-- The intersection of any family of jump ideals is a jump ideal. -/
theorem isJumpIdeal_sInter {ℱ : Set (Set (Set ℕ))} (h : ∀ S ∈ ℱ, IsJumpIdeal S) :
    IsJumpIdeal (⋂₀ ℱ) where
  toIsTuringIdeal := isTuringIdeal_sInter fun S hS => (h S hS).toIsTuringIdeal
  jump_mem hX S hS := (h S hS).jump_mem (hX S hS)

/-- The full powerset `Set.univ` of `ℕ` is a jump ideal. -/
theorem isJumpIdeal_univ : IsJumpIdeal Set.univ where
  toIsTuringIdeal := isTuringIdeal_univ
  jump_mem _ := Set.mem_univ _

/-- The collection `ARITH` of all arithmetical subsets of `ℕ` [S, VIII.1.11; DM, 5.6.4]. -/
def ARITH : Set (Set ℕ) :=
  {X : Set ℕ | ∃ n : ℕ, TuringReducible X.oracle (Set.jump^[n] ∅).oracle}

/-- Membership in `ARITH` means Turing reducibility to some finite jump of `∅`. -/
@[simp]
theorem mem_ARITH {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, TuringReducible X.oracle (Set.jump^[n] ∅).oracle :=
  Iff.rfl

/-- By Post's theorem, `ARITH` consists precisely of the sets in the arithmetical hierarchy over
`∅` [S, III.1, VIII.1.11; DM, 5.6.4]. -/
theorem mem_ARITH_iff_exists_isSigma {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, IsSigma ∅ n (· ∈ X) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (isDelta_iff.1 (isDelta_succ_mem_iff_turingReducible_iterate_jump.2 hn)).1⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, isDelta_succ_mem_iff_turingReducible_iterate_jump.1 hn.delta_succ⟩

/-- `ARITH` equals `{X | ∃ n, IsSigma ∅ n (· ∈ X)}` [S, VIII.1.11; DM, 5.6.4]. -/
theorem ARITH_eq_setOf_exists_isSigma :
    ARITH = {X : Set ℕ | ∃ n : ℕ, IsSigma ∅ n (· ∈ X)} :=
  Set.ext fun _ => mem_ARITH_iff_exists_isSigma

/-- The arithmetical sets `ARITH` form a jump ideal [S, VIII.1.11; DM, 5.6.4]. -/
theorem isJumpIdeal_ARITH : IsJumpIdeal ARITH where
  toIsTuringIdeal := isTuringIdeal_setOf_exists_turingReducible fun i =>
    Set.turingReducible_iterate_jump_of_le ∅ i.le_succ
  jump_mem := by
    rintro X ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Set.turingReducible_jump_jump hn

/-- `ARITH` is contained in every jump ideal [S, VIII.1.11; DM, 5.6.4]. -/
theorem ARITH_subset_of_isJumpIdeal {S : Set (Set ℕ)} (hS : IsJumpIdeal S) : ARITH ⊆ S := by
  rintro X ⟨n, hn⟩
  exact hS.downward (hS.iterate_jump_mem hS.empty_mem n) hn

/-- The arithmetical sets `ARITH` form a Scott set. -/
theorem isScottSet_ARITH : IsScottSet ARITH :=
  isScottSet_of_isJumpIdeal isJumpIdeal_ARITH

/-! ### Separation checks -/

/-- Every finite jump of `∅` belongs to `ARITH` [DM, 5.6.9]. -/
theorem iterate_jump_empty_mem_ARITH (n : ℕ) : Set.jump^[n] (∅ : Set ℕ) ∈ ARITH :=
  ⟨n, .rfl⟩

/-- The `ω`-jump `{⟨n, x⟩ | x ∈ ∅⁽ⁿ⁾}` is not arithmetical [DM, 5.6.9]. -/
theorem omegaJump_empty_notMem_ARITH :
    {p : ℕ | p.unpair.2 ∈ Set.jump^[p.unpair.1] (∅ : Set ℕ)} ∉ ARITH := by
  rintro ⟨n, hn⟩
  have hred : TuringReducible (Set.jump^[n + 1] (∅ : Set ℕ)).oracle
      {p : ℕ | p.unpair.2 ∈ Set.jump^[p.unpair.1] (∅ : Set ℕ)}.oracle :=
    ManyOneReducible.turingReducible_oracle
      ⟨fun x => Nat.pair (n + 1) x,
        (Primrec₂.natPair.comp (Primrec.const (n + 1)) Primrec.id).to_comp,
        fun x => by simp⟩
  exact Set.not_iterate_jump_turingReducible_of_lt ∅ n.lt_succ_self (hred.trans hn)

/-- No principal Turing ideal `{Y | Y ≤_T X}` is a jump ideal. -/
theorem not_isJumpIdeal_turingReducible (X : Set ℕ) :
    ¬IsJumpIdeal {Y : Set ℕ | TuringReducible Y.oracle X.oracle} :=
  fun h => Set.not_jump_turingReducible X (h.jump_mem .rfl)

end TauCeti.SecondOrderArithmetic
