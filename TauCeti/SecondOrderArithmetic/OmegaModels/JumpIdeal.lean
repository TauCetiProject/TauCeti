/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Post
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import TauCeti.Computability.Primrec.List

/-!
# Jump ideals and the arithmetical sets

A **jump ideal** is a Turing ideal `S : Set (Set ℕ)` closed under the Turing jump `Set.jump`.
Equivalently, jump ideals are the second-order parts of `ω`-models of `ACA₀`.

By Kleene's basis theorem relative to `X`, every infinite `X`-computable binary tree admits an
infinite path computable in `X.jump`, so every jump ideal is a Scott set. The collection `ARITH`
of sets Turing reducible to some finite iterate `Set.jump^[n] ∅` coincides with the arithmetical
sets (`∃ n, IsSigma ∅ n (· ∈ X)`) by Post's theorem and is the unique minimum jump ideal. We also
record the standard non-closure checks: the `ω`-jump lies outside `ARITH`, and no principal Turing
ideal `{Y | Y ≤_T X}` is a jump ideal.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsJumpIdeal`: Turing ideals closed under `Set.jump`.
* `TauCeti.SecondOrderArithmetic.ARITH`: the collection of arithmetical subsets of `ℕ`.

## Main results

* `TauCeti.SecondOrderArithmetic.exists_isPath_turingReducible_jump`: Kleene's basis theorem
  relative to `X`—every infinite `X`-computable binary tree has an `X.jump`-computable path.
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
    (hX : X ∈ S) (n : ℕ) : Set.jump^[n] X ∈ S := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hS.jump_mem ih

/-! ### Kleene's basis theorem relative to an oracle -/

private theorem isSigma_zero_jump_infinite_extensions {X : Set ℕ} {T : Set (List Bool)}
    (hT : IsTree T) (hTX : TuringReducible (encodeTree T).oracle X.oracle) :
    IsSigma X.jump 0 fun σ : List Bool => {τ : List Bool | σ ++ τ ∈ T}.Infinite := by
  have hmem : IsSigma X 0 (fun p : List Bool × List Bool => p.1 ++ p.2 ∈ T) :=
    ((isSigma_zero_mem_iff_turingReducible.2 hTX).preimage
      (Primrec.encode.comp (Primrec.list_append.comp Primrec.fst Primrec.snd)).computableIn).of_eq
      fun _ => encode_mem_encodeTree_iff
  let binStrings (n : ℕ) : List (List Bool) := (List.replicate n [false, true]).sections
  have hbin : Primrec binStrings :=
    Primrec.list_sections.comp
      (Primrec.list_replicate.comp Primrec.id (Primrec.const [false, true]))
  have hmem_bin : ∀ n τ, τ ∈ binStrings n ↔ τ.length = n := by
    intro n τ
    rw [List.mem_sections]
    constructor
    · intro h
      simpa using h.length_eq
    · rintro rfl
      induction τ with
      | nil => exact List.Forall₂.nil
      | cons b τ ih =>
        rw [List.length_cons, List.replicate_succ]
        exact List.Forall₂.cons (by cases b <;> simp) ih
  have hmem_idx : IsSigma X 0
      (fun p : (List Bool × ℕ) × ℕ => p.1.1 ++ ((binStrings p.1.2)[p.2]?.getD []) ∈ T) :=
    hmem.preimage ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (hbin.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
        (Primrec.const ([] : List Bool)))).computableIn
  have hlen :
      IsSigma X 0 (fun q : List Bool × ℕ => ∃ τ : List Bool, τ.length = q.2 ∧ q.1 ++ τ ∈ T) := by
    refine (hmem_idx.exists_lt
      (Primrec.list_length.comp (hbin.comp Primrec.snd)).computableIn).of_eq fun q => ?_
    constructor
    · rintro ⟨i, hi, hqi⟩
      refine ⟨(binStrings q.2)[i], (hmem_bin q.2 _).1 (List.getElem_mem hi), ?_⟩
      simpa [List.getElem?_eq_getElem hi] using hqi
    · rintro ⟨τ, hτlen, hqτ⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem_bin q.2 τ).2 hτlen)
      exact ⟨i, hi, by simpa [List.getElem?_eq_getElem hi] using hqτ⟩
  have hpi : IsPi X 1 (fun σ : List Bool => {τ : List Bool | σ ++ τ ∈ T}.Infinite) :=
    (isPi_succ_iff.2 ⟨_, hlen, fun σ => Iff.rfl⟩).of_eq fun σ =>
      (hT.infinite_extensions_iff_forall_exists_length σ).symm
  exact isDelta_two_iff_isSigma_zero_jump.1 hpi.delta_succ

/-- **Kleene's basis theorem** relative to `X`: every infinite `X`-computable binary tree admits
an infinite path computable in `X.jump` [DM, 2.8.17]. -/
theorem exists_isPath_turingReducible_jump {X : Set ℕ} {T : Set (List Bool)}
    (hT : IsInfiniteBinaryTree T) (hTX : TuringReducible (encodeTree T).oracle X.oracle) :
    ∃ f : ℕ → Bool, IsPath f T ∧ TuringReducible (pathSet f).oracle X.jump.oracle := by
  obtain ⟨ext, hext, hext_iff⟩ :=
    isSigma_zero_iff.1 (isSigma_zero_jump_infinite_extensions hT.isTree hTX)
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
  have hinv : ∀ n, {τ : List Bool | p n ++ τ ∈ T}.Infinite ∧
      p n = List.ofFn (fun i : Fin n => f i) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa [p] using hT.infinite, rfl⟩
    | succ n ih =>
      have hstep_eq : p (n + 1) = p n ++ [f n] := by
        dsimp [p, f]
        cases ext (p n ++ [false]) <;> rfl
      refine ⟨?_, ?_⟩
      · rw [hstep_eq]
        cases h0 : ext (p n ++ [false])
        · obtain ⟨b, hb⟩ :=
            hT.isTree.exists_infinite_extensions_concat (isFinitelyBranching_of_finite T) ih.1
          cases b
          · exact absurd hb (by rw [← hext_iff, h0]; simp)
          · simpa [f, h0] using hb
        · simpa [f, h0] using (hext_iff _).1 h0
      · rw [hstep_eq, ih.2, List.ofFn_succ', List.concat_eq_append]
        simp [Fin.val_castSucc]
  refine ⟨f, isPath_iff.2 fun n => ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := (hinv n).1.nonempty
    rw [← (hinv n).2]
    exact hT.isTree.mem_of_append hτ
  · exact isSigma_zero_mem_iff_turingReducible.1
      (isSigma_zero_iff.2 ⟨f, hf_comp, fun _ => mem_pathSet.symm⟩)

/-- Every jump ideal is a Scott set [DM, 5.6.3]. -/
theorem isScottSet_of_isJumpIdeal {S : Set (Set ℕ)} (hS : IsJumpIdeal S) : IsScottSet S where
  toIsTuringIdeal := hS.toIsTuringIdeal
  has_path _ hT hTS :=
    let ⟨f, hfT, hfJ⟩ := exists_isPath_turingReducible_jump hT .rfl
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
  toIsTuringIdeal := isTuringIdeal_setOf_exists_turingReducible fun i => by
    rw [Function.iterate_succ_apply']
    exact Set.turingReducible_jump _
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
