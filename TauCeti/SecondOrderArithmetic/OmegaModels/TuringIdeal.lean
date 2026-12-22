/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.SecondOrderArithmetic.OmegaModels.Basic
import TauCeti.Computability.RE

/-!
# Turing ideals and `REC`

A **Turing ideal** is a nonempty collection `S : Set (Set ℕ)` that is closed under the parity join
`Set.join` and closed downward under Turing reducibility. Turing ideals are the second-order parts
of `ω`-models closed under relative computability and pairing of sets.

This file defines `IsTuringIdeal`, establishes its closure properties (computable sets, finite
joins, complements, Boolean operations, and finite modifications), constructs principal ideals,
intersections, directed unions, and countable unions along increasing sequences of sets, and shows
that the collection `REC` of computable sets is the least Turing ideal, packaging the corresponding
`ω`-model as `recModel`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsTuringIdeal`: nonempty collections of subsets of `ℕ` closed
  under parity join and downward under Turing reducibility.
* `TauCeti.SecondOrderArithmetic.REC`: the collection of all computable subsets of `ℕ`.
* `TauCeti.SecondOrderArithmetic.recModel`: the `ω`-model `(ℕ, REC)`.

## Main results

* `TauCeti.SecondOrderArithmetic.IsTuringIdeal.mem_of_computablePred`: every Turing ideal
  contains all computable sets.
* `TauCeti.SecondOrderArithmetic.IsTuringIdeal.mem_iff_of_finite_symmDiff`: membership in a
  Turing ideal is invariant under finite symmetric difference.
* `TauCeti.SecondOrderArithmetic.isTuringIdeal_setOf_turingReducible`: principal downward cones
  under Turing reducibility are Turing ideals.
* `TauCeti.SecondOrderArithmetic.isTuringIdeal_sInter`: arbitrary intersections of Turing ideals
  are Turing ideals.
* `TauCeti.SecondOrderArithmetic.isTuringIdeal_sUnion_of_directedOn` and
  `TauCeti.SecondOrderArithmetic.isTuringIdeal_setOf_exists_turingReducible`: nonempty directed
  unions of Turing ideals, and unions of principal cones along increasing sequences, are Turing
  ideals.
* `TauCeti.SecondOrderArithmetic.isTuringIdeal_REC`,
  `TauCeti.SecondOrderArithmetic.REC_subset_of_isTuringIdeal`, and
  `TauCeti.SecondOrderArithmetic.isLeast_REC`: `REC` is the unique minimum Turing ideal.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§II.1.7–II.1.8.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§4.6.1, 4.6.5–4.6.6.
-/

public section

namespace TauCeti.SecondOrderArithmetic

/-- A **Turing ideal**: a nonempty collection of subsets of `ℕ` that is closed under the parity
join `Set.join` and downward closed under Turing reducibility. -/
structure IsTuringIdeal (S : Set (Set ℕ)) : Prop where
  /-- A Turing ideal is nonempty. -/
  nonempty : S.Nonempty
  /-- A Turing ideal is closed under the parity join. -/
  join_mem : ∀ {X Y}, X ∈ S → Y ∈ S → X.join Y ∈ S
  /-- A Turing ideal is downward closed under Turing reducibility. -/
  downward : ∀ {X Y}, Y ∈ S → TuringReducible X.oracle Y.oracle → X ∈ S

namespace IsTuringIdeal

variable {S : Set (Set ℕ)}

/-- Every Turing ideal contains the empty set. -/
theorem empty_mem (hS : IsTuringIdeal S) : ∅ ∈ S :=
  let ⟨_, hA⟩ := hS.nonempty
  hS.downward hA (Set.empty_turingReducible _)

/-- Every Turing ideal contains every computable set. -/
theorem mem_of_computablePred (hS : IsTuringIdeal S) {X : Set ℕ}
    (hX : ComputablePred (· ∈ X)) : X ∈ S :=
  hS.downward hS.empty_mem ((Set.turingReducible_empty_iff X).2 hX)

/-- Membership in a Turing ideal is invariant under Turing equivalence. -/
theorem mem_iff_of_turingEquivalent (hS : IsTuringIdeal S) {X Y : Set ℕ}
    (h : TuringEquivalent X.oracle Y.oracle) : X ∈ S ↔ Y ∈ S :=
  ⟨fun hX => hS.downward hX h.2, fun hY => hS.downward hY h.1⟩

/-- A parity join lies in a Turing ideal if and only if both components do. -/
theorem join_mem_iff (hS : IsTuringIdeal S) {X Y : Set ℕ} :
    X.join Y ∈ S ↔ X ∈ S ∧ Y ∈ S :=
  ⟨fun h => ⟨hS.downward h Set.turingReducible_join_left,
      hS.downward h Set.turingReducible_join_right⟩,
    fun h => hS.join_mem h.1 h.2⟩

/-- An iterated parity join of a list of sets lies in a Turing ideal if and only if every set in
the list does. -/
theorem foldr_join_mem_iff (hS : IsTuringIdeal S) {L : List (Set ℕ)} :
    L.foldr Set.join ∅ ∈ S ↔ ∀ X ∈ L, X ∈ S := by
  induction L with
  | nil => simp [hS.empty_mem]
  | cons X L ih => simp [hS.join_mem_iff, ih]

/-- Every finite family of sets in a Turing ideal has a common Turing upper bound in the ideal. -/
theorem exists_mem_forall_turingReducible_finset (hS : IsTuringIdeal S) {ι : Type*}
    (s : Finset ι) {f : ι → Set ℕ} (hf : ∀ i ∈ s, f i ∈ S) :
    ∃ Z ∈ S, ∀ i ∈ s, TuringReducible (f i).oracle Z.oracle := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, hS.empty_mem, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨Z, hZ, hred⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨(f a).join Z, hS.join_mem (hf a (Finset.mem_insert_self a s)) hZ, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Set.turingReducible_join_left
    · exact (hred i hi).trans Set.turingReducible_join_right

/-- Every finitely indexed family of sets in a Turing ideal has a common Turing upper bound in the
ideal. -/
theorem exists_mem_forall_turingReducible (hS : IsTuringIdeal S) {ι : Type*} [Finite ι]
    {f : ι → Set ℕ} (hf : ∀ i, f i ∈ S) :
    ∃ Z ∈ S, ∀ i, TuringReducible (f i).oracle Z.oracle := by
  let := Fintype.ofFinite ι
  obtain ⟨Z, hZ, hred⟩ := hS.exists_mem_forall_turingReducible_finset Finset.univ fun i _ => hf i
  exact ⟨Z, hZ, fun i => hred i (Finset.mem_univ i)⟩

/-- Every Turing ideal is closed under complement. -/
theorem compl_mem (hS : IsTuringIdeal S) {X : Set ℕ} (hX : X ∈ S) : Xᶜ ∈ S :=
  hS.downward hX X.oracle_compl_turingReducible

/-- A complement lies in a Turing ideal if and only if the original set does. -/
theorem compl_mem_iff (hS : IsTuringIdeal S) {X : Set ℕ} : Xᶜ ∈ S ↔ X ∈ S :=
  hS.mem_iff_of_turingEquivalent X.oracle_compl_turingEquivalent

/-- Every Turing ideal contains `Set.univ`. -/
theorem univ_mem (hS : IsTuringIdeal S) : Set.univ ∈ S :=
  Set.compl_empty ▸ hS.compl_mem hS.empty_mem

/-- Every Turing ideal is closed under binary union. -/
theorem union_mem (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S) (hY : Y ∈ S) : X ∪ Y ∈ S :=
  hS.downward (hS.join_mem hX hY) Set.union_turingReducible_join

/-- Every Turing ideal is closed under binary intersection. -/
theorem inter_mem (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S) (hY : Y ∈ S) : X ∩ Y ∈ S :=
  hS.downward (hS.join_mem hX hY)
    (Set.turingReducible_join_left.inter_oracle Set.turingReducible_join_right)

/-- Every Turing ideal is closed under set difference. -/
theorem sdiff_mem (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S) (hY : Y ∈ S) : X \ Y ∈ S :=
  hS.inter_mem hX (hS.compl_mem hY)

/-- Every Turing ideal is closed under symmetric difference. -/
theorem symmDiff_mem (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S) (hY : Y ∈ S) :
    symmDiff X Y ∈ S := by
  rw [Set.symmDiff_def]
  exact hS.union_mem (hS.sdiff_mem hX hY) (hS.sdiff_mem hY hX)

/-- Every Turing ideal contains every finite subset of `ℕ`. -/
theorem mem_of_finite (hS : IsTuringIdeal S) {X : Set ℕ} (hX : X.Finite) : X ∈ S :=
  hS.mem_of_computablePred hX.computablePred

/-- If `X` belongs to a Turing ideal and `Y` differs from `X` on finitely many elements, then `Y`
belongs to the ideal. -/
theorem mem_of_finite_symmDiff (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S)
    (hXY : (symmDiff X Y).Finite) : Y ∈ S := by
  rw [← symmDiff_symmDiff_cancel_left X Y]
  exact hS.symmDiff_mem hX (hS.mem_of_finite hXY)

/-- Membership in a Turing ideal is invariant under finite symmetric difference. -/
theorem mem_iff_of_finite_symmDiff (hS : IsTuringIdeal S) {X Y : Set ℕ}
    (hXY : (symmDiff X Y).Finite) : X ∈ S ↔ Y ∈ S :=
  ⟨fun hX => hS.mem_of_finite_symmDiff hX hXY,
    fun hY => hS.mem_of_finite_symmDiff hY (symmDiff_comm X Y ▸ hXY)⟩

/-- Inserting a single element does not change membership in a Turing ideal. -/
theorem insert_mem_iff (hS : IsTuringIdeal S) {X : Set ℕ} (a : ℕ) : insert a X ∈ S ↔ X ∈ S := by
  refine hS.mem_iff_of_finite_symmDiff ((Set.finite_singleton a).subset fun x hx => ?_)
  simp only [Set.symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx ⊢
  tauto

/-- Removing a single element does not change membership in a Turing ideal. -/
theorem sdiff_singleton_mem_iff (hS : IsTuringIdeal S) {X : Set ℕ} (a : ℕ) :
    X \ {a} ∈ S ↔ X ∈ S := by
  refine hS.mem_iff_of_finite_symmDiff ((Set.finite_singleton a).subset fun x hx => ?_)
  simp only [Set.symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
  tauto

end IsTuringIdeal

/-- The full powerset `Set.univ` of `ℕ` is a Turing ideal. -/
theorem isTuringIdeal_univ : IsTuringIdeal Set.univ where
  nonempty := ⟨∅, Set.mem_univ _⟩
  join_mem _ _ := Set.mem_univ _
  downward _ _ := Set.mem_univ _

/-- The principal downward cone `{Y | Y ≤_T A}` is a Turing ideal. -/
theorem isTuringIdeal_setOf_turingReducible (A : Set ℕ) :
    IsTuringIdeal {Y : Set ℕ | TuringReducible Y.oracle A.oracle} where
  nonempty := ⟨A, .rfl⟩
  join_mem hX hY := Set.join_turingReducible hX hY
  downward hY hXY := hXY.trans hY

/-- An arbitrary intersection of Turing ideals is a Turing ideal (when the family is empty, the
intersection is `Set.univ`). -/
theorem isTuringIdeal_sInter {C : Set (Set (Set ℕ))} (hC : ∀ S ∈ C, IsTuringIdeal S) :
    IsTuringIdeal (⋂₀ C) where
  nonempty := ⟨∅, fun S hS => (hC S hS).empty_mem⟩
  join_mem hX hY S hS := (hC S hS).join_mem (hX S hS) (hY S hS)
  downward hY hXY S hS := (hC S hS).downward (hY S hS) hXY

/-- An arbitrary indexed intersection of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_iInter {ι : Sort*} {F : ι → Set (Set ℕ)}
    (hF : ∀ i, IsTuringIdeal (F i)) : IsTuringIdeal (⋂ i, F i) := by
  rw [← Set.sInter_range]
  exact isTuringIdeal_sInter fun _ ⟨i, hi⟩ => hi ▸ hF i

/-- The intersection of two Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_inter {S T : Set (Set ℕ)} (hS : IsTuringIdeal S) (hT : IsTuringIdeal T) :
    IsTuringIdeal (S ∩ T) := by
  rw [← Set.sInter_pair]
  refine isTuringIdeal_sInter ?_
  rintro _ (rfl | rfl) <;> assumption

/-- The union of a nonempty directed family of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_sUnion_of_directedOn {C : Set (Set (Set ℕ))} (hC : C.Nonempty)
    (hT : ∀ S ∈ C, IsTuringIdeal S) (hdir : DirectedOn (· ⊆ ·) C) :
    IsTuringIdeal (⋃₀ C) where
  nonempty :=
    let ⟨S, hS⟩ := hC
    ⟨∅, S, hS, (hT S hS).empty_mem⟩
  join_mem := by
    rintro X Y ⟨S, hS, hX⟩ ⟨U, hU, hY⟩
    obtain ⟨V, hV, hSV, hUV⟩ := hdir S hS U hU
    exact ⟨V, hV, (hT V hV).join_mem (hSV hX) (hUV hY)⟩
  downward := by
    rintro X Y ⟨S, hS, hY⟩ hXY
    exact ⟨S, hS, (hT S hS).downward hY hXY⟩

/-- The union of a nonempty directed indexed family of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_iUnion_of_directed {ι : Type*} [Nonempty ι] {F : ι → Set (Set ℕ)}
    (hF : ∀ i, IsTuringIdeal (F i)) (hdir : Directed (· ⊆ ·) F) :
    IsTuringIdeal (⋃ i, F i) := by
  rw [← Set.sUnion_range]
  exact isTuringIdeal_sUnion_of_directedOn (Set.range_nonempty F)
    (fun _ ⟨i, hi⟩ => hi ▸ hF i) (directedOn_range.mpr hdir)

/-- The union of the principal cones of a `≤_T`-increasing sequence of sets is a Turing ideal. -/
theorem isTuringIdeal_setOf_exists_turingReducible {A : ℕ → Set ℕ}
    (hA : ∀ i, TuringReducible (A i).oracle (A (i + 1)).oracle) :
    IsTuringIdeal {Y : Set ℕ | ∃ i, TuringReducible Y.oracle (A i).oracle} := by
  have hmono : ∀ {i j : ℕ}, i ≤ j → TuringReducible (A i).oracle (A j).oracle := by
    intro i j hij
    induction hij with
    | refl => exact .rfl
    | @step m _ ih => exact ih.trans (hA m)
  have hdir : Directed (· ⊆ ·) fun i => {Y : Set ℕ | TuringReducible Y.oracle (A i).oracle} :=
    fun i j => ⟨max i j, fun _ hY => hY.trans (hmono (le_max_left i j)),
      fun _ hY => hY.trans (hmono (le_max_right i j))⟩
  have heq : {Y : Set ℕ | ∃ i, TuringReducible Y.oracle (A i).oracle} =
      ⋃ i, {Y : Set ℕ | TuringReducible Y.oracle (A i).oracle} := by
    ext Y
    simp
  rw [heq]
  exact isTuringIdeal_iUnion_of_directed (fun i => isTuringIdeal_setOf_turingReducible (A i)) hdir

/-- The empty collection is not a Turing ideal. -/
theorem not_isTuringIdeal_empty : ¬IsTuringIdeal ∅ := fun h =>
  Set.not_nonempty_empty h.nonempty

/-- No singleton `{A}` is a Turing ideal, since `Aᶜ ≠ A`. -/
theorem not_isTuringIdeal_singleton (A : Set ℕ) : ¬IsTuringIdeal {A} := fun h =>
  compl_ne_self (Set.mem_singleton_iff.mp (h.compl_mem (Set.mem_singleton A)))

/-- The collection `REC` of all computable subsets of `ℕ`. -/
def REC : Set (Set ℕ) :=
  {X : Set ℕ | ComputablePred (· ∈ X)}

/-- Membership in `REC` is computability of the membership predicate. -/
@[simp] theorem mem_REC {X : Set ℕ} : X ∈ REC ↔ ComputablePred (· ∈ X) :=
  (Iff.rfl)

/-- `REC` coincides with the principal Turing ideal below `∅`. -/
theorem REC_eq_setOf_turingReducible_empty :
    REC = {X : Set ℕ | TuringReducible X.oracle (∅ : Set ℕ).oracle} := by
  ext X
  exact (Set.turingReducible_empty_iff X).symm

/-- The computable sets `REC` form a Turing ideal. -/
theorem isTuringIdeal_REC : IsTuringIdeal REC :=
  REC_eq_setOf_turingReducible_empty ▸ isTuringIdeal_setOf_turingReducible ∅

/-- `REC` is contained in every Turing ideal. -/
theorem REC_subset_of_isTuringIdeal {S : Set (Set ℕ)} (hS : IsTuringIdeal S) : REC ⊆ S :=
  fun _ hX => hS.mem_of_computablePred hX

/-- `REC` is the unique minimum Turing ideal under inclusion. -/
theorem isLeast_REC : IsLeast {S : Set (Set ℕ) | IsTuringIdeal S} REC :=
  ⟨isTuringIdeal_REC, fun _ hS => REC_subset_of_isTuringIdeal hS⟩

/-- The `ω`-model `(ℕ, REC)` whose second-order part consists of the computable subsets of `ℕ`. -/
def recModel : SecondOrder.Model ℕ :=
  omegaModel REC isTuringIdeal_REC.nonempty

theorem recModel_def : recModel = omegaModel REC isTuringIdeal_REC.nonempty :=
  (rfl)

@[simp] theorem sets_recModel : recModel.sets = REC := by
  rw [recModel_def, sets_omegaModel]

theorem mem_sets_recModel {X : Set ℕ} : X ∈ recModel.sets ↔ ComputablePred (· ∈ X) := by
  rw [sets_recModel, mem_REC]

end TauCeti.SecondOrderArithmetic
