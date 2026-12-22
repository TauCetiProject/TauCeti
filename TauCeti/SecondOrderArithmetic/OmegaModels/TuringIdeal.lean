/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.SecondOrderArithmetic.OmegaModels.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Order.CompleteLattice.Finset
import TauCeti.Computability.RE

/-!
# Turing ideals and the computable sets

An `ω`-model of second-order arithmetic is determined by its second-order part, a collection
`S : Set (Set ℕ)`. Classically, the models of recursive comprehension `RCA₀` among them are
exactly those whose second-order part is a **Turing ideal**: a nonempty collection of sets closed
under the parity join `X ⊕ Y` and closed downward under Turing reducibility. This file develops
Turing ideals as collections of sets of naturals, without reference to the formal language of
second-order arithmetic.

A Turing ideal contains every computable set, since a computable set is reducible to any oracle.
It is closed under the Boolean operations and under finite modifications, because each of these
is computable from the join of the sets involved, and finitely many of its members always have a
common upper bound in it. Principal ideals `{X | X ≤ᵀ g}`, unions of increasing chains of
principal ideals, directed unions and arbitrary intersections of Turing ideals are Turing ideals.
The collection `REC` of computable sets is the principal ideal of the empty oracle, so it is the
least Turing ideal.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsTuringIdeal`: a nonempty collection of sets of naturals
  closed under the parity join and downward closed under Turing reducibility.
* `TauCeti.SecondOrderArithmetic.REC`: the collection of computable sets of naturals.
* `TauCeti.SecondOrderArithmetic.recModel`: the `ω`-model `(ℕ, REC)`.

## Main results

* `IsTuringIdeal.REC_subset`: every Turing ideal contains every computable set.
* `IsTuringIdeal.compl_mem`, `IsTuringIdeal.union_mem`, `IsTuringIdeal.inter_mem`,
  `IsTuringIdeal.symmDiff_mem`: closure under the Boolean operations.
* `IsTuringIdeal.mem_iff_of_finite_symmDiff`: closure under finite modifications.
* `IsTuringIdeal.foldr_join_mem`, `IsTuringIdeal.exists_mem_forall_turingReducible`: closure under
  finite joins, and common upper bounds for finitely many members.
* `isTuringIdeal_setOf_turingReducible`: the principal ideal of any oracle is a Turing ideal.
* `isTuringIdeal_setOf_exists_turingReducible`: the union of the principal ideals of an increasing
  sequence of oracles is a Turing ideal.
* `isTuringIdeal_sInter`, `isTuringIdeal_iUnion_of_directed`: intersections and directed unions
  of Turing ideals are Turing ideals.
* `isLeast_REC`: `REC` is the least Turing ideal.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§II.1 and VIII.1.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, §4.6.
-/

public section

open scoped Computability symmDiff

namespace TauCeti.SecondOrderArithmetic

/-- A **Turing ideal** is a nonempty collection `S` of sets of naturals that is closed under the
parity join `X ⊕ Y` and closed downward under Turing reducibility. -/
structure IsTuringIdeal (S : Set (Set ℕ)) : Prop where
  /-- A Turing ideal is nonempty. -/
  nonempty : S.Nonempty
  /-- A Turing ideal is closed under the parity join. -/
  join_mem {X Y : Set ℕ} : X ∈ S → Y ∈ S → X.join Y ∈ S
  /-- A Turing ideal is closed downward under Turing reducibility. -/
  mem_of_turingReducible {X Y : Set ℕ} : Y ∈ S → X.oracle ≤ᵀ Y.oracle → X ∈ S

/-- The collection `REC` of all computable sets of natural numbers. -/
def REC : Set (Set ℕ) :=
  {X | ComputablePred (· ∈ X)}

theorem REC_def : REC = {X : Set ℕ | ComputablePred (· ∈ X)} :=
  (rfl)

@[simp]
theorem mem_REC {X : Set ℕ} : X ∈ REC ↔ ComputablePred (· ∈ X) :=
  Iff.rfl

/-- `REC` is the principal ideal of the empty oracle: a set is computable exactly when it is
Turing reducible to `∅`. -/
theorem REC_eq_setOf_turingReducible_empty :
    REC = {X : Set ℕ | X.oracle ≤ᵀ (∅ : Set ℕ).oracle} :=
  Set.ext fun X => (X.turingReducible_empty_iff).symm

namespace IsTuringIdeal

variable {S : Set (Set ℕ)} {X Y : Set ℕ}

/-- Membership in a Turing ideal depends only on the Turing degree. -/
theorem mem_iff_of_turingEquivalent (hS : IsTuringIdeal S) (h : X.oracle ≡ᵀ Y.oracle) :
    X ∈ S ↔ Y ∈ S :=
  ⟨fun hX => hS.mem_of_turingReducible hX h.2, fun hY => hS.mem_of_turingReducible hY h.1⟩

/-- A Turing ideal contains every computable set. -/
theorem mem_of_computablePred (hS : IsTuringIdeal S) (hX : ComputablePred (· ∈ X)) : X ∈ S :=
  let ⟨_, hY⟩ := hS.nonempty
  hS.mem_of_turingReducible hY (hX.oracle_turingReducible _)

/-- Every Turing ideal contains the computable sets `REC`. -/
theorem REC_subset (hS : IsTuringIdeal S) : REC ⊆ S :=
  fun _ => hS.mem_of_computablePred

/-- A Turing ideal contains every finite set. -/
theorem mem_of_finite (hS : IsTuringIdeal S) (hX : X.Finite) : X ∈ S :=
  hS.mem_of_computablePred hX.computablePred

/-- A Turing ideal contains the empty set. -/
theorem empty_mem (hS : IsTuringIdeal S) : ∅ ∈ S :=
  hS.mem_of_finite Set.finite_empty

/-- The parity join of two sets lies in a Turing ideal exactly when both sets do. -/
@[simp]
theorem join_mem_iff (hS : IsTuringIdeal S) : X.join Y ∈ S ↔ X ∈ S ∧ Y ∈ S :=
  ⟨fun h => ⟨hS.mem_of_turingReducible h Set.turingReducible_join_left,
      hS.mem_of_turingReducible h Set.turingReducible_join_right⟩,
    fun h => hS.join_mem h.1 h.2⟩

/-- A set computable from two members of a Turing ideal is a member. -/
theorem mem_of_turingReducible_join (hS : IsTuringIdeal S) {Z : Set ℕ} (hX : X ∈ S) (hY : Y ∈ S)
    (h : Z.oracle ≤ᵀ (X.join Y).oracle) : Z ∈ S :=
  hS.mem_of_turingReducible (hS.join_mem hX hY) h

/-- A Turing ideal is closed under complements. -/
@[simp]
theorem compl_mem_iff (hS : IsTuringIdeal S) : Xᶜ ∈ S ↔ X ∈ S :=
  hS.mem_iff_of_turingEquivalent X.oracle_compl_turingEquivalent

/-- The complement of a member of a Turing ideal is a member. -/
theorem compl_mem (hS : IsTuringIdeal S) (hX : X ∈ S) : Xᶜ ∈ S :=
  hS.compl_mem_iff.2 hX

/-- A Turing ideal contains `Set.univ`. -/
theorem univ_mem (hS : IsTuringIdeal S) : Set.univ ∈ S :=
  Set.compl_empty ▸ hS.compl_mem hS.empty_mem

/-- A Turing ideal is closed under binary unions. -/
theorem union_mem (hS : IsTuringIdeal S) (hX : X ∈ S) (hY : Y ∈ S) : X ∪ Y ∈ S :=
  hS.mem_of_turingReducible_join hX hY Set.union_turingReducible_join

/-- A Turing ideal is closed under binary intersections. -/
theorem inter_mem (hS : IsTuringIdeal S) (hX : X ∈ S) (hY : Y ∈ S) : X ∩ Y ∈ S :=
  hS.mem_of_turingReducible_join hX hY <|
    Set.turingReducible_join_left.inter_oracle Set.turingReducible_join_right

/-- A Turing ideal is closed under set differences. -/
theorem sdiff_mem (hS : IsTuringIdeal S) (hX : X ∈ S) (hY : Y ∈ S) : X \ Y ∈ S :=
  hS.inter_mem hX (hS.compl_mem hY)

/-- A Turing ideal is closed under symmetric differences. -/
theorem symmDiff_mem (hS : IsTuringIdeal S) (hX : X ∈ S) (hY : Y ∈ S) : X ∆ Y ∈ S :=
  hS.union_mem (hS.sdiff_mem hX hY) (hS.sdiff_mem hY hX)

/-- A finite modification of a member of a Turing ideal is a member. -/
theorem mem_of_finite_symmDiff (hS : IsTuringIdeal S) (hX : X ∈ S) (h : (X ∆ Y).Finite) :
    Y ∈ S :=
  symmDiff_symmDiff_cancel_left X Y ▸ hS.symmDiff_mem hX (hS.mem_of_finite h)

/-- **Closure under finite modifications.** Two sets with finite symmetric difference are either
both in a Turing ideal or both outside it. -/
theorem mem_iff_of_finite_symmDiff (hS : IsTuringIdeal S) (h : (X ∆ Y).Finite) :
    X ∈ S ↔ Y ∈ S :=
  ⟨fun hX => hS.mem_of_finite_symmDiff hX h,
    fun hY => hS.mem_of_finite_symmDiff hY (symmDiff_comm X Y ▸ h)⟩

/-- Inserting a single element does not change membership in a Turing ideal. -/
theorem insert_mem_iff (hS : IsTuringIdeal S) (a : ℕ) : insert a X ∈ S ↔ X ∈ S := by
  refine hS.mem_iff_of_finite_symmDiff ((Set.finite_singleton a).subset fun x hx => ?_)
  simp only [Set.symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx ⊢
  tauto

/-- Removing a single element does not change membership in a Turing ideal. -/
theorem sdiff_singleton_mem_iff (hS : IsTuringIdeal S) (a : ℕ) : X \ {a} ∈ S ↔ X ∈ S := by
  rw [← hS.insert_mem_iff a, Set.insert_sdiff_singleton, hS.insert_mem_iff]

/-- **Closure under finite joins.** The iterated parity join `X₁ ⊕ (X₂ ⊕ (⋯ ⊕ (Xₙ ⊕ ∅)))` of
finitely many members of a Turing ideal is a member. -/
theorem foldr_join_mem (hS : IsTuringIdeal S) {l : List (Set ℕ)} (hl : ∀ X ∈ l, X ∈ S) :
    l.foldr Set.join ∅ ∈ S := by
  induction l with
  | nil => exact hS.empty_mem
  | cons X l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    exact hS.join_mem hl.1 (ih hl.2)

/-- The iterated parity join of a list of sets lies in a Turing ideal exactly when every set in
the list does. -/
theorem foldr_join_mem_iff (hS : IsTuringIdeal S) {l : List (Set ℕ)} :
    l.foldr Set.join ∅ ∈ S ↔ ∀ X ∈ l, X ∈ S := by
  induction l with
  | nil => simp [hS.empty_mem]
  | cons X l ih => simp [hS.join_mem_iff, ih]

/-- Every family of members of a Turing ideal indexed by a finite type has a common upper bound in
the ideal, for Turing reducibility. -/
theorem exists_mem_forall_turingReducible_of_finite (hS : IsTuringIdeal S) {ι : Sort*} [Finite ι]
    {A : ι → Set ℕ} (hA : ∀ i, A i ∈ S) : ∃ Z ∈ S, ∀ i, (A i).oracle ≤ᵀ Z.oracle := by
  have : Nonempty S := hS.nonempty.to_subtype
  have hdir : Directed TuringReducible (fun X : S => X.val.oracle) := fun X Y =>
    ⟨⟨X.val.join Y.val, hS.join_mem X.property Y.property⟩,
      Set.turingReducible_join_left, Set.turingReducible_join_right⟩
  obtain ⟨⟨Z, hZ⟩, hred⟩ := Directed.finite_le hdir fun i => ⟨A i, hA i⟩
  exact ⟨Z, hZ, hred⟩

/-- Finitely many members of a Turing ideal have a common upper bound in the ideal, for Turing
reducibility. -/
theorem exists_mem_forall_turingReducible (hS : IsTuringIdeal S) {ι : Type*} (s : Finset ι)
    {A : ι → Set ℕ} (hA : ∀ i ∈ s, A i ∈ S) :
    ∃ Z ∈ S, ∀ i ∈ s, (A i).oracle ≤ᵀ Z.oracle := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, hS.empty_mem, by simp⟩
  | insert a s _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hA ⊢
    obtain ⟨Z, hZ, hsZ⟩ := ih hA.2
    exact ⟨(A a).join Z, hS.join_mem hA.1 hZ, Set.turingReducible_join_left,
      fun i hi => (hsZ i hi).trans Set.turingReducible_join_right⟩

/-- A Turing ideal is closed under finite unions. -/
theorem biUnion_mem (hS : IsTuringIdeal S) {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (hA : ∀ i ∈ s, A i ∈ S) : (⋃ i ∈ s, A i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hS.empty_mem
  | insert a s _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hA
    rw [Finset.set_biUnion_insert]
    exact hS.union_mem hA.1 (ih hA.2)

/-- A Turing ideal is closed under finite intersections. -/
theorem biInter_mem (hS : IsTuringIdeal S) {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (hA : ∀ i ∈ s, A i ∈ S) : (⋂ i ∈ s, A i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hS.univ_mem
  | insert a s _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hA
    rw [Finset.set_biInter_insert]
    exact hS.inter_mem hA.1 (ih hA.2)

end IsTuringIdeal

/-! ### Examples and constructions -/

/-- The full powerset of `ℕ` is a Turing ideal. -/
@[simp] theorem isTuringIdeal_univ : IsTuringIdeal (Set.univ : Set (Set ℕ)) where
  nonempty := Set.univ_nonempty
  join_mem _ _ := Set.mem_univ _
  mem_of_turingReducible _ _ := Set.mem_univ _

/-- The **principal ideal** of an oracle `g`, the collection of sets computable from `g`, is a
Turing ideal. -/
@[simp] theorem isTuringIdeal_setOf_turingReducible (g : ℕ →. ℕ) :
    IsTuringIdeal {X : Set ℕ | X.oracle ≤ᵀ g} where
  nonempty := ⟨∅, Set.empty_turingReducible g⟩
  join_mem hX hY := Set.join_turingReducible hX hY
  mem_of_turingReducible hY h := h.trans hY

/-- The intersection of any family of Turing ideals is a Turing ideal. The empty family has
intersection `Set.univ`, which is a Turing ideal too. -/
theorem isTuringIdeal_sInter {𝒮 : Set (Set (Set ℕ))} (h𝒮 : ∀ S ∈ 𝒮, IsTuringIdeal S) :
    IsTuringIdeal (⋂₀ 𝒮) where
  nonempty := ⟨∅, Set.mem_sInter.2 fun S hS => (h𝒮 S hS).empty_mem⟩
  join_mem hX hY := Set.mem_sInter.2 fun S hS =>
    (h𝒮 S hS).join_mem (Set.mem_sInter.1 hX S hS) (Set.mem_sInter.1 hY S hS)
  mem_of_turingReducible hY h := Set.mem_sInter.2 fun S hS =>
    (h𝒮 S hS).mem_of_turingReducible (Set.mem_sInter.1 hY S hS) h

/-- The intersection of an indexed family of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_iInter {ι : Sort*} {S : ι → Set (Set ℕ)} (hS : ∀ i, IsTuringIdeal (S i)) :
    IsTuringIdeal (⋂ i, S i) :=
  isTuringIdeal_sInter <| Set.forall_mem_range.2 hS

/-- The intersection of two Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_inter {S T : Set (Set ℕ)} (hS : IsTuringIdeal S) (hT : IsTuringIdeal T) :
    IsTuringIdeal (S ∩ T) := by
  rw [← Set.sInter_pair]
  refine isTuringIdeal_sInter ?_
  rintro _ (rfl | rfl) <;> assumption

/-- The union of a nonempty directed collection of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_sUnion_of_directedOn {𝒮 : Set (Set (Set ℕ))} (hne : 𝒮.Nonempty)
    (h𝒮 : ∀ S ∈ 𝒮, IsTuringIdeal S) (hd : DirectedOn (· ⊆ ·) 𝒮) : IsTuringIdeal (⋃₀ 𝒮) where
  nonempty :=
    let ⟨S, hS⟩ := hne
    ⟨∅, S, hS, (h𝒮 S hS).empty_mem⟩
  join_mem := by
    rintro X Y ⟨S, hS, hX⟩ ⟨U, hU, hY⟩
    obtain ⟨V, hV, hSV, hUV⟩ := hd S hS U hU
    exact ⟨V, hV, (h𝒮 V hV).join_mem (hSV hX) (hUV hY)⟩
  mem_of_turingReducible := by
    rintro X Y ⟨S, hS, hY⟩ h
    exact ⟨S, hS, (h𝒮 S hS).mem_of_turingReducible hY h⟩

/-- The union of a nonempty directed family of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_iUnion_of_directed {ι : Sort*} [Nonempty ι] {S : ι → Set (Set ℕ)}
    (hS : ∀ i, IsTuringIdeal (S i)) (hd : Directed (· ⊆ ·) S) : IsTuringIdeal (⋃ i, S i) where
  nonempty := ⟨∅, Set.mem_iUnion.2 ⟨Classical.arbitrary ι, (hS _).empty_mem⟩⟩
  join_mem hX hY := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hX
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hY
    obtain ⟨k, hik, hjk⟩ := hd i j
    exact Set.mem_iUnion.2 ⟨k, (hS k).join_mem (hik hi) (hjk hj)⟩
  mem_of_turingReducible hY h := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hY
    exact Set.mem_iUnion.2 ⟨i, (hS i).mem_of_turingReducible hi h⟩

/-- The sets computable from some term of an increasing sequence of oracles form a Turing ideal,
the union of the principal ideals of the sequence. -/
theorem isTuringIdeal_setOf_exists_turingReducible {g : ℕ → ℕ →. ℕ}
    (hg : ∀ i, g i ≤ᵀ g (i + 1)) : IsTuringIdeal {X : Set ℕ | ∃ i, X.oracle ≤ᵀ g i} := by
  have hmono : Monotone fun i => {X : Set ℕ | X.oracle ≤ᵀ g i} :=
    monotone_nat_of_le_succ fun i _ hX => TuringReducible.trans hX (hg i)
  simpa only [Set.iUnion_ofPred] using isTuringIdeal_iUnion_of_directed
    (fun i => isTuringIdeal_setOf_turingReducible (g i)) hmono.directed_le

/-- The empty collection is not a Turing ideal. -/
@[simp] theorem not_isTuringIdeal_empty : ¬IsTuringIdeal ∅ := fun h =>
  Set.not_nonempty_empty h.nonempty

/-- No singleton `{A}` is a Turing ideal, since `Aᶜ ≠ A`. -/
@[simp] theorem not_isTuringIdeal_singleton (A : Set ℕ) : ¬IsTuringIdeal {A} := fun h =>
  compl_ne_self (Set.mem_singleton_iff.mp (h.compl_mem (Set.mem_singleton A)))

/-- The computable sets form a Turing ideal. -/
@[simp] theorem isTuringIdeal_REC : IsTuringIdeal REC :=
  REC_eq_setOf_turingReducible_empty ▸ isTuringIdeal_setOf_turingReducible _

/-- `REC` is the least Turing ideal. -/
theorem isLeast_REC : IsLeast {S : Set (Set ℕ) | IsTuringIdeal S} REC :=
  ⟨isTuringIdeal_REC, fun _ hS => IsTuringIdeal.REC_subset hS⟩

/-- The `ω`-model `(ℕ, REC)` whose second-order part consists of the computable subsets of `ℕ`. -/
def recModel : SecondOrder.Model ℕ :=
  omegaModel REC isTuringIdeal_REC.nonempty

theorem recModel_def : recModel = omegaModel REC isTuringIdeal_REC.nonempty :=
  (rfl)

@[simp] theorem sets_recModel : recModel.sets = REC := by
  rw [recModel_def, sets_omegaModel]

end TauCeti.SecondOrderArithmetic
