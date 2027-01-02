/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.Computability.Problem.Basic
public import TauCeti.SecondOrderArithmetic.OmegaModels.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompleteLattice.Finset
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Code
import TauCeti.Data.Set.Infinite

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
* `IsTuringIdeal.exists_infinite_subset_forall_infinite_fiber`: every finite coloring of `ℕ`
  admits an infinite reservoir in a Turing ideal on which the surviving colors remain infinite on
  every infinite subset in the ideal.
* `isTuringIdeal_setOf_turingReducible`: the principal ideal of any oracle is a Turing ideal.
* `isTuringIdeal_setOf_exists_turingReducible`: the union of the principal ideals of an increasing
  sequence of oracles is a Turing ideal.
* `isTuringIdeal_sInter`, `isTuringIdeal_sUnion_of_directedOn`,
  `isTuringIdeal_iUnion_of_directed`: intersections and directed unions of Turing ideals are
  Turing ideals.
* `isLeast_REC`: `REC` is the least Turing ideal.
* `exists_isTuringIdeal_mem_subset`: dovetailing construction of a countable Turing ideal inside a
  Turing-downward-closed class satisfying an instance–solution problem.
* `TauCeti.ReverseMathematics.Problem.AdmitsConeAvoidance`
  `.exists_isTuringIdeal_modelsProblem_notMem`: a problem admitting cone avoidance has a countable
  Turing ideal containing `A` and omitting `C` whenever `C` is not Turing reducible to `A`.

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

/-- Defining equality of `REC`. -/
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
theorem diff_mem (hS : IsTuringIdeal S) (hX : X ∈ S) (hY : Y ∈ S) : X \ Y ∈ S :=
  hS.inter_mem hX (hS.compl_mem hY)

/-- A Turing ideal is closed under symmetric differences. -/
theorem symmDiff_mem (hS : IsTuringIdeal S) (hX : X ∈ S) (hY : Y ∈ S) : X ∆ Y ∈ S :=
  hS.union_mem (hS.diff_mem hX hY) (hS.diff_mem hY hX)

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

/-- **Closure under finite joins.** The iterated parity join `X₁ ⊕ (X₂ ⊕ (⋯ ⊕ (Xₙ ⊕ ∅)))` of
finitely many members of a Turing ideal is a member. -/
theorem foldr_join_mem (hS : IsTuringIdeal S) {l : List (Set ℕ)} (hl : ∀ X ∈ l, X ∈ S) :
    l.foldr Set.join ∅ ∈ S := by
  induction l with
  | nil => exact hS.empty_mem
  | cons X l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    exact hS.join_mem hl.1 (ih hl.2)

/-- An iterated parity join of a list of sets lies in a Turing ideal if and only if every set in
the list does. -/
theorem foldr_join_mem_iff (hS : IsTuringIdeal S) {l : List (Set ℕ)} :
    l.foldr Set.join ∅ ∈ S ↔ ∀ X ∈ l, X ∈ S := by
  induction l with
  | nil => simp [hS.empty_mem]
  | cons X l ih => simp [hS.join_mem_iff, ih]

/-- Every finitely indexed family of members of a Turing ideal has a common upper bound in the
ideal, for Turing reducibility. -/
theorem exists_mem_forall_turingReducible (hS : IsTuringIdeal S) {ι : Sort*} [Finite ι]
    {A : ι → Set ℕ} (hA : ∀ i, A i ∈ S) :
    ∃ Z ∈ S, ∀ i, (A i).oracle ≤ᵀ Z.oracle := by
  have : Nonempty S := hS.nonempty.to_subtype
  have hdir : Directed TuringReducible (fun X : S => X.val.oracle) := fun X Y =>
    ⟨⟨X.val.join Y.val, hS.join_mem X.property Y.property⟩,
      Set.turingReducible_join_left, Set.turingReducible_join_right⟩
  obtain ⟨⟨Z, hZ⟩, hred⟩ := Directed.finite_le hdir fun i => ⟨A i, hA i⟩
  exact ⟨Z, hZ, hred⟩

/-- Finitely many members of a Turing ideal have a common upper bound in the ideal, for Turing
reducibility. -/
theorem exists_mem_forall_turingReducible_finset (hS : IsTuringIdeal S) {ι : Type*}
    (s : Finset ι) {A : ι → Set ℕ} (hA : ∀ i ∈ s, A i ∈ S) :
    ∃ Z ∈ S, ∀ i ∈ s, (A i).oracle ≤ᵀ Z.oracle := by
  obtain ⟨Z, hZ, hred⟩ := hS.exists_mem_forall_turingReducible (ι := s)
    (A := fun i => A i.val) fun i => hA i.val i.property
  exact ⟨Z, hZ, fun i hi => hred ⟨i, hi⟩⟩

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

/-- Inserting a single element does not change membership in a Turing ideal. -/
theorem insert_mem_iff (hS : IsTuringIdeal S) (a : ℕ) : insert a X ∈ S ↔ X ∈ S := by
  refine hS.mem_iff_of_finite_symmDiff ((Set.finite_singleton a).subset fun x hx => ?_)
  simp only [Set.symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx ⊢
  tauto

/-- Removing a single element does not change membership in a Turing ideal. -/
theorem sdiff_singleton_mem_iff (hS : IsTuringIdeal S) (a : ℕ) : X \ {a} ∈ S ↔ X ∈ S := by
  rw [← hS.insert_mem_iff a, Set.insert_sdiff_singleton, hS.insert_mem_iff]

/-- Every finite coloring `D : ℕ → ι` of the natural numbers admits an infinite reservoir
`X₀` in a Turing ideal `S` and a nonempty finite set of colors `C` such that `D` maps `X₀`
into `C` and every infinite subset `X ⊆ X₀` in `S` meets every color in `C` infinitely
often. -/
theorem exists_infinite_subset_forall_infinite_fiber {ι : Type*} [Finite ι]
    (hS : IsTuringIdeal S) (D : ℕ → ι) :
    ∃ (X₀ : Set ℕ) (C : Finset ι),
      X₀ ∈ S ∧ X₀.Infinite ∧ C.Nonempty ∧ (∀ y ∈ X₀, D y ∈ C) ∧
      ∀ X ⊆ X₀, X ∈ S → X.Infinite → ∀ d ∈ C, (X ∩ {y | D y = d}).Infinite := by
  classical
  have := Fintype.ofFinite ι
  let infColors (X : Set ℕ) : Finset ι :=
    Finset.univ.filter fun d : ι => (X ∩ {y | D y = d}).Infinite
  obtain ⟨X₁, ⟨hX₁S, hX₁inf⟩, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun X : Set ℕ => X ∈ S ∧ X.Infinite) infColors
      ⟨Set.univ, hS.univ_mem, Set.infinite_univ⟩
  let C : Finset ι := infColors X₁
  have hC_ne : C.Nonempty := by
    obtain ⟨d, -, hdinf⟩ :=
      hX₁inf.exists_infinite_fiber_of_mapsTo (Set.mapsTo_univ D X₁) Set.finite_univ
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, hdinf⟩⟩
  let bad : Set ℕ := ⋃ d ∈ Cᶜ, X₁ ∩ {y | D y = d}
  have hbad_fin : bad.Finite := Set.Finite.biUnion Cᶜ.finite_toSet fun d hd => by
    simpa [C, infColors, Set.not_infinite] using Finset.mem_compl.1 hd
  refine ⟨X₁ \ bad, C, hS.diff_mem hX₁S (hS.mem_of_finite hbad_fin),
    hX₁inf.sdiff hbad_fin, hC_ne,
    fun y hy => by
      by_contra hnot
      exact hy.2 (Set.mem_biUnion (Finset.mem_compl.2 hnot) ⟨hy.1, rfl⟩),
    fun X hXsub hXS hXinf d hdC => ?_⟩
  have hle : infColors X ≤ infColors X₁ := fun e he =>
    Finset.mem_filter.2 ⟨Finset.mem_univ e,
      (Finset.mem_filter.1 he).2.mono
        (Set.inter_subset_inter_left _ (hXsub.trans Set.sdiff_subset))⟩
  exact (Finset.mem_filter.1 (hmin ⟨hXS, hXinf⟩ hle hdC)).2

end IsTuringIdeal

/-! ### Examples and constructions -/

/-- The full powerset of `ℕ` is a Turing ideal. -/
@[simp]
theorem isTuringIdeal_univ : IsTuringIdeal (Set.univ : Set (Set ℕ)) where
  nonempty := Set.univ_nonempty
  join_mem _ _ := Set.mem_univ _
  mem_of_turingReducible _ _ := Set.mem_univ _

/-- The **principal ideal** of an oracle `g`, the collection of sets computable from `g`, is a
Turing ideal. -/
@[simp]
theorem isTuringIdeal_setOf_turingReducible (g : ℕ →. ℕ) :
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

/-- The union of a nonempty collection of Turing ideals, directed under inclusion, is a Turing
ideal. -/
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
  mem_of_turingReducible := by
    rintro X Y ⟨S, hS, hY⟩ hXY
    exact ⟨S, hS, (hT S hS).mem_of_turingReducible hY hXY⟩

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
@[simp]
theorem not_isTuringIdeal_empty : ¬IsTuringIdeal ∅ := fun h =>
  Set.not_nonempty_empty h.nonempty

/-- No singleton `{A}` is a Turing ideal, since `Aᶜ ≠ A`. -/
@[simp]
theorem not_isTuringIdeal_singleton (A : Set ℕ) : ¬IsTuringIdeal {A} := fun h =>
  compl_ne_self (Set.mem_singleton_iff.mp (h.compl_mem (Set.mem_singleton A)))

/-- The computable sets form a Turing ideal. -/
@[simp]
theorem isTuringIdeal_REC : IsTuringIdeal REC :=
  REC_eq_setOf_turingReducible_empty ▸ isTuringIdeal_setOf_turingReducible _

/-- `REC` is the least Turing ideal. -/
theorem isLeast_REC : IsLeast {S : Set (Set ℕ) | IsTuringIdeal S} REC :=
  ⟨isTuringIdeal_REC, fun _ hS => IsTuringIdeal.REC_subset hS⟩

/-- The `ω`-model `(ℕ, REC)` whose second-order part consists of the computable sets. -/
def recModel : SecondOrder.Model ℕ :=
  omegaModel REC isTuringIdeal_REC.nonempty

theorem recModel_def : recModel = omegaModel REC isTuringIdeal_REC.nonempty :=
  (rfl)

@[simp] theorem sets_recModel : recModel.sets = REC := by
  rw [recModel_def, sets_omegaModel]

/-! ### Dovetailing construction of countable Turing ideals -/

/-- Step-by-step dovetailing sequence of oracles (lying inside `C` when `A₀ ∈ C`): at stage
`n + 1`, decode `n = ⟨m, k⟩` with `m ≤ n`, interpret `k` as a single-oracle program `e`, and if
`e` computes an instance `X ∈ P.instances` from stage `m` that admits a solution
`Y ∈ P.solutions X` with `Y ⊕ Aₙ ∈ C`, adjoin such a `Y` via the parity join; otherwise repeat
`Aₙ`. -/
private noncomputable def dovetailChain (C : Set (Set ℕ)) (P : ReverseMathematics.Problem)
    (A₀ : Set ℕ) : ℕ → Set ℕ
  | 0 => A₀
  | n + 1 =>
    let m := (Nat.unpair n).1
    have : m < n + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le n)
    let e := TauCeti.Oracle.Single.Code.ofNatCode (Nat.unpair n).2
    let prev := dovetailChain C P A₀ n
    let src := dovetailChain C P A₀ m
    open Classical in
    if h : ∃ X : Set ℕ, X ∈ P.instances ∧
        TauCeti.Oracle.Single.Code.eval src.oracle e = X.oracle ∧
        ∃ Y ∈ P.solutions X, Y.join prev ∈ C then
      h.choose_spec.2.2.choose.join prev
    else
      prev

private theorem dovetailChain_turingReducible_succ (C : Set (Set ℕ))
    (P : ReverseMathematics.Problem) (A₀ : Set ℕ) (n : ℕ) :
    (dovetailChain C P A₀ n).oracle ≤ᵀ (dovetailChain C P A₀ (n + 1)).oracle := by
  rw [dovetailChain]
  dsimp only
  split_ifs
  · exact Set.turingReducible_join_right
  · exact TuringReducible.refl _

private theorem dovetailChain_mem {C : Set (Set ℕ)} {P : ReverseMathematics.Problem}
    {A₀ : Set ℕ} (hA₀ : A₀ ∈ C) (n : ℕ) : dovetailChain C P A₀ n ∈ C := by
  induction n with
  | zero => rw [dovetailChain]; exact hA₀
  | succ n ih =>
    rw [dovetailChain]
    dsimp only
    split_ifs with h
    · exact h.choose_spec.2.2.choose_spec.2
    · exact ih

/-- **Dovetailing construction of a countable Turing ideal inside a downward-closed class**:
if `C` is downward closed under Turing reducibility, contains `A₀`, and for every `A ∈ C` and
every `A`-computable instance `X ∈ P.instances` admits a solution `Y ∈ P.solutions X` with
`Y ⊕ A ∈ C`, then there is a countable Turing ideal `S ⊆ C` containing `A₀` and satisfying `P`
(`ReverseMathematics.ModelsProblem S P`) [DM, Thm. 4.6.13]. -/
theorem exists_isTuringIdeal_mem_subset {C : Set (Set ℕ)} {P : ReverseMathematics.Problem}
    {A₀ : Set ℕ} (hA₀ : A₀ ∈ C)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → X.oracle ≤ᵀ Y.oracle → X ∈ C)
    (hstep : ∀ ⦃A X : Set ℕ⦄, A ∈ C → X ∈ P.instances → X.oracle ≤ᵀ A.oracle →
      ∃ Y ∈ P.solutions X, Y.join A ∈ C) :
    ∃ S : Set (Set ℕ), IsTuringIdeal S ∧ S.Countable ∧ A₀ ∈ S ∧ S ⊆ C ∧
      ReverseMathematics.ModelsProblem S P := by
  let A := dovetailChain C P A₀
  let S : Set (Set ℕ) := {Y : Set ℕ | ∃ n : ℕ, Y.oracle ≤ᵀ (A n).oracle}
  refine ⟨S,
    isTuringIdeal_setOf_exists_turingReducible (dovetailChain_turingReducible_succ C P A₀),
    ?_, ⟨0, by dsimp only [A]; rw [dovetailChain]; exact TuringReducible.refl _⟩,
    fun _ ⟨n, hn⟩ => hdown (dovetailChain_mem hA₀ n) hn, ?_⟩
  · have hU := Set.countable_iUnion fun n => PFun.countable_setOf_turingReducible (A n).oracle
    exact (hU.preimage Set.oracle_injective).mono fun _ ⟨n, hn⟩ =>
      Set.mem_preimage.2 (Set.mem_iUnion.2 ⟨n, hn⟩)
  · rw [ReverseMathematics.modelsProblem_iff]
    rintro X hXI ⟨m, hm⟩
    obtain ⟨e, he⟩ := TauCeti.Oracle.Single.Code.turingReducible_iff_exists_code.1 hm
    let n := Nat.pair m e.encodeCode
    have hXAn : X.oracle ≤ᵀ (A n).oracle :=
      hm.trans (Nat.rel_of_forall_rel_succ_of_le TuringReducible (f := fun i => (A i).oracle)
        (dovetailChain_turingReducible_succ C P A₀) (Nat.left_le_pair m e.encodeCode))
    obtain ⟨Y, hY, hYC⟩ := hstep (dovetailChain_mem hA₀ n) hXI hXAn
    have he' : TauCeti.Oracle.Single.Code.eval (A (Nat.unpair n).1).oracle
        (TauCeti.Oracle.Single.Code.ofNatCode (Nat.unpair n).2) = X.oracle := by
      simpa [n, Nat.unpair_pair, TauCeti.Oracle.Single.Code.ofNatCode_encodeCode] using he
    have hex : ∃ X' : Set ℕ, X' ∈ P.instances ∧
        TauCeti.Oracle.Single.Code.eval (A (Nat.unpair n).1).oracle
          (TauCeti.Oracle.Single.Code.ofNatCode (Nat.unpair n).2) = X'.oracle ∧
        ∃ Y' ∈ P.solutions X', Y'.join (A n) ∈ C :=
      ⟨X, hXI, he', Y, hY, hYC⟩
    have hAn1 : A (n + 1) = hex.choose_spec.2.2.choose.join (A n) := by
      dsimp only [A]
      rw [dovetailChain]
      dsimp only
      exact dite_eq_left hex
    have hXeq : hex.choose = X := Set.oracle_injective (hex.choose_spec.2.1.symm.trans he')
    exact ⟨hex.choose_spec.2.2.choose, hXeq ▸ hex.choose_spec.2.2.choose_spec.1,
      n + 1, hAn1.symm ▸ Set.turingReducible_join_left⟩

end TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

/-- Whenever `P` admits cone avoidance and `C` is not Turing reducible to `A`, there is a countable
Turing ideal containing `A`, omitting `C`, and satisfying `P`. -/
theorem Problem.AdmitsConeAvoidance.exists_isTuringIdeal_modelsProblem_notMem
    {P : Problem} (hP : P.AdmitsConeAvoidance) {A C : Set ℕ}
    (hCA : ¬ TuringReducible C.oracle A.oracle) :
    ∃ S : Set (Set ℕ), SecondOrderArithmetic.IsTuringIdeal S ∧ S.Countable ∧ A ∈ S ∧ C ∉ S ∧
      ModelsProblem S P := by
  obtain ⟨S, hS, hcnt, hAS, hsub, hmod⟩ :=
    SecondOrderArithmetic.exists_isTuringIdeal_mem_subset
      (C := {X : Set ℕ | ¬ TuringReducible C.oracle X.oracle})
      (P := P) (A₀ := A) hCA (fun _ _ hY hXY h => hY (h.trans hXY))
      fun B R hB hR hRB => Problem.admitsConeAvoidance_iff.1 hP B C R hB hR hRB
  exact ⟨S, hS, hcnt, hAS, fun hCS => hsub hCS (TuringReducible.refl _), hmod⟩

end TauCeti.ReverseMathematics
