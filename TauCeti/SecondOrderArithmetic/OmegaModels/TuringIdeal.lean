/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
import Mathlib.Data.Fintype.Order
import TauCeti.Computability.RE

/-!
# Turing ideals and the computable sets

A **Turing ideal** is a nonempty collection `S : Set (Set ℕ)` closed under the parity join
`Set.join` and downward under `TuringReducible` on set oracles. Equivalently, Turing ideals are
the second-order parts of `ω`-models of `RCA₀`.

Every Turing ideal contains `∅` and hence every computable set (`REC`), is closed under Boolean
operations (`ᶜ`, `∪`, `∩`, `\`, `symmDiff`) and finite modifications, and admits an upper bound
inside `S` for any finite family of its members. Standard examples include the principal ideal
below any set `A`, the directed union along an increasing sequence of sets, arbitrary intersections,
and the collection `REC` of computable sets, which is the unique minimum Turing ideal.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsTuringIdeal`: nonempty, closed under parity join and downward
  under Turing reducibility.
* `TauCeti.SecondOrderArithmetic.REC`: the collection of computable subsets of `ℕ`.

## Main results

* `TauCeti.SecondOrderArithmetic.IsTuringIdeal.empty_mem`,
  `TauCeti.SecondOrderArithmetic.IsTuringIdeal.mem_of_computablePred`,
  `TauCeti.SecondOrderArithmetic.REC_subset_of_isTuringIdeal`: every Turing ideal contains `REC`.
* `TauCeti.SecondOrderArithmetic.IsTuringIdeal.compl_mem`, `union_mem`, `inter_mem`, `sdiff_mem`,
  `symmDiff_mem`, `mem_of_finite_symmDiff`: closure of Turing ideals under Boolean operations and
  finite modifications.
* `TauCeti.SecondOrderArithmetic.isTuringIdeal_setOf_turingReducible`,
  `TauCeti.SecondOrderArithmetic.isTuringIdeal_REC`,
  `TauCeti.SecondOrderArithmetic.isTuringIdeal_sUnion_of_directedOn`,
  `TauCeti.SecondOrderArithmetic.isTuringIdeal_setOf_exists_turingReducible`,
  `TauCeti.SecondOrderArithmetic.isTuringIdeal_sInter`: principal, minimum, directed-union, and
  intersection Turing ideals.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §§II.1.7–II.1.8.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§4.6.1, 4.6.5–4.6.6.
-/

public section

namespace TauCeti.SecondOrderArithmetic

/-- A **Turing ideal**: a nonempty collection of subsets of `ℕ` closed under parity join and
downward under Turing reducibility on set oracles [S, II.1.7; DM, 4.6.1]. -/
structure IsTuringIdeal (S : Set (Set ℕ)) : Prop where
  /-- A Turing ideal is nonempty. -/
  nonempty : S.Nonempty
  /-- A Turing ideal is closed under parity join. -/
  join_mem : ∀ {X Y}, X ∈ S → Y ∈ S → X.join Y ∈ S
  /-- A Turing ideal is closed downward under Turing reducibility. -/
  downward : ∀ {X Y}, Y ∈ S → TuringReducible X.oracle Y.oracle → X ∈ S

/-- The collection `REC` of all computable subsets of `ℕ` [S, II.1.8; DM, 4.6.6]. -/
def REC : Set (Set ℕ) :=
  {X : Set ℕ | ComputablePred (· ∈ X)}

/-- Membership in `REC` means computability of the membership predicate. -/
@[simp]
theorem mem_REC {X : Set ℕ} : X ∈ REC ↔ ComputablePred (· ∈ X) :=
  Iff.rfl

namespace IsTuringIdeal

variable {S : Set (Set ℕ)}

/-- Every Turing ideal contains `∅`. -/
theorem empty_mem (hS : IsTuringIdeal S) : ∅ ∈ S :=
  let ⟨Y, hY⟩ := hS.nonempty
  hS.downward hY (Set.empty_turingReducible Y.oracle)

/-- Every Turing ideal contains every computable set. -/
theorem mem_of_computablePred (hS : IsTuringIdeal S) {X : Set ℕ}
    (hX : ComputablePred (· ∈ X)) : X ∈ S :=
  hS.downward hS.empty_mem ((Set.turingReducible_empty_iff X).2 hX)

/-- Every Turing ideal is closed under complements. -/
theorem compl_mem (hS : IsTuringIdeal S) {X : Set ℕ} (hX : X ∈ S) : Xᶜ ∈ S :=
  hS.downward hX (Set.oracle_compl_turingReducible X)

/-- A set belongs to a Turing ideal if and only if its complement does. -/
@[simp]
theorem compl_mem_iff (hS : IsTuringIdeal S) {X : Set ℕ} : Xᶜ ∈ S ↔ X ∈ S :=
  ⟨fun h => by simpa using hS.compl_mem h, hS.compl_mem⟩

/-- A parity join belongs to a Turing ideal if and only if both summands do. -/
@[simp]
theorem join_mem_iff (hS : IsTuringIdeal S) {X Y : Set ℕ} :
    X.join Y ∈ S ↔ X ∈ S ∧ Y ∈ S :=
  ⟨fun h => ⟨hS.downward h Set.turingReducible_join_left,
    hS.downward h Set.turingReducible_join_right⟩,
    fun ⟨hX, hY⟩ => hS.join_mem hX hY⟩

/-- Every Turing ideal contains `Set.univ`. -/
theorem univ_mem (hS : IsTuringIdeal S) : Set.univ ∈ S :=
  Set.compl_empty ▸ hS.compl_mem hS.empty_mem

/-- Every Turing ideal is closed under binary unions. -/
theorem union_mem (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S) (hY : Y ∈ S) :
    X ∪ Y ∈ S :=
  hS.downward (hS.join_mem hX hY) Set.union_turingReducible_join

/-- Every Turing ideal is closed under binary intersections. -/
theorem inter_mem (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S) (hY : Y ∈ S) :
    X ∩ Y ∈ S :=
  hS.downward (hS.join_mem hX hY)
    (TuringReducible.inter_oracle Set.turingReducible_join_left Set.turingReducible_join_right)

/-- Every Turing ideal is closed under set differences. -/
theorem sdiff_mem (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S) (hY : Y ∈ S) :
    X \ Y ∈ S := by
  rw [Set.sdiff_eq]
  exact hS.inter_mem hX (hS.compl_mem hY)

/-- Every Turing ideal is closed under symmetric differences. -/
theorem symmDiff_mem (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S) (hY : Y ∈ S) :
    symmDiff X Y ∈ S :=
  hS.union_mem (hS.sdiff_mem hX hY) (hS.sdiff_mem hY hX)

/-- Every Turing ideal contains every finite subset of `ℕ`. -/
theorem mem_of_finite (hS : IsTuringIdeal S) {F : Set ℕ} (hF : F.Finite) : F ∈ S :=
  hS.mem_of_computablePred hF.computablePred

/-- Every Turing ideal is closed under finite modifications. -/
theorem mem_of_finite_symmDiff (hS : IsTuringIdeal S) {X Y : Set ℕ} (hX : X ∈ S)
    (h : (symmDiff X Y).Finite) : Y ∈ S := by
  have hXY := hS.symmDiff_mem hX (hS.mem_of_finite h)
  rwa [symmDiff_symmDiff_cancel_left] at hXY

/-- Every Turing ideal is closed under inserting an element. -/
theorem insert_mem (hS : IsTuringIdeal S) {X : Set ℕ} (a : ℕ) (hX : X ∈ S) :
    insert a X ∈ S := by
  simpa using hS.union_mem (hS.mem_of_finite (Set.finite_singleton a)) hX

/-- Every Turing ideal is closed under finite iterated parity joins. -/
theorem foldr_join_mem (hS : IsTuringIdeal S) {l : List (Set ℕ)} (hl : ∀ X ∈ l, X ∈ S) :
    l.foldr Set.join ∅ ∈ S := by
  induction l with
  | nil => exact hS.empty_mem
  | cons X l ih =>
    simp only [List.foldr_cons]
    exact hS.join_mem (hl X List.mem_cons_self)
      (ih fun Y hY => hl Y (List.mem_cons_of_mem X hY))

/-- Any finite family of sets in a Turing ideal has a common Turing upper bound in the ideal. -/
theorem exists_upperBound_finset (hS : IsTuringIdeal S) {ι : Type*} (F : Finset ι)
    {A : ι → Set ℕ} (hA : ∀ i ∈ F, A i ∈ S) :
    ∃ Z ∈ S, ∀ i ∈ F, TuringReducible (A i).oracle Z.oracle := by
  have : Nonempty S := hS.nonempty.to_subtype
  have hdir : Directed TuringReducible (fun X : S => X.val.oracle) := fun X Y =>
    ⟨⟨X.val.join Y.val, hS.join_mem X.property Y.property⟩,
      Set.turingReducible_join_left, Set.turingReducible_join_right⟩
  obtain ⟨Z, hZ⟩ := hdir.finite_le fun i : F => ⟨A i, hA i i.property⟩
  exact ⟨Z.val, Z.property, fun i hi => hZ ⟨i, hi⟩⟩

end IsTuringIdeal

/-- `REC` is contained in every Turing ideal [S, II.1.8; DM, 4.6.6]. -/
theorem REC_subset_of_isTuringIdeal {S : Set (Set ℕ)} (hS : IsTuringIdeal S) : REC ⊆ S :=
  fun _ hX => hS.mem_of_computablePred hX

/-- The principal ideal `{Y | Y ≤_T A}` below any set `A` is a Turing ideal [DM, 4.6.5(2)]. -/
theorem isTuringIdeal_setOf_turingReducible (A : Set ℕ) :
    IsTuringIdeal {Y : Set ℕ | TuringReducible Y.oracle A.oracle} where
  nonempty := ⟨A, .rfl⟩
  join_mem hX hY := Set.join_turingReducible hX hY
  downward hY hXY := hXY.trans hY

/-- The computable sets `REC` form a Turing ideal; see `REC_subset_of_isTuringIdeal` for minimality
[S, II.1.8; DM, 4.6.6]. -/
theorem isTuringIdeal_REC : IsTuringIdeal REC := by
  have hREC : REC = {Y : Set ℕ | TuringReducible Y.oracle (∅ : Set ℕ).oracle} := by
    ext Y
    exact (Set.turingReducible_empty_iff Y).symm
  exact hREC ▸ isTuringIdeal_setOf_turingReducible ∅

/-- A directed union of a nonempty family of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_sUnion_of_directedOn {ℱ : Set (Set (Set ℕ))} (hℱ : ℱ.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) ℱ) (h : ∀ S ∈ ℱ, IsTuringIdeal S) :
    IsTuringIdeal (⋃₀ ℱ) where
  nonempty :=
    let ⟨S, hS⟩ := hℱ
    ⟨∅, S, hS, (h S hS).empty_mem⟩
  join_mem := by
    rintro X Y ⟨S₁, hS₁, hX⟩ ⟨S₂, hS₂, hY⟩
    obtain ⟨S, hS, hS₁S, hS₂S⟩ := hdir S₁ hS₁ S₂ hS₂
    exact ⟨S, hS, (h S hS).join_mem (hS₁S hX) (hS₂S hY)⟩
  downward := by
    rintro X Y ⟨S, hS, hY⟩ hXY
    exact ⟨S, hS, (h S hS).downward hY hXY⟩

/-- The union of the principal ideals along an increasing chain `A 0 ≤_T A 1 ≤_T …` is a
Turing ideal [DM, 4.6.5(3)]. -/
theorem isTuringIdeal_setOf_exists_turingReducible {A : ℕ → Set ℕ}
    (hA : ∀ i, TuringReducible (A i).oracle (A (i + 1)).oracle) :
    IsTuringIdeal {Y : Set ℕ | ∃ i, TuringReducible Y.oracle (A i).oracle} := by
  have hmono : Monotone fun i => {Y : Set ℕ | TuringReducible Y.oracle (A i).oracle} :=
    monotone_nat_of_le_succ fun i _ hY => hY.trans (hA i)
  have heq : {Y : Set ℕ | ∃ i, TuringReducible Y.oracle (A i).oracle} =
      ⋃₀ Set.range fun i => {Y : Set ℕ | TuringReducible Y.oracle (A i).oracle} := by
    ext Y
    simp
  rw [heq]
  refine isTuringIdeal_sUnion_of_directedOn (Set.range_nonempty _) hmono.directedOn_le_range ?_
  rintro _ ⟨i, rfl⟩
  exact isTuringIdeal_setOf_turingReducible (A i)

/-- The intersection of any family of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_sInter {ℱ : Set (Set (Set ℕ))} (h : ∀ S ∈ ℱ, IsTuringIdeal S) :
    IsTuringIdeal (⋂₀ ℱ) where
  nonempty := ⟨∅, fun S hS => (h S hS).empty_mem⟩
  join_mem hX hY S hS := (h S hS).join_mem (hX S hS) (hY S hS)
  downward hY hXY S hS := (h S hS).downward (hY S hS) hXY

/-- The full powerset `Set.univ` of `ℕ` is a Turing ideal. -/
theorem isTuringIdeal_univ : IsTuringIdeal Set.univ where
  nonempty := Set.univ_nonempty
  join_mem _ _ := Set.mem_univ _
  downward _ _ := Set.mem_univ _

end TauCeti.SecondOrderArithmetic
